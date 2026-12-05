module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19605.SamplingPattern

/-!
# Planar Periodic Extensions of Toroidal Sampling Patterns

Formalizes Section 6.1 of Ming Hsuan Kang and Yu Hsuan Hsieh, *De Bruijn Tori Without Zeros:
A Field-Theoretic Perspective* (`arXiv:2506.19605v1`): bounding-box spans of toroidal patterns,
periodic planar extensions of size `(s + I) × (t + J)`, unique non-wrapping coverage of all nonzero
patterns, and an impossibility disproof of the `(s + I - 1) × (t + J - 1)` bound.

## Main declarations

* `rowMin`, `rowMax`, `rowSpan`, `colMin`, `colMax`, `colSpan`, `exists_torusShift_min_zero`,
  `isSamplingPattern_torusShiftFinset_iff`.
* `planarExtendTorus`, `planarWindow`, `planarWindow_planarExtendTorus_eq_valuePattern`,
  `isSamplingPattern_planarWindow`, `exists_shifted_planarWindow_unique`.
* `nonwrappingAnchors`, `planarAnchorWindow`, `card_nonwrappingAnchors_le_of_le`,
  `not_planar_sub_one_bijective`, `example_planar_sub_one_three_five`.

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`),
  Section 6.1 (lines 701--745).

## Formalization Notes

* **Sec. 6.1 (L712)**: After translating a nonempty sampling pattern `S` so that
  `min i = min j = 0`, `I = max i`, and `J = max j`, the source states the extended planar
  array dimensions as `(s + I - 1) × (t + J - 1)`, whereas its own worked `4 × 6` and `4 × 7`
  tables for the `3 × 5` binary torus (`I = 1`, `J ∈ {1, 2}`, L717--743) have size
  `(s + I) × (t + J)`. Any `(s + I - 1) × (t + J - 1)` grid accommodates at most
  `(s - 1) * (t - 1) < s * t` non-wrapping translates of `S` (specifically `8 < 15` when
  `s = 3, t = 5, I = 1, J = 1`), so it cannot realize all `s * t` nonzero patterns without
  wrapping (`not_planar_sub_one_bijective`, `example_planar_sub_one_three_five`). We formalize
  the corrected `(s + I) × (t + J)` extension `planarExtendTorus` and prove that every nonzero
  pattern occurs at a unique non-wrapping anchor (`isSamplingPattern_planarWindow`).
-/

public section

namespace Papers.arxiv_2506_19605

/-! ### 1. Bounding-Box Spans and Planar Periodic Extension (Section 6.1) -/

section PlanarExtension

/-- Minimum row coordinate (`ZMod.val`) of a nonempty pattern `S ⊆ ZMod s × ZMod t`. -/
def rowMin {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) : ℕ :=
  S.inf' hS fun p ↦ p.1.val
theorem rowMin_def {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    rowMin S hS = S.inf' hS fun p ↦ p.1.val := by rfl

/-- Maximum row coordinate (`ZMod.val`) of a nonempty pattern `S ⊆ ZMod s × ZMod t`. -/
def rowMax {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) : ℕ :=
  S.sup' hS fun p ↦ p.1.val
theorem rowMax_def {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    rowMax S hS = S.sup' hS fun p ↦ p.1.val := by rfl

/-- Row coordinate span `max i - min i` of a nonempty pattern `S`. -/
def rowSpan {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) : ℕ :=
  rowMax S hS - rowMin S hS
theorem rowSpan_def {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    rowSpan S hS = rowMax S hS - rowMin S hS := by rfl

/-- Minimum column coordinate (`ZMod.val`) of a nonempty pattern `S ⊆ ZMod s × ZMod t`. -/
def colMin {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) : ℕ :=
  S.inf' hS fun p ↦ p.2.val
theorem colMin_def {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    colMin S hS = S.inf' hS fun p ↦ p.2.val := by rfl

/-- Maximum column coordinate (`ZMod.val`) of a nonempty pattern `S ⊆ ZMod s × ZMod t`. -/
def colMax {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) : ℕ :=
  S.sup' hS fun p ↦ p.2.val
theorem colMax_def {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    colMax S hS = S.sup' hS fun p ↦ p.2.val := by rfl

/-- Column coordinate span `max j - min j` of a nonempty pattern `S`. -/
def colSpan {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) : ℕ :=
  colMax S hS - colMin S hS
theorem colSpan_def {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    colSpan S hS = colMax S hS - colMin S hS := by rfl

/-- Every element `p ∈ S` satisfies `rowMin S hS ≤ p.1.val`. -/
theorem rowMin_le {s t : ℕ} {S : Finset (ZMod s × ZMod t)} (hS : S.Nonempty)
    {p : ZMod s × ZMod t} (hp : p ∈ S) : rowMin S hS ≤ p.1.val :=
  Finset.inf'_le (fun p : ZMod s × ZMod t ↦ p.1.val) hp
/-- Every element `p ∈ S` satisfies `p.1.val ≤ rowMax S hS`. -/
theorem le_rowMax {s t : ℕ} {S : Finset (ZMod s × ZMod t)} (hS : S.Nonempty)
    {p : ZMod s × ZMod t} (hp : p ∈ S) : p.1.val ≤ rowMax S hS :=
  Finset.le_sup' (fun p : ZMod s × ZMod t ↦ p.1.val) hp
/-- Every element `p ∈ S` satisfies `colMin S hS ≤ p.2.val`. -/
theorem colMin_le {s t : ℕ} {S : Finset (ZMod s × ZMod t)} (hS : S.Nonempty)
    {p : ZMod s × ZMod t} (hp : p ∈ S) : colMin S hS ≤ p.2.val :=
  Finset.inf'_le (fun p : ZMod s × ZMod t ↦ p.2.val) hp
/-- Every element `p ∈ S` satisfies `p.2.val ≤ colMax S hS`. -/
theorem le_colMax {s t : ℕ} {S : Finset (ZMod s × ZMod t)} (hS : S.Nonempty)
    {p : ZMod s × ZMod t} (hp : p ∈ S) : p.2.val ≤ colMax S hS :=
  Finset.le_sup' (fun p : ZMod s × ZMod t ↦ p.2.val) hp
/-- Some element `p ∈ S` attains `rowMin S hS`. -/
theorem exists_mem_rowMin {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    ∃ p ∈ S, p.1.val = rowMin S hS :=
  let ⟨p, hp, h⟩ := Finset.exists_mem_eq_inf' hS fun p : ZMod s × ZMod t ↦ p.1.val
  ⟨p, hp, h.symm⟩
/-- Some element `p ∈ S` attains `rowMax S hS`. -/
theorem exists_mem_rowMax {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    ∃ p ∈ S, p.1.val = rowMax S hS :=
  let ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup' hS fun p : ZMod s × ZMod t ↦ p.1.val
  ⟨p, hp, h.symm⟩
/-- Some element `p ∈ S` attains `colMin S hS`. -/
theorem exists_mem_colMin {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    ∃ p ∈ S, p.2.val = colMin S hS :=
  let ⟨p, hp, h⟩ := Finset.exists_mem_eq_inf' hS fun p : ZMod s × ZMod t ↦ p.2.val
  ⟨p, hp, h.symm⟩
/-- Some element `p ∈ S` attains `colMax S hS`. -/
theorem exists_mem_colMax {s t : ℕ} (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    ∃ p ∈ S, p.2.val = colMax S hS :=
  let ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup' hS fun p : ZMod s × ZMod t ↦ p.2.val
  ⟨p, hp, h.symm⟩

private lemma zmod_sub_val_eq {n : ℕ} [NeZero n] (x : ZMod n) {m : ℕ} (hm : m ≤ x.val) :
    (x - (m : ZMod n)).val = x.val - m := by
  have hlt : x.val - m < n := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt x)
  have hcast : x - (m : ZMod n) = ((x.val - m : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hm, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast_of_lt hlt]

private lemma mem_torusShiftFinset_self {s t : ℕ} {ab p : ZMod s × ZMod t}
    {S : Finset (ZMod s × ZMod t)} (hp : p ∈ S) : torusShift ab p ∈ torusShiftFinset ab S :=
  mem_torusShiftFinset.mpr (by simpa using hp)

/-- Translating any nonempty `S` by `(-(rowMin S : ZMod s), -(colMin S : ZMod t))` normalizes
its minimum row and column coordinates to `0` and its maximum coordinates to `rowSpan` and
`colSpan`. -/
theorem exists_torusShift_min_zero {s t : ℕ} [NeZero s] [NeZero t]
    (S : Finset (ZMod s × ZMod t)) (hS : S.Nonempty) :
    ∃ ab : ZMod s × ZMod t, ∃ hS' : (torusShiftFinset ab S).Nonempty,
      rowMin (torusShiftFinset ab S) hS' = 0 ∧ colMin (torusShiftFinset ab S) hS' = 0 ∧
      rowMax (torusShiftFinset ab S) hS' = rowSpan S hS ∧
      colMax (torusShiftFinset ab S) hS' = colSpan S hS := by
  let ab : ZMod s × ZMod t := (-(rowMin S hS : ZMod s), -(colMin S hS : ZMod t))
  let S' := torusShiftFinset ab S
  have hS' : S'.Nonempty :=
    let ⟨p, hp⟩ := hS; ⟨torusShift ab p, mem_torusShiftFinset_self hp⟩
  have hshift_val : ∀ p ∈ S,
      (torusShift ab p).1.val = p.1.val - rowMin S hS ∧
      (torusShift ab p).2.val = p.2.val - colMin S hS := fun p hp ↦
    ⟨by simpa [ab, sub_eq_add_neg] using zmod_sub_val_eq p.1 (rowMin_le hS hp),
     by simpa [ab, sub_eq_add_neg] using zmod_sub_val_eq p.2 (colMin_le hS hp)⟩
  have hcoord : ∀ q ∈ S', ∃ p ∈ S,
      q.1.val = p.1.val - rowMin S hS ∧ q.2.val = p.2.val - colMin S hS := fun q hq ↦ by
    have hp := mem_torusShiftFinset.mp hq
    refine ⟨q - ab, hp, ?_⟩
    simpa [torusShift_apply] using hshift_val (q - ab) hp
  obtain ⟨pr₀, hpr₀, hpr₀v⟩ := exists_mem_rowMin S hS
  obtain ⟨pc₀, hpc₀, hpc₀v⟩ := exists_mem_colMin S hS
  obtain ⟨pr₁, hpr₁, hpr₁v⟩ := exists_mem_rowMax S hS
  obtain ⟨pc₁, hpc₁, hpc₁v⟩ := exists_mem_colMax S hS
  have hrmin : rowMin S' hS' = 0 := Nat.eq_zero_of_le_zero <| by
    have h := rowMin_le hS' (mem_torusShiftFinset_self (ab := ab) hpr₀)
    rwa [(hshift_val pr₀ hpr₀).1, hpr₀v, Nat.sub_self] at h
  have hcmin : colMin S' hS' = 0 := Nat.eq_zero_of_le_zero <| by
    have h := colMin_le hS' (mem_torusShiftFinset_self (ab := ab) hpc₀)
    rwa [(hshift_val pc₀ hpc₀).2, hpc₀v, Nat.sub_self] at h
  have hrmax : rowMax S' hS' = rowSpan S hS := le_antisymm
    (by rw [rowMax_def, Finset.sup'_le_iff]; intro q hq
        obtain ⟨p, hp, hp1, _⟩ := hcoord q hq
        rw [hp1, rowSpan_def]; exact Nat.sub_le_sub_right (le_rowMax hS hp) _)
    (by have h := le_rowMax hS' (mem_torusShiftFinset_self (ab := ab) hpr₁)
        rwa [(hshift_val pr₁ hpr₁).1, hpr₁v] at h)
  have hcmax : colMax S' hS' = colSpan S hS := le_antisymm
    (by rw [colMax_def, Finset.sup'_le_iff]; intro q hq
        obtain ⟨p, hp, _, hp2⟩ := hcoord q hq
        rw [hp2, colSpan_def]; exact Nat.sub_le_sub_right (le_colMax hS hp) _)
    (by have h := le_colMax hS' (mem_torusShiftFinset_self (ab := ab) hpc₁)
        rwa [(hshift_val pc₁ hpc₁).2, hpc₁v] at h)
  exact ⟨ab, hS', hrmin, hcmin, hrmax, hcmax⟩

private lemma isSamplingPattern_torusShiftFinset {F : Type*} [Zero F] {s t : ℕ}
    (B : ZMod s × ZMod t → F) (c : ZMod s × ZMod t) (S : Finset (ZMod s × ZMod t))
    (hSamp : IsSamplingPattern B S) :
    IsSamplingPattern B (torusShiftFinset c S) := by
  let e : ↑S ≃ ↑(torusShiftFinset c S) :=
    { toFun := fun p ↦ ⟨torusShift c p.1, mem_torusShiftFinset_self p.2⟩
      invFun := fun q ↦ ⟨q.1 - c, mem_torusShiftFinset.mp q.2⟩
      left_inv := fun p ↦ Subtype.ext (by simp)
      right_inv := fun q ↦ Subtype.ext (by simp) }
  have hval (ab : ZMod s × ZMod t) (p : ↑S) :
      valuePattern B (torusShiftFinset c S) ab (e p) = valuePattern B S (ab + c) p := by
    simp [e, add_assoc, add_comm ab c]
  have hval' (ab : ZMod s × ZMod t) (q : ↑(torusShiftFinset c S)) :
      valuePattern B (torusShiftFinset c S) ab q = valuePattern B S (ab + c) (e.symm q) := by
    conv_lhs => rw [← e.apply_symm_apply q]
    exact hval ab (e.symm q)
  obtain ⟨hnz, hinj, hsurj⟩ := (isSamplingPattern_iff B S).mp hSamp
  rw [isSamplingPattern_iff]
  refine ⟨fun ab h0 ↦ hnz (ab + c) (funext fun p ↦ by rw [← hval ab p, h0]; rfl),
    fun ab₁ ab₂ hab ↦ add_right_cancel <| hinj (funext fun p ↦ by
      rw [← hval ab₁ p, ← hval ab₂ p, hab]), fun v hv ↦ ?_⟩
  obtain ⟨ab, hab⟩ := hsurj (v ∘ e) fun h0 ↦ hv <| funext fun q ↦ by
    simpa using congrFun h0 (e.symm q)
  exact ⟨ab - c, funext fun q ↦ by rw [hval' (ab - c) q, sub_add_cancel, hab]; simp⟩

/-- Toroidal translation preserves the sampling-pattern property. -/
theorem isSamplingPattern_torusShiftFinset_iff {F : Type*} [Zero F] {s t : ℕ}
    (B : ZMod s × ZMod t → F) (c : ZMod s × ZMod t) (S : Finset (ZMod s × ZMod t)) :
    IsSamplingPattern B (torusShiftFinset c S) ↔ IsSamplingPattern B S :=
  ⟨fun h ↦ by simpa [add_neg_cancel] using isSamplingPattern_torusShiftFinset B (-c) _ h,
   isSamplingPattern_torusShiftFinset B c S⟩

/-- Repaired `(s + I) × (t + J)` planar extension of an `s × t` torus `B`:
`B'_{u, v} = B_{u mod s, v mod t}`. -/
def planarExtendTorus {F : Type*} {s t : ℕ} (B : ZMod s × ZMod t → F) (I J : ℕ) :
    Fin (s + I) × Fin (t + J) → F :=
  fun uv ↦ B ((uv.1.1 : ZMod s), (uv.2.1 : ZMod t))
theorem planarExtendTorus_def {F : Type*} {s t : ℕ} (B : ZMod s × ZMod t → F) (I J : ℕ) :
    planarExtendTorus B I J = fun uv ↦ B ((uv.1.1 : ZMod s), (uv.2.1 : ZMod t)) := by rfl
@[simp, grind =] theorem planarExtendTorus_apply {F : Type*} {s t : ℕ}
    (B : ZMod s × ZMod t → F) (I J : ℕ) (uv : Fin (s + I) × Fin (t + J)) :
    planarExtendTorus B I J uv = B ((uv.1.1 : ZMod s), (uv.2.1 : ZMod t)) := by rfl

/-- Non-wrapping planar window of `B' : Fin (s + I) × Fin (t + J) → F` along `S` at anchor
`ab : Fin s × Fin t`, when every `(i, j) ∈ S` satisfies `i.val ≤ I` and `j.val ≤ J`. -/
def planarWindow {F : Type*} {s t I J : ℕ} (B' : Fin (s + I) × Fin (t + J) → F)
    (S : Finset (ZMod s × ZMod t)) (hS : ∀ p ∈ S, p.1.val ≤ I ∧ p.2.val ≤ J)
    (ab : Fin s × Fin t) : ↑S → F :=
  fun p ↦ B'
    (⟨ab.1.1 + p.1.1.val, Nat.add_lt_add_of_lt_of_le ab.1.2 (hS p.1 p.2).1⟩,
     ⟨ab.2.1 + p.1.2.val, Nat.add_lt_add_of_lt_of_le ab.2.2 (hS p.1 p.2).2⟩)
theorem planarWindow_def {F : Type*} {s t I J : ℕ} (B' : Fin (s + I) × Fin (t + J) → F)
    (S : Finset (ZMod s × ZMod t)) (hS : ∀ p ∈ S, p.1.val ≤ I ∧ p.2.val ≤ J)
    (ab : Fin s × Fin t) :
    planarWindow B' S hS ab = fun p ↦ B'
      (⟨ab.1.1 + p.1.1.val, Nat.add_lt_add_of_lt_of_le ab.1.2 (hS p.1 p.2).1⟩,
       ⟨ab.2.1 + p.1.2.val, Nat.add_lt_add_of_lt_of_le ab.2.2 (hS p.1 p.2).2⟩) := by rfl
@[simp, grind =] theorem planarWindow_apply {F : Type*} {s t I J : ℕ}
    (B' : Fin (s + I) × Fin (t + J) → F) (S : Finset (ZMod s × ZMod t))
    (hS : ∀ p ∈ S, p.1.val ≤ I ∧ p.2.val ≤ J) (ab : Fin s × Fin t) (p : ↑S) :
    planarWindow B' S hS ab p = B'
      (⟨ab.1.1 + p.1.1.val, Nat.add_lt_add_of_lt_of_le ab.1.2 (hS p.1 p.2).1⟩,
       ⟨ab.2.1 + p.1.2.val, Nat.add_lt_add_of_lt_of_le ab.2.2 (hS p.1 p.2).2⟩) := by rfl

/-- Evaluating `planarWindow` on `planarExtendTorus B I J` recovers `valuePattern B S`. -/
theorem planarWindow_planarExtendTorus_eq_valuePattern {F : Type*} {s t I J : ℕ}
    [NeZero s] [NeZero t] (B : ZMod s × ZMod t → F) (S : Finset (ZMod s × ZMod t))
    (hS : ∀ p ∈ S, p.1.val ≤ I ∧ p.2.val ≤ J) (ab : Fin s × Fin t) :
    planarWindow (planarExtendTorus B I J) S hS ab =
      valuePattern B S ((ab.1.1 : ZMod s), (ab.2.1 : ZMod t)) := by
  ext p
  simp only [planarWindow_apply, planarExtendTorus_apply, valuePattern_apply, torusShift_apply]
  congr 1; ext <;> simp [Nat.cast_add, add_comm]

/-- If `S` is a sampling pattern for `B` bounded by `(I, J)`, then the non-wrapping windows of
`planarExtendTorus B I J` on `Fin s × Fin t` are nonzero, pairwise distinct, and hit every
nonzero vector in `↑S → F` uniquely. -/
theorem isSamplingPattern_planarWindow {F : Type*} [Zero F] {s t I J : ℕ}
    [NeZero s] [NeZero t] {B : ZMod s × ZMod t → F} {S : Finset (ZMod s × ZMod t)}
    (hSamp : IsSamplingPattern B S) (hS : ∀ p ∈ S, p.1.val ≤ I ∧ p.2.val ≤ J) :
    (∀ ab : Fin s × Fin t, planarWindow (planarExtendTorus B I J) S hS ab ≠ 0) ∧
      Function.Injective (planarWindow (planarExtendTorus B I J) S hS) ∧
      ∀ v : ↑S → F, v ≠ 0 →
        ∃! ab : Fin s × Fin t, planarWindow (planarExtendTorus B I J) S hS ab = v := by
  let f : Fin s × Fin t → ZMod s × ZMod t := fun ab ↦ ((ab.1.1 : ZMod s), (ab.2.1 : ZMod t))
  have hbij : ∀ n [NeZero n], Function.Bijective (fun a : Fin n ↦ (a.1 : ZMod n)) :=
    fun n _ ↦ (Nat.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ Fin.ext <| by
      have hv := congrArg ZMod.val h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using hv, by simp⟩
  have hf_bij : Function.Bijective f := (hbij s).prodMap (hbij t)
  have heq (ab : Fin s × Fin t) :
      planarWindow (planarExtendTorus B I J) S hS ab = valuePattern B S (f ab) :=
    planarWindow_planarExtendTorus_eq_valuePattern B S hS ab
  obtain ⟨hnz, hinj, _⟩ := (isSamplingPattern_iff B S).mp hSamp
  refine ⟨fun ab ↦ by rw [heq ab]; exact hnz (f ab), fun ab₁ ab₂ h ↦ ?_, fun v hv ↦ ?_⟩
  · rw [heq ab₁, heq ab₂] at h; exact hf_bij.1 (hinj h)
  · obtain ⟨z, hz, hz_uniq⟩ := hSamp.existsUnique hv
    obtain ⟨ab, hab⟩ := hf_bij.2 z
    refine ⟨ab, by dsimp only; rw [heq ab, hab, hz], fun ab' hab' ↦ ?_⟩
    dsimp only at hab'; rw [heq ab'] at hab'
    exact hf_bij.1 ((hz_uniq (f ab') hab').trans hab.symm)

/-- Repaired Section 6.1 pipeline: any nonempty sampling pattern `S` has a toroidal translate
`S'` bounded by `(rowSpan S hS, colSpan S hS)` whose non-wrapping windows in the
`(s + rowSpan S hS) × (t + colSpan S hS)` planar extension realize every nonzero vector in
`↑S' → F` uniquely. -/
theorem exists_shifted_planarWindow_unique {F : Type*} [Zero F] {s t : ℕ}
    [NeZero s] [NeZero t] {B : ZMod s × ZMod t → F} {S : Finset (ZMod s × ZMod t)}
    (hS : S.Nonempty) (hSamp : IsSamplingPattern B S) :
    ∃ ab₀ : ZMod s × ZMod t, ∃ hbound : ∀ p ∈ torusShiftFinset ab₀ S,
      p.1.val ≤ rowSpan S hS ∧ p.2.val ≤ colSpan S hS,
      (∀ ab : Fin s × Fin t, planarWindow (planarExtendTorus B (rowSpan S hS) (colSpan S hS))
        (torusShiftFinset ab₀ S) hbound ab ≠ 0) ∧
      Function.Injective (planarWindow (planarExtendTorus B (rowSpan S hS) (colSpan S hS))
        (torusShiftFinset ab₀ S) hbound) ∧
      ∀ v : ↑(torusShiftFinset ab₀ S) → F, v ≠ 0 →
        ∃! ab : Fin s × Fin t, planarWindow (planarExtendTorus B (rowSpan S hS) (colSpan S hS))
          (torusShiftFinset ab₀ S) hbound ab = v := by
  obtain ⟨ab₀, hS', _, _, hrmax, hcmax⟩ := exists_torusShift_min_zero S hS
  have hbound : ∀ p ∈ torusShiftFinset ab₀ S,
      p.1.val ≤ rowSpan S hS ∧ p.2.val ≤ colSpan S hS := fun p hp ↦
    ⟨hrmax ▸ le_rowMax hS' hp, hcmax ▸ le_colMax hS' hp⟩
  exact ⟨ab₀, hbound, isSamplingPattern_planarWindow
    ((isSamplingPattern_torusShiftFinset_iff B ab₀ S).mpr hSamp) hbound⟩

/-- Non-wrapping anchor positions inside an `R × C` planar grid for a pattern `S`. -/
def nonwrappingAnchors {s t : ℕ} (R C : ℕ) (S : Finset (ZMod s × ZMod t)) :
    Finset (Fin R × Fin C) :=
  Finset.univ.filter fun ab ↦ ∀ p ∈ S, ab.1.1 + p.1.val < R ∧ ab.2.1 + p.2.val < C
theorem nonwrappingAnchors_def {s t : ℕ} (R C : ℕ) (S : Finset (ZMod s × ZMod t)) :
    nonwrappingAnchors R C S = Finset.univ.filter
      fun ab ↦ ∀ p ∈ S, ab.1.1 + p.1.val < R ∧ ab.2.1 + p.2.val < C := by rfl
@[simp, grind =] theorem mem_nonwrappingAnchors {s t : ℕ} (R C : ℕ)
    (S : Finset (ZMod s × ZMod t)) (ab : Fin R × Fin C) :
    ab ∈ nonwrappingAnchors R C S ↔
      ∀ p ∈ S, ab.1.1 + p.1.val < R ∧ ab.2.1 + p.2.val < C := by
  simp [nonwrappingAnchors_def]

/-- Non-wrapping planar window of an `R × C` array `B'` at `ab : ↑(nonwrappingAnchors R C S)`. -/
def planarAnchorWindow {F : Type*} {s t R C : ℕ} (B' : Fin R × Fin C → F)
    (S : Finset (ZMod s × ZMod t)) (ab : ↑(nonwrappingAnchors R C S)) : ↑S → F :=
  fun p ↦ B'
    (⟨ab.1.1.1 + p.1.1.val, ((mem_nonwrappingAnchors R C S ab.1).mp ab.2 p.1 p.2).1⟩,
     ⟨ab.1.2.1 + p.1.2.val, ((mem_nonwrappingAnchors R C S ab.1).mp ab.2 p.1 p.2).2⟩)
theorem planarAnchorWindow_def {F : Type*} {s t R C : ℕ} (B' : Fin R × Fin C → F)
    (S : Finset (ZMod s × ZMod t)) (ab : ↑(nonwrappingAnchors R C S)) :
    planarAnchorWindow B' S ab = fun p ↦ B'
      (⟨ab.1.1.1 + p.1.1.val, ((mem_nonwrappingAnchors R C S ab.1).mp ab.2 p.1 p.2).1⟩,
       ⟨ab.1.2.1 + p.1.2.val, ((mem_nonwrappingAnchors R C S ab.1).mp ab.2 p.1 p.2).2⟩) := by
  rfl
@[simp, grind =] theorem planarAnchorWindow_apply {F : Type*} {s t R C : ℕ}
    (B' : Fin R × Fin C → F) (S : Finset (ZMod s × ZMod t))
    (ab : ↑(nonwrappingAnchors R C S)) (p : ↑S) :
    planarAnchorWindow B' S ab p = B'
      (⟨ab.1.1.1 + p.1.1.val, ((mem_nonwrappingAnchors R C S ab.1).mp ab.2 p.1 p.2).1⟩,
       ⟨ab.1.2.1 + p.1.2.val, ((mem_nonwrappingAnchors R C S ab.1).mp ab.2 p.1 p.2).2⟩) := by
  rfl

/-- In an `R × C` grid with `R ≤ s + I - 1` and `C ≤ t + J - 1` (`1 ≤ s`, `1 ≤ t`), any
pattern `S` attaining row coordinate `I` and column coordinate `J` has at most
`(s - 1) * (t - 1) < s * t` non-wrapping anchor positions. -/
theorem card_nonwrappingAnchors_le_of_le {s t I J R C : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hR : R ≤ s + I - 1) (hC : C ≤ t + J - 1) {S : Finset (ZMod s × ZMod t)}
    (hI : ∃ p ∈ S, p.1.val = I) (hJ : ∃ q ∈ S, q.2.val = J) :
    (nonwrappingAnchors R C S).card ≤ (s - 1) * (t - 1) ∧
      (nonwrappingAnchors R C S).card < s * t := by
  obtain ⟨p, hp, hpI⟩ := hI; obtain ⟨q, hq, hqJ⟩ := hJ
  have hlt (ab : ↑(nonwrappingAnchors R C S)) : ab.1.1.1 < s - 1 ∧ ab.1.2.1 < t - 1 := by
    have hmem := (mem_nonwrappingAnchors R C S ab.1).mp ab.2
    have h1 := (hmem p hp).1; have h2 := (hmem q hq).2; omega
  let f : ↑(nonwrappingAnchors R C S) → Fin (s - 1) × Fin (t - 1) :=
    fun ab ↦ (⟨ab.1.1.1, (hlt ab).1⟩, ⟨ab.1.2.1, (hlt ab).2⟩)
  have hinj : Function.Injective f := fun a b hab ↦ Subtype.ext <| Prod.ext
    (Fin.ext (congrArg (fun x : Fin (s - 1) × Fin (t - 1) ↦ x.1.1) hab))
    (Fin.ext (congrArg (fun x : Fin (s - 1) × Fin (t - 1) ↦ x.2.1) hab))
  have hcard : (nonwrappingAnchors R C S).card ≤ (s - 1) * (t - 1) := by
    simpa using Fintype.card_le_of_injective f hinj
  have hlt_st : (s - 1) * (t - 1) < s * t := lt_of_le_of_lt
    (Nat.mul_le_mul_left (s - 1) (Nat.sub_le t 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hs Nat.one_pos) ht)
  exact ⟨hcard, hcard.trans_lt hlt_st⟩

/-- **Section 6.1 Dimension Erratum Impossibility**: When `R ≤ s + I - 1` and `C ≤ t + J - 1`
(covering the source's `(s + I - 1) × (t + J - 1)` array in line 712), if `S` is a sampling
pattern for `B` attaining coordinates `I` and `J`, no window map on `nonwrappingAnchors R C S`
(in particular `planarAnchorWindow B' S` for any `B' : Fin R × Fin C → F`) can cover all
nonzero vectors in `↑S → F`. -/
theorem not_planar_sub_one_bijective {F : Type*} [Zero F] {s t I J R C : ℕ}
    [NeZero s] [NeZero t] (hR : R ≤ s + I - 1) (hC : C ≤ t + J - 1)
    {B : ZMod s × ZMod t → F} {S : Finset (ZMod s × ZMod t)}
    (hSamp : IsSamplingPattern B S) (hI : ∃ p ∈ S, p.1.val = I)
    (hJ : ∃ q ∈ S, q.2.val = J) (w : ↑(nonwrappingAnchors R C S) → (↑S → F)) :
    ¬ (∀ v : ↑S → F, v ≠ 0 → ∃ ab : ↑(nonwrappingAnchors R C S), w ab = v) := by
  classical
  intro hw
  obtain ⟨hnz, hinjB, _⟩ := (isSamplingPattern_iff B S).mp hSamp
  have hex : ∀ ab₀ : ZMod s × ZMod t,
      ∃ ab : ↑(nonwrappingAnchors R C S), w ab = valuePattern B S ab₀ :=
    fun ab₀ ↦ hw (valuePattern B S ab₀) (hnz ab₀)
  choose f hf using hex
  have hinj : Function.Injective f := fun a b hab ↦
    hinjB ((hf a).symm.trans ((congrArg w hab).trans (hf b)))
  have hle : Fintype.card (ZMod s × ZMod t) ≤ Fintype.card ↑(nonwrappingAnchors R C S) :=
    Fintype.card_le_of_injective f hinj
  have hcard := (card_nonwrappingAnchors_le_of_le
    NeZero.one_le NeZero.one_le hR hC hI hJ).2
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_coe] at hle
  omega

/-- Concrete `3 × 5` erratum witness (`s = 3, t = 5, I = 1, J = 1`, `kroneckerPattern 3 5 2 2`):
an `(s + I - 1) × (t + J - 1) = 3 × 5` binary grid has at most `8` non-wrapping anchors,
whereas there are `15` nonzero `2 × 2` binary patterns, so no `3 × 5` binary array realizes
all nonzero `2 × 2` blocks without wrapping. -/
theorem example_planar_sub_one_three_five :
    let S := kroneckerPattern 3 5 2 2
    (nonwrappingAnchors (3 + 1 - 1) (5 + 1 - 1) S).card ≤ 8 ∧
    Fintype.card {v : ↑S → ZMod 2 // v ≠ 0} = 15 ∧
    ∀ (B' : Fin (3 + 1 - 1) × Fin (5 + 1 - 1) → ZMod 2),
      ¬ (∀ v : ↑S → ZMod 2, v ≠ 0 →
        ∃ ab : ↑(nonwrappingAnchors (3 + 1 - 1) (5 + 1 - 1) S),
          planarAnchorWindow B' S ab = v) := by
  classical
  intro S
  have hmem : ((1 : ZMod 3), (1 : ZMod 5)) ∈ S :=
    (mem_kroneckerPattern_iff (by omega) (by omega)).mpr ⟨by decide, by decide⟩
  have hle8 : (nonwrappingAnchors (3 + 1 - 1) (5 + 1 - 1) S).card ≤ 8 :=
    (card_nonwrappingAnchors_le_of_le (by omega) (by omega) le_rfl le_rfl
      ⟨(1, 1), hmem, by decide⟩ ⟨(1, 1), hmem, by decide⟩).1
  have hcard15 : Fintype.card {v : ↑S → ZMod 2 // v ≠ 0} = 15 := by
    have hS4 : S.card = 4 := card_kroneckerPattern (by omega) (by omega)
    rw [Fintype.card_subtype_compl (fun v : ↑S → ZMod 2 ↦ v = 0),
      Fintype.card_fun, Fintype.card_coe, hS4, ZMod.card,
      show Fintype.card {v : ↑S → ZMod 2 // v = 0} = 1 from Fintype.card_unique]
    decide
  refine ⟨hle8, hcard15, fun B' hw ↦ ?_⟩
  have hex : ∀ v : {v : ↑S → ZMod 2 // v ≠ 0},
      ∃ ab : ↑(nonwrappingAnchors (3 + 1 - 1) (5 + 1 - 1) S),
        planarAnchorWindow B' S ab = v.1 := fun v ↦ hw v.1 v.2
  choose f hf using hex
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ Subtype.ext <|
    (hf v₁).symm.trans ((congrArg (planarAnchorWindow B' S) h).trans (hf v₂))
  have hle := Fintype.card_le_of_injective f hinj
  rw [hcard15, Fintype.card_coe] at hle
  omega

end PlanarExtension

end Papers.arxiv_2506_19605
