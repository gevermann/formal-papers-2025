module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.AntipathSeq
public import Papers.arxiv_2506_11866.DoubleCoverTransfer

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anticycle-to-Antipath Extension (Klimošová–Stein Lemma 9)

This module formalizes Lemma 9 of `arXiv:2506.11866` ("Antidirected paths in
oriented graphs", originally due to Klimošová–Stein) under standard Lean axioms: for every integer
`k ≥ 1`, any finite oriented graph `G` with `(k : ℝ) / 2 < minPseudoSemidegree G` containing an
anticycle of length `m + 1` with `m < k` also contains an antipath of length `m + 1`.

## Main declarations

- `Papers.arxiv_2506_11866.containsSomeAntipathOfLength_succ_of_containsAnticycleOfLength`

## Source correspondence

- `new_main.tex`:
  - Section 2, Lemma 9:
    `containsSomeAntipathOfLength_succ_of_containsAnticycleOfLength`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section AnticycleExtension

private lemma zmod_add_val_mod_two {m : ℕ} (heven : Even (m + 1))
    (x y : ZMod (m + 1)) : (x + y).val % 2 = (x.val + y.val) % 2 := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp heven)]

private lemma zmod_one_val {m : ℕ} (hm : 1 ≤ m) :
    (1 : ZMod (m + 1)).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

private lemma anticycle_adj_next {V : Type*} {H : Digraph V} {m : ℕ}
    (f : (anticycle m).Copy H) (i : ZMod (m + 1)) :
    if i.val % 2 = 0 then H.Adj (f i) (f (i + 1)) else H.Adj (f (i + 1)) (f i) := by
  by_cases hev : i.val % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    apply f.map_adj
    rw [anticycle_def, Digraph.orientedCycle_adj]
    exact .inl ⟨rfl, by simp [hev]⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
    apply f.map_adj
    rw [anticycle_def, Digraph.orientedCycle_adj]
    exact .inr ⟨rfl, by simp [hev]⟩

/-- Given `f : (anticycle m).Copy H` (`Even (m + 1)`), an odd anchor `j : ZMod (m + 1)`
with `j.val % 2 = 1`, and `w ∉ Set.range f` with `H.Adj w (f j)`, constructs an antipath of length
`m + 1` in `H`. -/
private theorem containsSome_succ_of_anticycle_in_odd {V : Type*} {H : Digraph V}
    {m : ℕ} (heven : Even (m + 1)) (f : (anticycle m).Copy H)
    (j : ZMod (m + 1)) (hj : j.val % 2 = 1) {w : V} (hw : w ∉ Set.range f)
    (hadj : H.Adj w (f j)) :
    ContainsSomeAntipathOfLength H (m + 1) := by
  let g : Fin (m + 2) → V := fun r ↦
    if hr : r.val = 0 then w
    else f (j + ((r.val - 1 : ℕ) : ZMod (m + 1)))
  have hg_inj : Injective g := by
    intro r₁ r₂ hr
    dsimp only [g] at hr
    by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
    · ext; omega
    · simp only [h1, h2, ↓reduceDIte] at hr; exact absurd ⟨_, hr.symm⟩ hw
    · simp only [h1, h2, ↓reduceDIte] at hr; exact absurd ⟨_, hr⟩ hw
    · simp only [h1, h2, ↓reduceDIte] at hr
      have hzeq := f.injective hr
      have hnat : (((r₁.val - 1 : ℕ) : ZMod (m + 1))) = (((r₂.val - 1 : ℕ) : ZMod (m + 1))) :=
        add_left_cancel hzeq
      have hval1 : (((r₁.val - 1 : ℕ) : ZMod (m + 1))).val = r₁.val - 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; have := r₁.isLt; omega
      have hval2 : (((r₂.val - 1 : ℕ) : ZMod (m + 1))).val = r₂.val - 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt]; have := r₂.isLt; omega
      have heq := congrArg ZMod.val hnat
      rw [hval1, hval2] at heq
      ext; omega
  have hval_sub1 : ∀ {n : ℕ}, n - 1 < m + 1 →
      (((n - 1 : ℕ) : ZMod (m + 1))).val = n - 1 := fun {n} hn ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  let hcopy : (antipath true (m + 1)).Copy H :=
    { toHom :=
        { toFun := g
          map_rel' := fun {a b} hab ↦ by
            rw [antipath_def, Digraph.orientedPath_adj] at hab
            rcases hab with ⟨ha, h1, hd⟩ | ⟨hb, h1, hd⟩
            · have hev : a.val % 2 = 0 := by
                by_contra hodd; simp [antipathDirs_apply, hodd] at hd
              rcases eq_or_ne a.val 0 with ha0 | hapos
              · have hb1 : b.val = 1 := by omega
                have hb0 : b.val ≠ 0 := by omega
                dsimp only [g]
                rw [dite_eq_left_iff.mpr (fun h ↦ absurd ha0 h),
                  dite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
                simpa [hb1] using hadj
              · have hb0 : b.val ≠ 0 := by omega
                dsimp only [g]
                rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hapos),
                  dite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
                have hnext := anticycle_adj_next f (j + ((a.val - 1 : ℕ) : ZMod (m + 1)))
                have hpar : (j + ((a.val - 1 : ℕ) : ZMod (m + 1))).val % 2 = 0 := by
                  rw [zmod_add_val_mod_two heven, hval_sub1 (by have := a.isLt; omega)]
                  omega
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)] at hnext
                have hstep : j + ((a.val - 1 : ℕ) : ZMod (m + 1)) + 1 =
                    j + ((b.val - 1 : ℕ) : ZMod (m + 1)) := by
                  rw [add_assoc]
                  congr 1
                  norm_cast
                  have : a.val - 1 + 1 = b.val - 1 := by omega
                  rw [this]
                rwa [hstep] at hnext
            · have hodd : b.val % 2 ≠ 0 := by
                intro hev; simp [antipathDirs_apply, hev] at hd
              have ha0 : a.val ≠ 0 := by omega
              have hb0 : b.val ≠ 0 := by omega
              dsimp only [g]
              rw [dite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
                dite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
              have hnext := anticycle_adj_next f (j + ((b.val - 1 : ℕ) : ZMod (m + 1)))
              have hpar : (j + ((b.val - 1 : ℕ) : ZMod (m + 1))).val % 2 = 1 := by
                rw [zmod_add_val_mod_two heven, hval_sub1 (by have := b.isLt; omega)]
                omega
              have hpar' : ¬ (j + ((b.val - 1 : ℕ) : ZMod (m + 1))).val % 2 = 0 := by omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpar')] at hnext
              have hstep : j + ((b.val - 1 : ℕ) : ZMod (m + 1)) + 1 =
                  j + ((a.val - 1 : ℕ) : ZMod (m + 1)) := by
                rw [add_assoc]
                congr 1
                norm_cast
                have : b.val - 1 + 1 = a.val - 1 := by omega
                rw [this]
              rwa [hstep] at hnext }
      injective' := hg_inj }
  exact ⟨true, ⟨hcopy⟩⟩

/-- Given `f : (anticycle m).Copy H` (`3 ≤ m`, `Even (m + 1)`), an even anchor `j : ZMod (m + 1)`
with `j.val % 2 = 0`, and `w ∉ Set.range f` with `H.Adj (f j) w`, builds an antipath of length
`m + 1` in `H`. -/
private theorem containsSome_succ_of_anticycle_out_even {V : Type*} {H : Digraph V}
    {m : ℕ} (hm : 3 ≤ m) (heven : Even (m + 1)) (f : (anticycle m).Copy H)
    (j : ZMod (m + 1)) (hj : j.val % 2 = 0) {w : V} (hw : w ∉ Set.range f)
    (hadj : H.Adj (f j) w) :
    ContainsSomeAntipathOfLength H (m + 1) := by
  let frev : (anticycle m).Copy H.reverse :=
    { toHom :=
        { toFun := fun i ↦ f (i + 1)
          map_rel' := fun {a b} hab ↦ by
            change H.Adj (f (b + 1)) (f (a + 1))
            rw [anticycle_def, Digraph.orientedCycle_adj] at hab
            rcases hab with ⟨rfl, ha⟩ | ⟨rfl, hb⟩
            · have ha_even : a.val % 2 = 0 := by simpa using ha
              have ha1_odd : (a + 1).val % 2 = 1 := by
                rw [zmod_add_val_mod_two heven, zmod_one_val (by omega)]; omega
              have hnext := anticycle_adj_next f (a + 1)
              have ha1_n0 : ¬ (a + 1).val % 2 = 0 := by omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha1_n0)] at hnext
              exact hnext
            · have hb_even : b.val % 2 ≠ 0 := by simpa using hb
              have hb1_even : (b + 1).val % 2 = 0 := by
                rw [zmod_add_val_mod_two heven, zmod_one_val (by omega)]
                have := b.val.mod_lt (by decide : 0 < 2)
                omega
              have hnext := anticycle_adj_next f (b + 1)
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb1_even h)] at hnext
              exact hnext }
      injective' := f.injective.comp (add_left_injective 1) }
  have hj1_odd : (j - 1).val % 2 = 1 := by
    have h1 : (j - 1) + 1 = j := sub_add_cancel j 1
    have hmod := zmod_add_val_mod_two heven (j - 1) 1
    rw [h1, zmod_one_val (by omega)] at hmod
    omega
  have hw' : w ∉ Set.range frev := by
    rintro ⟨i, hi⟩
    exact hw ⟨i + 1, hi⟩
  have hadj' : H.reverse.Adj w (frev (j - 1)) := by
    change H.Adj (f (j - 1 + 1)) w
    simpa [sub_add_cancel] using hadj
  exact (containsSomeAntipathOfLength_reverse_iff (G := H) (m := m + 1)).mp
    (containsSome_succ_of_anticycle_in_odd heven frev (j - 1) hj1_odd hw' hadj')

/-- Given `B : AntipathSeq H (2 * s + 1)` (`1 ≤ s`) with `H.Adj (B 1) (B (2s + 1))`,
`H.Adj (B 1) u₁`, `H.Adj u₂ u₁`, and `u₁, u₂ ∉ Set.range B` (`u₁ ≠ u₂`), constructs the
`(2 * s + 2)`-antipath `B 2 → B 3 ← ... → B (2s + 1) ← B 1 → u₁ ← u₂`. -/
private theorem containsSome_anticycle_ext_second {V : Type*} {H : Digraph V} {s : ℕ}
    (hs : 1 ≤ s) (B : AntipathSeq H (2 * s + 1)) {u₁ u₂ : V}
    (hu₁ : u₁ ∉ Set.range B) (hu₂ : u₂ ∉ Set.range B)
    (hadj_last : H.Adj (B ⟨1, by omega⟩) (B ⟨2 * s + 1, by omega⟩))
    (hBu₁ : H.Adj (B ⟨1, by omega⟩) u₁) (hu₂₁ : H.Adj u₂ u₁) (hne : u₁ ≠ u₂) :
    ContainsSomeAntipathOfLength H (2 * s + 2) := by
  let g : Fin (2 * s + 3) → V := fun r ↦
    if hr : r.val < 2 * s then B ⟨r.val + 2, by omega⟩
    else if hr2 : r.val = 2 * s then B ⟨1, by omega⟩
    else if hr3 : r.val = 2 * s + 1 then u₁
    else u₂
  have hg_inj : Injective g := by
    intro r₁ r₂ hr
    dsimp only [g] at hr
    by_cases h1 : r₁.val < 2 * s <;> by_cases h2 : r₂.val < 2 * s
    · rw [dite_eq_left h1, dite_eq_left h2] at hr
      have hv : r₁.val + 2 = r₂.val + 2 := congrArg Fin.val (B.inj hr)
      ext; omega
    · rw [dite_eq_left h1, dite_eq_right h2] at hr
      by_cases h2a : r₂.val = 2 * s
      · rw [dite_eq_left h2a] at hr
        have hv : r₁.val + 2 = 1 := congrArg Fin.val (B.inj hr)
        omega
      · rw [dite_eq_right h2a] at hr
        by_cases h2b : r₂.val = 2 * s + 1
        · rw [dite_eq_left h2b] at hr; exact absurd ⟨_, hr⟩ hu₁
        · rw [dite_eq_right h2b] at hr; exact absurd ⟨_, hr⟩ hu₂
    · rw [dite_eq_right h1, dite_eq_left h2] at hr
      by_cases h1a : r₁.val = 2 * s
      · rw [dite_eq_left h1a] at hr
        have hv : 1 = r₂.val + 2 := congrArg Fin.val (B.inj hr)
        omega
      · rw [dite_eq_right h1a] at hr
        by_cases h1b : r₁.val = 2 * s + 1
        · rw [dite_eq_left h1b] at hr; exact absurd ⟨_, hr.symm⟩ hu₁
        · rw [dite_eq_right h1b] at hr; exact absurd ⟨_, hr.symm⟩ hu₂
    · rw [dite_eq_right h1, dite_eq_right h2] at hr
      by_cases h1a : r₁.val = 2 * s <;> by_cases h2a : r₂.val = 2 * s
      · ext; omega
      · rw [dite_eq_left h1a, dite_eq_right h2a] at hr
        by_cases h2b : r₂.val = 2 * s + 1
        · rw [dite_eq_left h2b] at hr; exact absurd ⟨_, hr⟩ hu₁
        · rw [dite_eq_right h2b] at hr; exact absurd ⟨_, hr⟩ hu₂
      · rw [dite_eq_right h1a, dite_eq_left h2a] at hr
        by_cases h1b : r₁.val = 2 * s + 1
        · rw [dite_eq_left h1b] at hr; exact absurd ⟨_, hr.symm⟩ hu₁
        · rw [dite_eq_right h1b] at hr; exact absurd ⟨_, hr.symm⟩ hu₂
      · rw [dite_eq_right h1a, dite_eq_right h2a] at hr
        by_cases h1b : r₁.val = 2 * s + 1 <;> by_cases h2b : r₂.val = 2 * s + 1
        · ext; omega
        · rw [dite_eq_left h1b, dite_eq_right h2b] at hr; exact absurd hr hne
        · rw [dite_eq_right h1b, dite_eq_left h2b] at hr; exact absurd hr.symm hne
        · have := r₁.isLt; have := r₂.isLt; ext; omega
  let Bext : AntipathSeq H (2 * s + 2) :=
    { toFun := g
      inj := hg_inj
      adj_step := fun r ↦ by
        by_cases hlt : r.val + 1 < 2 * s
        · have h1 : r.castSucc.val < 2 * s := by simp; omega
          have h2 : r.succ.val < 2 * s := by simp; omega
          dsimp only [g]
          rw [dite_eq_left h1, dite_eq_left h2]
          have hr2 : r.val + 2 < 2 * s + 1 := by omega
          have hstep := B.adj_step ⟨r.val + 2, hr2⟩
          have hc : (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).castSucc =
              ⟨r.castSucc.val + 2, by omega⟩ := by ext; simp
          have hs' : (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).succ =
              ⟨r.succ.val + 2, by omega⟩ := by ext; simp
          rw [hc, hs'] at hstep
          by_cases hev : r.val % 2 = 0
          · have hev2 : (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
              change (r.val + 2) % 2 = 0; omega
            simp only [hev, ↓reduceIte]
            simp only [hev2, ↓reduceIte] at hstep
            exact hstep
          · have hodd2 : ¬ (⟨r.val + 2, hr2⟩ : Fin (2 * s + 1)).val % 2 = 0 := by
              change ¬ (r.val + 2) % 2 = 0; omega
            simp only [hev, ↓reduceIte]
            simp only [hodd2, ↓reduceIte] at hstep
            exact hstep
        · by_cases heq1 : r.val = 2 * s - 1
          · have hodd : ¬ r.val % 2 = 0 := by omega
            have h1 : r.castSucc.val < 2 * s := by simp; omega
            have h2 : ¬ r.succ.val < 2 * s := by simp; omega
            have h2a : r.succ.val = 2 * s := by simp; omega
            simp only [hodd, ↓reduceIte]
            dsimp only [g]
            rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h2a]
            have hidx : (⟨r.castSucc.val + 2, by omega⟩ : Fin (2 * s + 2)) =
                ⟨2 * s + 1, by omega⟩ :=
              Fin.ext (by change r.castSucc.val + 2 = 2 * s + 1; simp; omega)
            rw [hidx]
            exact hadj_last
          · by_cases heq2 : r.val = 2 * s
            · have hev : r.val % 2 = 0 := by omega
              have h1 : ¬ r.castSucc.val < 2 * s := by simp; omega
              have h1a : r.castSucc.val = 2 * s := by simp [heq2]
              have h2 : ¬ r.succ.val < 2 * s := by simp; omega
              have h2a : r.succ.val ≠ 2 * s := by simp; omega
              have h2b : r.succ.val = 2 * s + 1 := by simp [heq2]
              simp only [hev, ↓reduceIte]
              dsimp only [g]
              rw [dite_eq_right h1, dite_eq_left h1a, dite_eq_right h2, dite_eq_right h2a,
                dite_eq_left h2b]
              exact hBu₁
            · have hr_eq : r.val = 2 * s + 1 := by have := r.isLt; omega
              have hodd : ¬ r.val % 2 = 0 := by omega
              have h1 : ¬ r.castSucc.val < 2 * s := by simp; omega
              have h1a : r.castSucc.val ≠ 2 * s := by simp; omega
              have h1b : r.castSucc.val = 2 * s + 1 := by simp [hr_eq]
              have h2 : ¬ r.succ.val < 2 * s := by simp; omega
              have h2a : r.succ.val ≠ 2 * s := by simp; omega
              have h2b : r.succ.val ≠ 2 * s + 1 := by simp; omega
              simp only [hodd, ↓reduceIte]
              dsimp only [g]
              rw [dite_eq_right h1, dite_eq_right h1a, dite_eq_left h1b, dite_eq_right h2,
                dite_eq_right h2a, dite_eq_right h2b]
              exact hu₂₁ }
  exact ⟨true, ⟨Bext.toCopy⟩⟩

/-- Given `C : AntipathSeq H (2 * s + 1)` (`1 ≤ s`) with `H.Adj (C 0) (C (2s))`,
`H.Adj w₁ (C (2s))`, `H.Adj w₁ w₂`, and `w₁, w₂ ∉ Set.range C` (`w₁ ≠ w₂`), constructs the
`(2 * s + 2)`-antipath `w₂ ← w₁ → C (2s) ← C 0 → C 1 ← ... → C (2s - 1)` in `H.reverse`
(equivalently, `ContainsSomeAntipathOfLength H (2 * s + 2)`). -/
private theorem containsSome_anticycle_ext_penultimate {V : Type*} {H : Digraph V} {s : ℕ}
    (hs : 1 ≤ s) (C : AntipathSeq H (2 * s + 1)) {w₁ w₂ : V}
    (hw₁ : w₁ ∉ Set.range C) (hw₂ : w₂ ∉ Set.range C)
    (hadj_zero : H.Adj (C 0) (C ⟨2 * s, by omega⟩))
    (hw₁C : H.Adj w₁ (C ⟨2 * s, by omega⟩)) (hw₁₂ : H.Adj w₁ w₂) (hne : w₁ ≠ w₂) :
    ContainsSomeAntipathOfLength H (2 * s + 2) := by
  let B : AntipathSeq H.reverse (2 * s + 1) := C.reverseSeqOfOdd ⟨s, rfl⟩
  have hw₁B : w₁ ∉ Set.range B := fun ⟨i, hi⟩ ↦ hw₁ ⟨i.rev, hi⟩
  have hw₂B : w₂ ∉ Set.range B := fun ⟨i, hi⟩ ↦ hw₂ ⟨i.rev, hi⟩
  have hB1 : B ⟨1, by omega⟩ = C ⟨2 * s, by omega⟩ := by
    change C (⟨1, by omega⟩ : Fin (2 * s + 2)).rev = C ⟨2 * s, by omega⟩
    exact congrArg C (Fin.ext (by
      rw [Fin.val_rev]
      have h1 : (⟨1, by omega⟩ : Fin (2 * s + 2)).val = 1 := rfl
      have h2s : (⟨2 * s, by omega⟩ : Fin (2 * s + 2)).val = 2 * s := rfl
      rw [h1, h2s]; omega))
  have hBlast : B ⟨2 * s + 1, by omega⟩ = C 0 := by
    change C (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).rev = C 0
    exact congrArg C (Fin.ext (by
      rw [Fin.val_rev]
      have h0 : (0 : Fin (2 * s + 2)).val = 0 := rfl
      have h2s1 : (⟨2 * s + 1, by omega⟩ : Fin (2 * s + 2)).val = 2 * s + 1 := rfl
      rw [h0, h2s1]; omega))
  have hadj_last' : H.reverse.Adj (B ⟨1, by omega⟩) (B ⟨2 * s + 1, by omega⟩) := by
    rw [hB1, hBlast]
    exact hadj_zero
  have hBw₁' : H.reverse.Adj (B ⟨1, by omega⟩) w₁ := by
    rw [hB1]; exact hw₁C
  have hw₂₁' : H.reverse.Adj w₂ w₁ := hw₁₂
  exact containsSomeAntipathOfLength_reverse_iff.mp
    (containsSome_anticycle_ext_second hs B hw₁B hw₂B hadj_last' hBw₁' hw₂₁' hne)

/-- Core contradiction in `H` for Lemma 9: if `H` is oriented with `H.minSemidegree ≥ s + 2`
(`1 ≤ s`) and contains `(anticycle (2 * s + 1))`, then `H` contains an antipath of length
`2 * s + 2`. -/
private theorem exists_antipath_succ_of_anticycle_in_doubleCover {W : Type*} [Fintype W]
    (H : Digraph W) (hH_or : H.IsOriented) {s : ℕ} (hs : 1 ≤ s)
    (hH_deg : s + 2 ≤ H.minSemidegree) (f : (anticycle (2 * s + 1)).Copy H) :
    ContainsSomeAntipathOfLength H (2 * s + 2) := by
  classical
  have hm3 : 3 ≤ 2 * s + 1 := by omega
  have heven : Even (2 * s + 1 + 1) := ⟨s + 1, by omega⟩
  by_contra hno
  let Cset : Finset W := Finset.univ.image f
  have hCset_card : Cset.card = 2 * s + 2 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
  let E : Finset W :=
    (Finset.univ : Finset (Fin (s + 1))).image (fun i ↦ f ((2 * i.val : ℕ) : ZMod (2 * s + 2)))
  let O : Finset W :=
    (Finset.univ : Finset (Fin (s + 1))).image
      (fun i ↦ f ((2 * i.val + 1 : ℕ) : ZMod (2 * s + 2)))
  have hE_inj : Injective (fun i : Fin (s + 1) ↦ f ((2 * i.val : ℕ) : ZMod (2 * s + 2))) := by
    intro i₁ i₂ heq
    have hv := congrArg ZMod.val (f.injective heq)
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    ext; omega
  have hO_inj :
      Injective (fun i : Fin (s + 1) ↦ f ((2 * i.val + 1 : ℕ) : ZMod (2 * s + 2))) := by
    intro i₁ i₂ heq
    have hv := congrArg ZMod.val (f.injective heq)
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    ext; omega
  have hE_card : E.card = s + 1 := by
    rw [Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin]
  have hO_card : O.card = s + 1 := by
    rw [Finset.card_image_of_injective _ hO_inj, Finset.card_univ, Fintype.card_fin]
  have hEO_disj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro x hxE hxO
    rw [Finset.mem_image] at hxE hxO
    obtain ⟨i, _, rfl⟩ := hxE
    obtain ⟨j, _, hj⟩ := hxO
    have hv := congrArg ZMod.val (f.injective hj)
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hEO_eq : E ∪ O = Cset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, E, O, Cset]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro ⟨r, rfl⟩
      have hr : r.val < 2 * s + 2 := by have := ZMod.val_lt r; omega
      by_cases hev : r.val % 2 = 0
      · left; refine ⟨⟨r.val / 2, by omega⟩, congrArg f (by
          apply ZMod.val_injective; dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)⟩
      · right; refine ⟨⟨r.val / 2, by omega⟩, congrArg f (by
          apply ZMod.val_injective; dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)⟩
  have no_ext_out_E : ∀ x ∈ E, ∀ w ∉ Cset, ¬ H.Adj x w := by
    intro x hx w hw hadj
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have hi : ((2 * i.val : ℕ) : ZMod (2 * s + 2)).val % 2 = 0 := by
      have := i.isLt
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (a := 2 * i.val) (b := 2 * s + 2) (by omega)]; omega
    have hw_range : w ∉ Set.range f := fun ⟨r, hr⟩ ↦ hw (by
      rw [Finset.mem_image]; exact ⟨r, Finset.mem_univ _, hr⟩)
    exact hno (containsSome_succ_of_anticycle_out_even hm3 heven f _ hi hw_range hadj)
  have no_ext_in_O : ∀ y ∈ O, ∀ w ∉ Cset, ¬ H.Adj w y := by
    intro y hy w hw hadj
    rw [Finset.mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    have hi : ((2 * i.val + 1 : ℕ) : ZMod (2 * s + 2)).val % 2 = 1 := by
      have := i.isLt
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (a := 2 * i.val + 1) (b := 2 * s + 2) (by omega)]
      omega
    have hw_range : w ∉ Set.range f := fun ⟨r, hr⟩ ↦ hw (by
      rw [Finset.mem_image]; exact ⟨r, Finset.mem_univ _, hr⟩)
    exact hno (containsSome_succ_of_anticycle_in_odd heven f _ hi hw_range hadj)
  have exists_two_ext_in : ∀ x ∈ E,
      ∃ w₁ ∉ Cset, ∃ w₂ ∉ Cset, H.Adj w₁ x ∧ H.Adj w₁ w₂ ∧ w₁ ≠ w₂ := by
    intro x hx
    have hxC : x ∈ Cset := hEO_eq ▸ Finset.mem_union_left O hx
    have hout_sub : (H.outNeighborSet x).toFinset ⊆ Cset \ {x} := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      have hadj : H.Adj x w := by simpa using hw
      refine ⟨?_, fun heq ↦ hH_or.isLoopless x (heq ▸ hadj)⟩
      by_contra hnot
      exact no_ext_out_E x hx w hnot hadj
    have hCdiff : (Cset \ {x}).card = 2 * s + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxC),
        hCset_card, Finset.card_singleton]
      omega
    have hdisj : Disjoint (H.outNeighborSet x).toFinset
        ((H.inNeighborSet x).toFinset ∩ Cset) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hH_or (by simpa using hw1) (by simpa using (Finset.mem_inter.mp hw2).1)
    have hunion_sub : (H.outNeighborSet x).toFinset ∪
        ((H.inNeighborSet x).toFinset ∩ Cset) ⊆ Cset \ {x} := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact hout_sub h1
      · rw [Finset.mem_inter] at h2
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨h2.2, fun heq ↦ ?_⟩
        have hadj : H.Adj w x := by simpa using h2.1
        rw [heq] at hadj
        exact hH_or.isLoopless x hadj
    have hsum := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, hCdiff] at hsum
    have hout_ge : s + 2 ≤ (H.outNeighborSet x).toFinset.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_outDegree x)
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hin_ge : s + 2 ≤ (H.inNeighborSet x).toFinset.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_inDegree x)
      rw [Digraph.inDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hin_not_sub : ¬ (H.inNeighborSet x).toFinset ⊆ Cset := by
      intro hsub
      have hle := Finset.card_le_card (Finset.subset_inter (Subset.rfl) hsub)
      omega
    rw [Finset.not_subset] at hin_not_sub
    obtain ⟨w₁, hw₁_in, hw₁_notin⟩ := hin_not_sub
    have hw₁_adj : H.Adj w₁ x := by simpa using hw₁_in
    have hw₁_out_ge : s + 2 ≤ (H.outNeighborSet w₁).toFinset.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_outDegree w₁)
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hw₁_not_sub : ¬ (H.outNeighborSet w₁).toFinset ⊆ E := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    rw [Finset.not_subset] at hw₁_not_sub
    obtain ⟨w₂, hw₂_out, hw₂_notinE⟩ := hw₁_not_sub
    have hw₂_adj : H.Adj w₁ w₂ := by simpa using hw₂_out
    have hw₂_notinO : w₂ ∉ O := fun hw₂O ↦ no_ext_in_O w₂ hw₂O w₁ hw₁_notin hw₂_adj
    have hw₂_notin : w₂ ∉ Cset := fun hw₂C ↦ by
      rw [← hEO_eq, Finset.mem_union] at hw₂C
      exact hw₂C.elim hw₂_notinE hw₂_notinO
    exact ⟨w₁, hw₁_notin, w₂, hw₂_notin, hw₁_adj, hw₂_adj, hH_or.isLoopless.ne_of_adj hw₂_adj⟩
  have exists_two_ext_out : ∀ y ∈ O,
      ∃ u₁ ∉ Cset, ∃ u₂ ∉ Cset, H.Adj y u₁ ∧ H.Adj u₂ u₁ ∧ u₁ ≠ u₂ := by
    intro y hy
    have hyC : y ∈ Cset := hEO_eq ▸ Finset.mem_union_right E hy
    have hin_sub : (H.inNeighborSet y).toFinset ⊆ Cset \ {y} := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      have hadj : H.Adj w y := by simpa using hw
      refine ⟨?_, fun heq ↦ hH_or.isLoopless y (heq ▸ hadj)⟩
      by_contra hnot
      exact no_ext_in_O y hy w hnot hadj
    have hCdiff : (Cset \ {y}).card = 2 * s + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyC),
        hCset_card, Finset.card_singleton]
      omega
    have hdisj : Disjoint (H.inNeighborSet y).toFinset
        ((H.outNeighborSet y).toFinset ∩ Cset) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hH_or (by simpa using (Finset.mem_inter.mp hw2).1) (by simpa using hw1)
    have hunion_sub : (H.inNeighborSet y).toFinset ∪
        ((H.outNeighborSet y).toFinset ∩ Cset) ⊆ Cset \ {y} := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact hin_sub h1
      · rw [Finset.mem_inter] at h2
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨h2.2, fun heq ↦ ?_⟩
        have hadj : H.Adj y w := by simpa using h2.1
        rw [heq] at hadj
        exact hH_or.isLoopless y hadj
    have hsum := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj, hCdiff] at hsum
    have hin_ge : s + 2 ≤ (H.inNeighborSet y).toFinset.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_inDegree y)
      rw [Digraph.inDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hout_ge : s + 2 ≤ (H.outNeighborSet y).toFinset.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_outDegree y)
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hout_not_sub : ¬ (H.outNeighborSet y).toFinset ⊆ Cset := by
      intro hsub
      have hle := Finset.card_le_card (Finset.subset_inter (Subset.rfl) hsub)
      omega
    rw [Finset.not_subset] at hout_not_sub
    obtain ⟨u₁, hu₁_out, hu₁_notin⟩ := hout_not_sub
    have hu₁_adj : H.Adj y u₁ := by simpa using hu₁_out
    have hu₁_in_ge : s + 2 ≤ (H.inNeighborSet u₁).toFinset.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_inDegree u₁)
      rw [Digraph.inDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hu₁_not_sub : ¬ (H.inNeighborSet u₁).toFinset ⊆ O := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    rw [Finset.not_subset] at hu₁_not_sub
    obtain ⟨u₂, hu₂_in, hu₂_notinO⟩ := hu₁_not_sub
    have hu₂_adj : H.Adj u₂ u₁ := by simpa using hu₂_in
    have hu₂_notinE : u₂ ∉ E := fun hu₂E ↦ no_ext_out_E u₂ hu₂E u₁ hu₁_notin hu₂_adj
    have hu₂_notin : u₂ ∉ Cset := fun hu₂C ↦ by
      rw [← hEO_eq, Finset.mem_union] at hu₂C
      exact hu₂C.elim hu₂_notinE hu₂_notinO
    exact ⟨u₁, hu₁_notin, u₂, hu₂_notin, hu₁_adj, hu₂_adj,
      (hH_or.isLoopless.ne_of_adj hu₂_adj).symm⟩
  let A : AntipathSeq H (2 * s + 1) :=
    { toFun := fun r ↦ f (r.val : ZMod (2 * s + 2))
      inj := fun r₁ r₂ hr ↦ by
        have hv := congrArg ZMod.val (f.injective hr)
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by have := r₁.isLt; omega),
          Nat.mod_eq_of_lt (by have := r₂.isLt; omega)] at hv
        ext; exact hv
      adj_step := fun r ↦ by
        have hadj := anticycle_adj_next f (r.val : ZMod (2 * s + 2))
        have hval : ((r.val : ZMod (2 * s + 2))).val = r.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := r.isLt; omega)]
        have hsucc : (r.val : ZMod (2 * s + 2)) + 1 = (r.succ.val : ZMod (2 * s + 2)) := by
          simp [Nat.cast_succ]
        rw [hval, hsucc] at hadj
        simpa using hadj }
  have hA_range : Set.range A = (Cset : Set W) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Cset, A]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      have hz : z.val < 2 * s + 2 := by have := ZMod.val_lt z; omega
      refine ⟨⟨z.val, hz⟩, congrArg f ?_⟩
      simp
  have hA_par : ∀ r : Fin (2 * s + 2),
      (r.val % 2 = 0 → A r ∈ E) ∧ (r.val % 2 = 1 → A r ∈ O) := by
    intro r
    constructor
    · intro hev
      rw [Finset.mem_image]
      refine ⟨⟨r.val / 2, by have := r.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      change f ((2 * (r.val / 2) : ℕ) : ZMod (2 * s + 2)) = f (r.val : ZMod (2 * s + 2))
      congr 2; omega
    · intro hodd
      rw [Finset.mem_image]
      refine ⟨⟨r.val / 2, by have := r.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      change f ((2 * (r.val / 2) + 1 : ℕ) : ZMod (2 * s + 2)) = f (r.val : ZMod (2 * s + 2))
      congr 2; omega
  let S : Finset W := O.filter (fun y ↦ ∃ B : AntipathSeq H (2 * s + 1),
    Set.range B = (Cset : Set W) ∧
    (∀ r : Fin (2 * s + 2), ∃ q : Fin (2 * s + 2), q.val % 2 = r.val % 2 ∧ B r = A q) ∧
    B ⟨1, by omega⟩ = y ∧ B ⟨2 * s + 1, by omega⟩ = A ⟨2 * s + 1, by omega⟩)
  let P : Finset W := E.filter (fun x ↦ ∃ C : AntipathSeq H (2 * s + 1),
    Set.range C = (Cset : Set W) ∧
    (∀ r : Fin (2 * s + 2), ∃ q : Fin (2 * s + 2), q.val % 2 = r.val % 2 ∧ C r = A q) ∧
    C 0 = A 0 ∧ C ⟨2 * s, by omega⟩ = x)
  have hno_A0_P : ∀ p ∈ P, ¬ H.Adj (A 0) p := by
    intro p hp hadj
    rw [Finset.mem_filter] at hp
    obtain ⟨hpE, C, hCrange, hCpar, hC0, hCpen⟩ := hp
    obtain ⟨w₁, hw₁, w₂, hw₂, hw₁p, hw₁₂, hne⟩ := exists_two_ext_in p hpE
    have hw₁C : w₁ ∉ Set.range C := hCrange ▸ hw₁
    have hw₂C : w₂ ∉ Set.range C := hCrange ▸ hw₂
    rw [← hCpen] at hw₁p
    rw [← hC0, ← hCpen] at hadj
    exact hno (containsSome_anticycle_ext_penultimate hs C hw₁C hw₂C hadj hw₁p hw₁₂ hne)
  have hno_S_Alast : ∀ y ∈ S, ¬ H.Adj y (A ⟨2 * s + 1, by omega⟩) := by
    intro y hy hadj
    rw [Finset.mem_filter] at hy
    obtain ⟨hyO, B, hBrange, hBpar, hB1, hBlast⟩ := hy
    obtain ⟨u₁, hu₁, u₂, hu₂, hyu₁, hu₂₁, hne⟩ := exists_two_ext_out y hyO
    have hu₁B : u₁ ∉ Set.range B := hBrange ▸ hu₁
    have hu₂B : u₂ ∉ Set.range B := hBrange ▸ hu₂
    rw [← hB1] at hyu₁
    rw [← hB1, ← hBlast] at hadj
    exact hno (containsSome_anticycle_ext_second hs B hu₁B hu₂B hadj hyu₁ hu₂₁ hne)
  have hA0_notP : A 0 ∉ P := by
    rw [Finset.mem_filter]
    rintro ⟨_, C, _, _, hC0, hCpen⟩
    have h0 : (0 : Fin (2 * s + 2)) = ⟨2 * s, by omega⟩ := C.inj (hC0.trans hCpen.symm)
    have hv : (0 : ℕ) = 2 * s := congrArg Fin.val h0
    omega
  have hAlast_notS : A ⟨2 * s + 1, by omega⟩ ∉ S := by
    rw [Finset.mem_filter]
    rintro ⟨_, B, _, _, hB1, hBlast⟩
    have h0 : (⟨1, by omega⟩ : Fin (2 * s + 2)) = ⟨2 * s + 1, by omega⟩ :=
      B.inj (hB1.trans hBlast.symm)
    have hv : (1 : ℕ) = 2 * s + 1 := congrArg Fin.val h0
    omega
  have hA0_inE : A 0 ∈ E := (hA_par 0).1 rfl
  have hAlast_inO : A ⟨2 * s + 1, by omega⟩ ∈ O :=
    (hA_par ⟨2 * s + 1, by omega⟩).2 (by dsimp; omega)
  have hPS : P.card + 1 ≤ S.card := by
    let out0 : Finset W := (H.outNeighborSet (A 0)).toFinset
    have hout0_sub : out0 ⊆ E ∪ O := by
      intro w hw
      rw [hEO_eq]
      by_contra hnot
      exact no_ext_out_E (A 0) hA0_inE w hnot (by simpa [out0] using hw)
    have hforb_sub : insert (A 0) P ⊆ E :=
      Finset.insert_subset_iff.mpr ⟨hA0_inE, Finset.filter_subset _ E⟩
    have hforb_card : (insert (A 0) P).card = P.card + 1 :=
      Finset.card_insert_of_notMem hA0_notP
    have hout0_E_sub : out0 ∩ E ⊆ E \ insert (A 0) P := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hw.2, ?_⟩
      rintro (rfl | hwP)
      · exact hH_or.isLoopless (A 0) (by simpa [out0] using hw.1)
      · exact hno_A0_P w hwP (by simpa [out0] using hw.1)
    have hout0_E_card : (out0 ∩ E).card ≤ s - P.card := by
      have hle := Finset.card_le_card hout0_E_sub
      rw [Finset.card_sdiff_of_subset hforb_sub, hE_card, hforb_card] at hle
      omega
    have hout0_split : out0.card = (out0 ∩ E).card + (out0 ∩ O).card := by
      rw [← Finset.card_union_of_disjoint (hEO_disj.mono inf_le_right inf_le_right)]
      congr 1; ext w
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hw ↦ (Finset.mem_union.mp (hout0_sub hw)).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hout0_ge : s + 2 ≤ out0.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_outDegree (A 0))
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hP_le : P.card ≤ s := by
      have hle := Finset.card_le_card hforb_sub
      rw [hforb_card, hE_card] at hle
      omega
    have hout0_O_ge : P.card + 2 ≤ (out0 ∩ O).card := by omega
    let outO_rest : Finset W := (out0 ∩ O) \ {A ⟨1, by omega⟩}
    have houtO_rest_ge : P.card + 1 ≤ outO_rest.card := by
      have hle := Finset.card_le_card_sdiff_add_card (s := out0 ∩ O) (t := {A ⟨1, by omega⟩})
      have h1 : ({A ⟨1, by omega⟩} : Finset W).card = 1 := Finset.card_singleton _
      change (out0 ∩ O).card ≤ outO_rest.card + ({A ⟨1, by omega⟩} : Finset W).card at hle
      omega
    let oddFilt : Finset (Fin (s + 1)) := Finset.univ.filter (fun j : Fin (s + 1) ↦
      1 ≤ j.val ∧ A ⟨2 * j.val + 1, by omega⟩ ∈ outO_rest)
    have hsub_rest : outO_rest ⊆
        oddFilt.image (fun j : Fin (s + 1) ↦ A ⟨2 * j.val + 1, by omega⟩) := by
      intro w hw
      have hwO : w ∈ O := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
      rw [Finset.mem_image] at hwO ⊢
      obtain ⟨i, _, rfl⟩ := hwO
      have hi_eq : f ((2 * i.val + 1 : ℕ) : ZMod (2 * s + 2)) =
          A ⟨2 * i.val + 1, by have := i.isLt; omega⟩ := rfl
      rw [hi_eq] at hw ⊢
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hw⟩, rfl⟩
      by_contra hi0
      have hiz : i.val = 0 := by omega
      apply (Finset.mem_sdiff.mp hw).2
      rw [Finset.mem_singleton]
      exact congrArg A (Fin.ext (by change 2 * i.val + 1 = 1; omega))
    have hmap_S : oddFilt.image (fun j : Fin (s + 1) ↦ A ⟨2 * j.val - 1, by omega⟩) ⊆ S := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [Finset.mem_filter] at hj
      have hj1 := hj.2.1
      have hj_out : A ⟨2 * j.val + 1, by omega⟩ ∈ out0 :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj.2.2).1).1
      have hadj : H.Adj (A 0) (A ⟨2 * j.val + 1, by omega⟩) := by simpa [out0] using hj_out
      obtain ⟨B, hBrange, hBpar, _, hB1, hBlast⟩ := A.prefixFlipOdd j hj1 hadj
      rw [Finset.mem_filter]
      refine ⟨(hA_par ⟨2 * j.val - 1, by omega⟩).2 (by dsimp; omega),
        B, hBrange.trans hA_range, hBpar, hB1, hBlast⟩
    have hinj_map : Set.InjOn (fun j : Fin (s + 1) ↦ A ⟨2 * j.val - 1, by omega⟩)
        (oddFilt : Set (Fin (s + 1))) := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      have hv : 2 * j₁.val - 1 = 2 * j₂.val - 1 := congrArg Fin.val (A.inj heq)
      ext; omega
    have hcard1 : outO_rest.card ≤ oddFilt.card :=
      (Finset.card_le_card hsub_rest).trans Finset.card_image_le
    have hcard2 : oddFilt.card ≤ S.card := by
      rw [← Finset.card_image_of_injOn hinj_map]
      exact Finset.card_le_card hmap_S
    omega
  have hSP : S.card + 1 ≤ P.card := by
    let inLast : Finset W := (H.inNeighborSet (A ⟨2 * s + 1, by omega⟩)).toFinset
    have hinLast_sub : inLast ⊆ E ∪ O := by
      intro w hw
      rw [hEO_eq]
      by_contra hnot
      exact no_ext_in_O (A ⟨2 * s + 1, by omega⟩) hAlast_inO w hnot (by simpa [inLast] using hw)
    have hforb_sub : insert (A ⟨2 * s + 1, by omega⟩) S ⊆ O :=
      Finset.insert_subset_iff.mpr ⟨hAlast_inO, Finset.filter_subset _ O⟩
    have hforb_card : (insert (A ⟨2 * s + 1, by omega⟩) S).card = S.card + 1 :=
      Finset.card_insert_of_notMem hAlast_notS
    have hinLast_O_sub : inLast ∩ O ⊆ O \ insert (A ⟨2 * s + 1, by omega⟩) S := by
      intro w hw
      rw [Finset.mem_inter] at hw
      rw [Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hw.2, ?_⟩
      rintro (heq | hwS)
      · rw [heq] at hw
        exact hH_or.isLoopless (A ⟨2 * s + 1, by omega⟩) (by simpa [inLast] using hw.1)
      · exact hno_S_Alast w hwS (by simpa [inLast] using hw.1)
    have hinLast_O_card : (inLast ∩ O).card ≤ s - S.card := by
      have hle := Finset.card_le_card hinLast_O_sub
      rw [Finset.card_sdiff_of_subset hforb_sub, hO_card, hforb_card] at hle
      omega
    have hinLast_split : inLast.card = (inLast ∩ E).card + (inLast ∩ O).card := by
      rw [← Finset.card_union_of_disjoint (hEO_disj.mono inf_le_right inf_le_right)]
      congr 1; ext w
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun hw ↦
          (Finset.mem_union.mp (hinLast_sub hw)).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hinLast_ge : s + 2 ≤ inLast.card := by
      have h := le_trans hH_deg (H.minSemidegree_le_inDegree (A ⟨2 * s + 1, by omega⟩))
      rw [Digraph.inDegree_def, Set.ncard_eq_toFinset_card'] at h
      exact h
    have hS_le : S.card ≤ s := by
      have hle := Finset.card_le_card hforb_sub
      rw [hforb_card, hO_card] at hle
      omega
    have hinLast_E_ge : S.card + 2 ≤ (inLast ∩ E).card := by omega
    let inE_rest : Finset W := (inLast ∩ E) \ {A ⟨2 * s, by omega⟩}
    have hinE_rest_ge : S.card + 1 ≤ inE_rest.card := by
      have hle := Finset.card_le_card_sdiff_add_card (s := inLast ∩ E) (t := {A ⟨2 * s, by omega⟩})
      have h1 : ({A ⟨2 * s, by omega⟩} : Finset W).card = 1 := Finset.card_singleton _
      change (inLast ∩ E).card ≤ inE_rest.card + ({A ⟨2 * s, by omega⟩} : Finset W).card at hle
      omega
    let evenFilt : Finset (Fin s) := Finset.univ.filter (fun j : Fin s ↦
      A ⟨2 * j.val, by have := j.isLt; omega⟩ ∈ inE_rest)
    have hsub_rest : inE_rest ⊆
        evenFilt.image (fun j : Fin s ↦ A ⟨2 * j.val, by have := j.isLt; omega⟩) := by
      intro w hw
      have hwE : w ∈ E := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).2
      rw [Finset.mem_image] at hwE ⊢
      obtain ⟨i, _, rfl⟩ := hwE
      have hi_eq : f ((2 * i.val : ℕ) : ZMod (2 * s + 2)) =
          A ⟨2 * i.val, by have := i.isLt; omega⟩ := rfl
      rw [hi_eq] at hw ⊢
      have hilt : i.val < s := by
        by_contra hge
        have his : i.val = s := by have := i.isLt; omega
        apply (Finset.mem_sdiff.mp hw).2
        rw [Finset.mem_singleton]
        exact congrArg A (Fin.ext (by change 2 * i.val = 2 * s; omega))
      exact ⟨⟨i.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    have hmap_P : evenFilt.image (fun j : Fin s ↦
        A ⟨2 * j.val + 2, by have := j.isLt; omega⟩) ⊆ P := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_filter] at hj
      have hj_in : A ⟨2 * j.val, by have := j.isLt; omega⟩ ∈ inLast :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj.2).1).1
      have hadj : H.Adj (A ⟨2 * j.val, by have := j.isLt; omega⟩)
          (A ⟨2 * s + 1, by omega⟩) := by
        simpa [inLast] using hj_in
      obtain ⟨C, hCrange, hCpar, hC0, hCpen, _⟩ :=
        A.suffixFlipOdd j.castSucc j.isLt hadj
      rw [Finset.mem_filter]
      refine ⟨(hA_par ⟨2 * j.val + 2, by have := j.isLt; omega⟩).1 (by dsimp; omega),
        C, hCrange.trans hA_range, hCpar, hC0, ?_⟩
      simpa using hCpen
    have hinj_map : Set.InjOn
        (fun j : Fin s ↦ A ⟨2 * j.val + 2, by have := j.isLt; omega⟩)
        (evenFilt : Set (Fin s)) := by
      intro j₁ _ j₂ _ heq
      have hv : 2 * j₁.val + 2 = 2 * j₂.val + 2 := congrArg Fin.val (A.inj heq)
      ext; omega
    have hcard1 : inE_rest.card ≤ evenFilt.card :=
      (Finset.card_le_card hsub_rest).trans Finset.card_image_le
    have hcard2 : evenFilt.card ≤ P.card := by
      rw [← Finset.card_image_of_injOn hinj_map]
      exact Finset.card_le_card hmap_P
    omega
  omega

/-- **Klimošová–Stein anticycle-to-antipath lemma** (Lemma 9): for any finite oriented graph `G`
and integers `m < k` (in particular `k ≥ 1`) with `(k : ℝ) / 2 < minPseudoSemidegree G`, if `G`
contains an anticycle of length `m + 1`, then `G` contains an antipath of length `m + 1`. -/
theorem containsSomeAntipathOfLength_succ_of_containsAnticycleOfLength {V : Type*} [Fintype V]
    {G : Digraph V} {k m : ℕ} (hG : G.IsOriented)
    (hpd : (k : ℝ) / 2 < (minPseudoSemidegree G : ℝ))
    (hcyc : ContainsAnticycleOfLength G (m + 1)) (hmk : m < k) :
    ContainsSomeAntipathOfLength G (m + 1) := by
  classical
  have ⟨hm4, hm_even, hcopyG⟩ := containsAnticycleOfLength_iff.mp hcyc
  obtain ⟨t, ht⟩ := hm_even
  have hm_eq_t : m + 1 = 2 * t := by omega
  have ht2 : 2 ≤ t := by omega
  let s := t - 1
  have hs : 1 ≤ s := by omega
  have hm_eq : m = 2 * s + 1 := by omega
  subst hm_eq
  have hsub1 : (2 * s + 1) + 1 - 1 = 2 * s + 1 := by omega
  rw [hsub1] at hcopyG
  obtain ⟨fG⟩ := hcopyG
  have hpd_ge : s + 2 ≤ minPseudoSemidegree G := by
    have hle_k : (2 * s + 2 : ℕ) ≤ k := by omega
    have hreal : (s + 1 : ℝ) < (minPseudoSemidegree G : ℝ) := by
      have hcast : ((2 * s + 2 : ℕ) : ℝ) / 2 ≤ (k : ℝ) / 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle_k) (by norm_num)
      have hval : ((2 * s + 2 : ℕ) : ℝ) / 2 = (s + 1 : ℝ) := by push_cast; ring
      linarith
    have hnat : s + 1 < minPseudoSemidegree G := by exact_mod_cast hreal
    omega
  let H := doubleCover G
  have hH_or : H.IsOriented := isOriented_doubleCover hG
  have hH_deg : s + 2 ≤ H.minSemidegree := by
    simpa [H, minSemidegree_doubleCover] using hpd_ge
  let f0 : (anticycle (2 * s + 1)).Copy H := doubleCover_copy_anticycle fG
  have hH := exists_antipath_succ_of_anticycle_in_doubleCover H hH_or hs hH_deg f0
  exact (containsSomeAntipathOfLength_doubleCover_iff (by omega)).mp
    (by simpa [Nat.add_assoc] using hH)

end AnticycleExtension

end Papers.arxiv_2506_11866
