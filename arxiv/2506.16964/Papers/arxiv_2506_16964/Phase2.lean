module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.GeneralQSP
public import Papers.arxiv_2506_16964.Phase1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 & Full Parametric Sparse State Preparation Pipeline

This module formalizes **Phase 2** (`phase2BlocksOn`, parallel unary-to-binary conversion across all
`B` blocks of the `(n, r)`-unary encoding via **Lemma 4**, supporting both `r ∣ n` and `r ∤ n`) and
composes Step 1 (`generalQSP_exists`), Phase 1 (`phase1BlocksOn`), and Phase 2 (`phase2BlocksOn`)
into the full parametric sparse state preparation theorem `sparsePrepParam_exists` used to prove
**Theorem 1** (`thm:tradeoff`, `main.tex:159-161, 536-558`).

## Main definitions

* `Papers.arxiv_2506_16964.phase2BlocksOn`: parallel `unaryToBinaryOn` across `B` disjoint unary
  blocks of arbitrary widths `w : Fin B → ℕ`.

## Main results

* `Papers.arxiv_2506_16964.phase2BlocksOn_props`: elementarity, size `≤ 100 * ∑ 2^{w j}`, and
  depth `≤ 100 * r + 4`.
* `Papers.arxiv_2506_16964.eval_phase2BlocksOn`: exact basis-state decoding from block-wise unary
  to binary strings.
* `Papers.arxiv_2506_16964.sparsePrepParam_exists`: end-to-end exact sparse state preparation for
  any valid parameters `(r, ℓ_k)` with `1 ≤ r ≤ n` and `2 ^ ℓ_k ≤ d`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem blockEmb_val_p2 {k N : ℕ} (offset : ℕ) (h : offset + k ≤ N) (i : Fin k) :
    (blockEmb offset h i).val = i.val + offset :=
  rfl

private theorem fin_mul_add_lt_p2 {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val * b + j.val < a * b := by
  have hi : i.val + 1 ≤ a := i.isLt
  have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul, one_mul] at h1
  omega

private theorem circuitSize_flatten_le_sum_p2 {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (g : α → ℕ) (hg : ∀ a ∈ L, circuitSize (f a) ≤ g a) :
    circuitSize (L.map f).flatten ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.sum_cons]
    have h1 := hg a (by simp)
    have h2 := ih fun x hx => hg x (by simp [hx])
    omega

private theorem circuitDepth_flatten_le_of_pairwise_p2 {N : ℕ} (L : List (Circuit N)) (d : ℕ)
    (hdisj : L.Pairwise DisjointWires) (hd : ∀ C ∈ L, circuitDepth C ≤ d) :
    circuitDepth L.flatten ≤ d := by
  induction L with
  | nil => simp
  | cons C Cs ih =>
    simp only [List.flatten_cons]
    have hpair := List.pairwise_cons.mp hdisj
    have hC_disj : DisjointWires C Cs.flatten := by
      rw [disjointWires_iff]
      rintro w ⟨hC, hCs⟩
      obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten Cs w).mp hCs
      exact (disjointWires_iff.mp (hpair.1 D hD)) w ⟨hC, hwD⟩
    exact le_trans (circuitDepth_append_of_disjointWires hC_disj)
      (max_le (hd C (by simp)) (ih hpair.2 fun D hD => hd D (by simp [hD])))

/-! ### Phase 2: Parallel unary-to-binary across `B` blocks (`phase2BlocksOn`) -/

/-- Wire-parametric **Phase 2** circuit (`main.tex:545-547`): applies `unaryToBinaryOn`
(**Lemma 4**) in parallel across `B` disjoint blocks of widths `w : Fin B → ℕ`, converting
block-wise unary encodings in `regU` into binary strings in `regOut` using clean ancillas
`regAnc`. -/
noncomputable def phase2BlocksOn {N B : ℕ} (w : Fin B → ℕ)
    (regU : (j : Fin B) → Fin (2 ^ w j) ↪ Fin N)
    (regOut : (j : Fin B) → Fin (w j) ↪ Fin N)
    (regAnc : (j : Fin B) → Fin (2 ^ w j) ↪ Fin N)
    (hua : ∀ j l1 l2, regU j l1 ≠ regAnc j l2)
    (hoa : ∀ j i l, regOut j i ≠ regAnc j l) : Circuit N :=
  ((List.finRange B).map fun j =>
    unaryToBinaryOn (regU j) (regOut j) (regAnc j) (hua j) (hoa j)).flatten

theorem phase2BlocksOn_props {N B r : ℕ} (w : Fin B → ℕ) (hw : ∀ j, w j ≤ r)
    (regU : (j : Fin B) → Fin (2 ^ w j) ↪ Fin N)
    (regOut : (j : Fin B) → Fin (w j) ↪ Fin N)
    (regAnc : (j : Fin B) → Fin (2 ^ w j) ↪ Fin N)
    (hU_disj : ∀ j1 j2 l1 l2, regU j1 l1 = regU j2 l2 → j1 = j2)
    (hO_disj : ∀ j1 j2 i1 i2, regOut j1 i1 = regOut j2 i2 → j1 = j2)
    (hA_disj : ∀ j1 j2 l1 l2, regAnc j1 l1 = regAnc j2 l2 → j1 = j2)
    (hUO : ∀ j1 l j2 i, regU j1 l ≠ regOut j2 i)
    (hUA : ∀ j1 l1 j2 l2, regU j1 l1 ≠ regAnc j2 l2)
    (hOA : ∀ j1 i j2 l, regOut j1 i ≠ regAnc j2 l) :
    let C := phase2BlocksOn w regU regOut regAnc
      (fun j l1 l2 => hUA j l1 j l2) (fun j i l => hOA j i j l)
    IsElementary C ∧
    circuitSize C ≤ 100 * ((List.finRange B).map fun j => 2 ^ w j).sum ∧
    circuitDepth C ≤ 100 * r + 4 := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · refine isElementary_flatten.mpr fun D hD => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hD
    exact (unaryToBinaryOn_props _ _ _ _ _).1
  · have h1 := circuitSize_flatten_le_sum_p2 (List.finRange B)
      (fun j => unaryToBinaryOn (regU j) (regOut j) (regAnc j)
        (fun l1 l2 => hUA j l1 j l2) (fun i l => hOA j i j l))
      (fun j => 100 * 2 ^ w j)
      (fun j _ => (unaryToBinaryOn_props _ _ _ _ _).2.2.1)
    have hmul : ∀ (L : List ℕ), (L.map (100 * ·)).sum = 100 * L.sum := fun L => by
      induction L with
      | nil => simp
      | cons a l ih => simp [ih]; omega
    have hcomp : ((List.finRange B).map fun j => 100 * 2 ^ w j) =
        ((List.finRange B).map fun j => 2 ^ w j).map (100 * ·) := by
      rw [List.map_map]; rfl
    rw [hcomp, hmul] at h1
    exact h1
  · refine circuitDepth_flatten_le_of_pairwise_p2 _ _ ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {j1 j2} hne => ?_) (List.nodup_finRange B)
      rw [disjointWires_iff]; rintro q ⟨h1, h2⟩
      rcases (unaryToBinaryOn_props _ _ _ _ _).2.1 q h1 with ⟨l1, hq1⟩ | ⟨i1, hq1⟩ | ⟨l1, hq1⟩ <;>
        rcases (unaryToBinaryOn_props _ _ _ _ _).2.1 q h2 with ⟨l2, hq2⟩ | ⟨i2, hq2⟩ | ⟨l2, hq2⟩
      · exact hne (hU_disj j1 j2 l1 l2 (hq1.trans hq2.symm))
      · exact hUO j1 l1 j2 i2 (hq1.trans hq2.symm)
      · exact hUA j1 l1 j2 l2 (hq1.trans hq2.symm)
      · exact hUO j2 l2 j1 i1 (hq2.trans hq1.symm)
      · exact hne (hO_disj j1 j2 i1 i2 (hq1.trans hq2.symm))
      · exact hOA j1 i1 j2 l2 (hq1.trans hq2.symm)
      · exact hUA j2 l2 j1 l1 (hq2.trans hq1.symm)
      · exact hOA j2 i2 j1 l1 (hq2.trans hq1.symm)
      · exact hne (hA_disj j1 j2 l1 l2 (hq1.trans hq2.symm))
    · intro D hD
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hD
      have hd := (unaryToBinaryOn_props (regU j) (regOut j) (regAnc j)
        (fun l1 l2 => hUA j l1 j l2) (fun i l => hOA j i j l)).2.2.2
      have hwr := hw j
      omega

theorem eval_phase2BlocksOn {N B : ℕ} (w : Fin B → ℕ)
    (regU : (j : Fin B) → Fin (2 ^ w j) ↪ Fin N)
    (regOut : (j : Fin B) → Fin (w j) ↪ Fin N)
    (regAnc : (j : Fin B) → Fin (2 ^ w j) ↪ Fin N)
    (hU_disj : ∀ j1 j2 l1 l2, regU j1 l1 = regU j2 l2 → j1 = j2)
    (hO_disj : ∀ j1 j2 i1 i2, regOut j1 i1 = regOut j2 i2 → j1 = j2)
    (hUO : ∀ j1 l j2 i, regU j1 l ≠ regOut j2 i)
    (hUA : ∀ j1 l1 j2 l2, regU j1 l1 ≠ regAnc j2 l2)
    (hOA : ∀ j1 i j2 l, regOut j1 i ≠ regAnc j2 l)
    (code : (j : Fin B) → Fin (2 ^ w j))
    (x : Fin N → Bool)
    (hU : ∀ j l, x (regU j l) = decide (l = code j))
    (hO : ∀ j i, x (regOut j i) = false)
    (hA : ∀ j l, x (regAnc j l) = false) :
    Circuit.eval (phase2BlocksOn w regU regOut regAnc
        (fun j l1 l2 => hUA j l1 j l2) (fun j i l => hOA j i j l))
      (ket x) =
      ket (fun q =>
        if h : ∃ j : Fin B, ∃ i : Fin (w j), regOut j i = q then
          natToBitString (w (Classical.choose h)) (code (Classical.choose h)).val
            (Classical.choose (Classical.choose_spec h))
        else if ∃ j : Fin B, ∃ l : Fin (2 ^ w j), regU j l = q then false
        else x q) := by
  have hgen : ∀ (js : List (Fin B)), js.Nodup →
      Circuit.eval (js.map fun j =>
          unaryToBinaryOn (regU j) (regOut j) (regAnc j)
            (fun l1 l2 => hUA j l1 j l2) (fun i l => hOA j i j l)).flatten
        (ket x) =
        ket (fun q =>
          if h : ∃ j ∈ js, ∃ i : Fin (w j), regOut j i = q then
            natToBitString (w (Classical.choose h)) (code (Classical.choose h)).val
              (Classical.choose (Classical.choose_spec h).2)
          else if ∃ j ∈ js, ∃ l : Fin (2 ^ w j), regU j l = q then false
          else x q) := by
    intro js hnd
    induction js using List.reverseRecOn with
    | nil => simp
    | append_singleton js j ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hj_not : j ∉ js := fun hm => (List.nodup_append.mp hnd).2.2 j hm j (by simp) rfl
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        Circuit.eval_append, ih hnd']
      let y : Fin N → Bool := fun q =>
        if h : ∃ j' ∈ js, ∃ i : Fin (w j'), regOut j' i = q then
          natToBitString (w (Classical.choose h)) (code (Classical.choose h)).val
            (Classical.choose (Classical.choose_spec h).2)
        else if ∃ j' ∈ js, ∃ l : Fin (2 ^ w j'), regU j' l = q then false
        else x q
      change Circuit.eval _ (ket y) = _
      have hy_U : ∀ l : Fin (2 ^ w j), y (regU j l) = decide (l.val = (code j).val) := fun l => by
        have hnoO : ¬∃ j' ∈ js, ∃ i : Fin (w j'), regOut j' i = regU j l :=
          fun ⟨j', _, i, h⟩ => hUO j l j' i h.symm
        have hnoU : ¬∃ j' ∈ js, ∃ l' : Fin (2 ^ w j'), regU j' l' = regU j l :=
          fun ⟨j', hj', l', h⟩ => hj_not (hU_disj j' j l' l h ▸ hj')
        dsimp only [y]; simp only [hnoO, ↓reduceDIte, hnoU, ↓reduceIte, hU j l]; simp [Fin.ext_iff]
      have hy_O : ∀ i : Fin (w j), y (regOut j i) = false := fun i => by
        have hnoO : ¬∃ j' ∈ js, ∃ i' : Fin (w j'), regOut j' i' = regOut j i :=
          fun ⟨j', hj', i', h⟩ => hj_not (hO_disj j' j i' i h ▸ hj')
        have hnoU : ¬∃ j' ∈ js, ∃ l' : Fin (2 ^ w j'), regU j' l' = regOut j i :=
          fun ⟨j', _, l', h⟩ => hUO j' l' j i h
        dsimp only [y]; simp only [hnoO, ↓reduceDIte, hnoU, ↓reduceIte, hO j i]
      have hy_A : ∀ l : Fin (2 ^ w j), y (regAnc j l) = false := fun l => by
        have hnoO : ¬∃ j' ∈ js, ∃ i : Fin (w j'), regOut j' i = regAnc j l :=
          fun ⟨j', _, i, h⟩ => hOA j' i j l h
        have hnoU : ¬∃ j' ∈ js, ∃ l' : Fin (2 ^ w j'), regU j' l' = regAnc j l :=
          fun ⟨j', _, l', h⟩ => hUA j' l' j l h
        dsimp only [y]; simp only [hnoO, ↓reduceDIte, hnoU, ↓reduceIte, hA j l]
      rw [eval_unaryToBinaryOn (regU j) (regOut j) (regAnc j)
        (fun l i => hUO j l j i) (fun l1 l2 => hUA j l1 j l2)
        (fun i l => hOA j i j l) y (code j).val (code j).isLt hy_U hy_O hy_A]
      congr 1; funext q
      by_cases hqO : ∃ i : Fin (w j), regOut j i = q
      · obtain ⟨i, rfl⟩ := hqO
        have hex1 : ∃ i' : Fin (w j), regOut j i' = regOut j i := ⟨i, rfl⟩
        have hch1 : Classical.choose hex1 = i := (regOut j).injective (Classical.choose_spec hex1)
        have hex2 : ∃ j' ∈ js ++ [j], ∃ i' : Fin (w j'), regOut j' i' = regOut j i :=
          ⟨j, by simp, i, rfl⟩
        have hsig : (⟨Classical.choose hex2, Classical.choose (Classical.choose_spec hex2).2⟩ :
            Σ j' : Fin B, Fin (w j')) = ⟨j, i⟩ :=
          regB_eq_sigma regOut hO_disj (Classical.choose_spec (Classical.choose_spec hex2).2)
        simp only [hex1, ↓reduceDIte, hch1, hex2]
        exact (congrArg (fun p : Σ j' : Fin B, Fin (w j') =>
          natToBitString (w p.1) (code p.1).val p.2) hsig).symm
      · simp only [hqO, ↓reduceDIte]
        have hiffO : (∃ j' ∈ js, ∃ i : Fin (w j'), regOut j' i = q) ↔
            (∃ j' ∈ js ++ [j], ∃ i : Fin (w j'), regOut j' i = q) := by
          constructor
          · rintro ⟨j', hj', i, h⟩; exact ⟨j', List.mem_append_left _ hj', i, h⟩
          · rintro ⟨j', hj', i, h⟩
            rcases List.mem_append.mp hj' with h1 | h2
            · exact ⟨j', h1, i, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd ⟨i, h⟩ hqO
        by_cases hqU : ∃ l : Fin (2 ^ w j), regU j l = q
        · obtain ⟨l, rfl⟩ := hqU
          have hexU1 : ∃ l' : Fin (2 ^ w j), regU j l' = regU j l := ⟨l, rfl⟩
          have hexU2 : ∃ j' ∈ js ++ [j], ∃ l' : Fin (2 ^ w j'), regU j' l' = regU j l :=
            ⟨j, by simp, l, rfl⟩
          have hnoO2 : ¬∃ j' ∈ js ++ [j], ∃ i : Fin (w j'), regOut j' i = regU j l :=
            fun ⟨j', _, i, h⟩ => hUO j l j' i h.symm
          simp only [hexU1, ↓reduceIte, hnoO2, ↓reduceDIte, hexU2]
        · simp only [hqU, ↓reduceIte]
          have hiffU : (∃ j' ∈ js, ∃ l : Fin (2 ^ w j'), regU j' l = q) ↔
              (∃ j' ∈ js ++ [j], ∃ l : Fin (2 ^ w j'), regU j' l = q) := by
            constructor
            · rintro ⟨j', hj', l, h⟩; exact ⟨j', List.mem_append_left _ hj', l, h⟩
            · rintro ⟨j', hj', l, h⟩
              rcases List.mem_append.mp hj' with h1 | h2
              · exact ⟨j', h1, l, h⟩
              · rw [List.mem_singleton] at h2; subst h2; exact absurd ⟨l, h⟩ hqU
          dsimp only [y]
          by_cases hO1 : ∃ j' ∈ js, ∃ i : Fin (w j'), regOut j' i = q
          · have hO2 := hiffO.mp hO1
            simp only [hO1, hO2, ↓reduceDIte]
            have hsig : (⟨Classical.choose hO1, Classical.choose (Classical.choose_spec hO1).2⟩ :
                Σ j' : Fin B, Fin (w j')) =
                ⟨Classical.choose hO2, Classical.choose (Classical.choose_spec hO2).2⟩ :=
              regB_eq_sigma regOut hO_disj
                ((Classical.choose_spec (Classical.choose_spec hO1).2).trans
                  (Classical.choose_spec (Classical.choose_spec hO2).2).symm)
            exact congrArg (fun p : Σ j' : Fin B, Fin (w j') =>
              natToBitString (w p.1) (code p.1).val p.2) hsig
          · have hO2 : ¬∃ j' ∈ js ++ [j], ∃ i : Fin (w j'), regOut j' i = q :=
              fun h => hO1 (hiffO.mpr h)
            simp only [hO1, hO2, ↓reduceDIte]
            by_cases hU1 : ∃ j' ∈ js, ∃ l : Fin (2 ^ w j'), regU j' l = q
            · have hU2 := hiffU.mp hU1
              simp only [hU1, hU2, ↓reduceIte]
            · have hU2 : ¬∃ j' ∈ js ++ [j], ∃ l : Fin (2 ^ w j'), regU j' l = q :=
                fun h => hU1 (hiffU.mpr h)
              simp only [hU1, hU2, ↓reduceIte]
  dsimp only [phase2BlocksOn]
  rw [hgen (List.finRange B) (List.nodup_finRange B)]
  congr 1; funext q
  by_cases hO : ∃ j : Fin B, ∃ i : Fin (w j), regOut j i = q
  · obtain ⟨j, i, rfl⟩ := hO
    have ha : ∃ j' ∈ List.finRange B, ∃ i' : Fin (w j'), regOut j' i' = regOut j i :=
      ⟨j, by simp, i, rfl⟩
    have hb : ∃ j' : Fin B, ∃ i' : Fin (w j'), regOut j' i' = regOut j i := ⟨j, i, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hsig : (⟨Classical.choose ha, Classical.choose (Classical.choose_spec ha).2⟩ :
        Σ j' : Fin B, Fin (w j')) =
        ⟨Classical.choose hb, Classical.choose (Classical.choose_spec hb)⟩ :=
      regB_eq_sigma regOut hO_disj
        ((Classical.choose_spec (Classical.choose_spec ha).2).trans
          (Classical.choose_spec (Classical.choose_spec hb)).symm)
    exact congrArg (fun p : Σ j' : Fin B, Fin (w j') =>
      natToBitString (w p.1) (code p.1).val p.2) hsig
  · have ha : ¬∃ j' ∈ List.finRange B, ∃ i' : Fin (w j'), regOut j' i' = q :=
      fun ⟨j', _, i', h⟩ => hO ⟨j', i', h⟩
    simp only [ha, hO, ↓reduceDIte]
    by_cases hU' : ∃ j : Fin B, ∃ l : Fin (2 ^ w j), regU j l = q
    · obtain ⟨j, l, rfl⟩ := hU'
      have h1 : ∃ j' ∈ List.finRange B, ∃ l' : Fin (2 ^ w j'), regU j' l' = regU j l :=
        ⟨j, by simp, l, rfl⟩
      have h2 : ∃ j' : Fin B, ∃ l' : Fin (2 ^ w j'), regU j' l' = regU j l := ⟨j, l, rfl⟩
      simp only [h1, h2, ↓reduceIte]
    · have h1 : ¬∃ j' ∈ List.finRange B, ∃ l' : Fin (2 ^ w j'), regU j' l' = q :=
        fun ⟨j', _, l', h⟩ => hU' ⟨j', l', h⟩
      simp only [h1, hU', ↓reduceIte]

/-! ### Full 3-stage parametric sparse state preparation (`sparsePrepParam_exists`) -/

private theorem sum_two_pow_blocks (n r : ℕ) :
    let B := if n % r = 0 then n / r else n / r + 1
    let w : Fin B → ℕ := fun j => if j.val < n / r then r else n % r
    ((List.finRange B).map fun j => 2 ^ w j).sum = nrUnaryLen n r := by
  intro B w
  have hsum_const : ∀ (m c : ℕ), ((List.finRange m).map fun _ => c).sum = m * c := fun m c => by
    have : ((List.finRange m).map fun _ => c) = List.replicate m c := by
      refine List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    rw [this, List.sum_replicate, smul_eq_mul]
  by_cases hmod : n % r = 0
  · have hB : B = n / r := by simp [B, hmod]
    have hlen : nrUnaryLen n r = (n / r) * 2 ^ r := nrUnaryLen_of_dvd (Nat.dvd_of_mod_eq_zero hmod)
    rw [hlen]
    have hmap : ((List.finRange B).map fun j => 2 ^ w j) =
        ((List.finRange B).map fun _ => 2 ^ r) := by
      refine List.map_congr_left fun j _ => ?_
      have hj : j.val < n / r := by omega
      simp [w, hj]
    rw [hmap, hsum_const, hB]
  · have hB : B = n / r + 1 := by simp [B, hmod]
    have hlen : nrUnaryLen n r = (n / r) * 2 ^ r + 2 ^ (n % r) := nrUnaryLen_of_not_dvd hmod
    rw [hlen]
    have hcast : ∀ (m : ℕ) (hm : m = B),
        ((List.finRange B).map fun j => 2 ^ w j).sum =
          ((List.finRange m).map fun j => 2 ^ w ⟨j.val, hm ▸ j.isLt⟩).sum := by
      rintro _ rfl; rfl
    rw [hcast (n / r + 1) hB.symm, List.finRange_succ_last, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    have hhead : (((List.finRange (n / r)).map Fin.castSucc).map fun j =>
        2 ^ w ⟨j.val, hB.symm ▸ j.isLt⟩) = ((List.finRange (n / r)).map fun _ => 2 ^ r) := by
      rw [List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp [w, j.isLt]
    rw [hhead, hsum_const]
    simp [w]

private theorem sum_bitString_filter_p2 {ℓ d : ℕ} (hd : d ≤ 2 ^ ℓ)
    {M : Type*} [AddCommMonoid M] (f : (Fin ℓ → Bool) → M)
    (hf0 : ∀ z, ¬bitStringToNat z < d → f z = 0) :
    ∑ z : Fin ℓ → Bool, f z = ∑ i : Fin d, f (natToBitString ℓ i.val) := by
  have h1 : ∑ z : Fin ℓ → Bool, f z =
      ∑ z ∈ Finset.univ.filter (fun z : Fin ℓ → Bool => bitStringToNat z < d), f z := by
    symm
    refine Finset.sum_filter_of_ne fun z _ hne => ?_
    by_contra hlt; exact hne (hf0 z hlt)
  rw [h1]
  symm
  refine Finset.sum_nbij (fun i : Fin d => natToBitString ℓ i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [bitStringToNat_natToBitString (lt_of_lt_of_le i.isLt hd)]
    exact i.isLt
  · intro i1 _ i2 _ heq
    dsimp only at heq
    have h1' := bitStringToNat_natToBitString (lt_of_lt_of_le i1.isLt hd)
    have h2' := bitStringToNat_natToBitString (lt_of_lt_of_le i2.isLt hd)
    exact Fin.ext (by rw [← h1', heq, h2'])
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨⟨bitStringToNat z, hz⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      natToBitString_bitStringToNat z⟩

/-- Full 3-stage parametric sparse state preparation composing Step 1 (`generalQSP_exists`),
Phase 1 (`phase1BlocksOn`), and Phase 2 (`phase2BlocksOn`) for arbitrary `1 ≤ r ≤ n` (no
divisibility `r ∣ n` required) and `k = 2^{ℓ_k} ≤ d`, whenever the ancillary budget `m` accommodates
Step 1, Phase 1 (`ℓ_n + 3 k + B k + L ≤ m`), and Phase 2 (`2 L ≤ m`). -/
theorem sparsePrepParam_exists {n d m r ℓ_k : ℕ}
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hk_le : 2 ^ ℓ_k ≤ d)
    (ψ : SparseState n d)
    (hm_step1 : 3 * Nat.clog 2 d + 2 ≤ m - Nat.clog 2 d)
    (hm_p1 : Nat.clog 2 d + 3 * 2 ^ ℓ_k +
      (if n % r = 0 then n / r else n / r + 1) * 2 ^ ℓ_k + nrUnaryLen n r ≤ m)
    (hm_p2 : 2 * nrUnaryLen n r ≤ m) :
    let ℓ_n := Nat.clog 2 d
    let k := 2 ^ ℓ_k
    let B := if n % r = 0 then n / r else n / r + 1
    let L := nrUnaryLen n r
    ∃ C : Circuit (n + m),
      IsElementary C ∧
      PreparesWithAncillas C ψ.toQubits ∧
      circuitSize C ≤ 220 * 2 ^ ℓ_n + (20034 * B * d + 10008 * d * ℓ_n / k) + 100 * L ∧
      (circuitDepth C : ℝ) ≤
        ((72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) + 120 * (ℓ_n : ℝ) + 130) +
        (33240 * (d * (Nat.clog 2 (n * k) + 1)) / k : ℕ) + (100 * r + 4 : ℕ) := by
  intro ℓ_n k B L
  have hd_pos : 1 ≤ d := by omega
  have hr_pos : 0 < r := by omega
  have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hℓn_pos : 1 ≤ ℓ_n := by
    have : 0 < Nat.clog 2 d := Nat.clog_pos (by omega) (by omega)
    omega
  have hℓn_le_n : ℓ_n ≤ n := Nat.clog_le_of_le_pow ψ.card_le_two_pow
  have hℓk_le : ℓ_k ≤ ℓ_n := by
    have h1 : 2 ^ ℓ_k ≤ 2 ^ ℓ_n := le_trans hk_le (Nat.le_pow_clog (by omega) d)
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  let p := ℓ_n - ℓ_k
  have hp_add : p + ℓ_k = ℓ_n := Nat.sub_add_cancel hℓk_le
  have hB_pos : 1 ≤ B := by
    have hdiv_pos : 1 ≤ n / r := Nat.div_pos hrn hr_pos
    dsimp only [B]; split_ifs <;> omega
  have hB_le_n : B ≤ n := by
    dsimp only [B]; split_ifs with hmod
    · exact Nat.div_le_self n r
    · have hr2 : 2 ≤ r := by
        by_contra h; have hr1' : r = 1 := by omega
        exact hmod (by rw [hr1']; exact Nat.mod_one n)
      have : n / r < n := Nat.div_lt_self (by omega) (by omega)
      omega
  -- Block widths, bit offsets, and unary offsets for general `(n, r)`
  let w : Fin B → ℕ := fun j => if j.val < n / r then r else n % r
  have hw_le_r : ∀ j : Fin B, w j ≤ r := fun j => by
    dsimp only [w]; split_ifs
    · exact le_rfl
    · exact le_of_lt (Nat.mod_lt n hr_pos)
  let sz : Fin B → ℕ := fun j => 2 ^ w j
  have hbit_end : ∀ j : Fin B, j.val * r + w j ≤ n := fun j => by
    dsimp only [w]; split_ifs with hj
    · have h1 : (j.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hj
      have h2 : (n / r) * r ≤ n := Nat.div_mul_le_self n r
      rw [Nat.add_mul, one_mul] at h1; omega
    · have hj_eq : j.val = n / r := by
        have hlt := j.isLt; dsimp only [B] at hlt; split_ifs at hlt <;> omega
      rw [hj_eq, mul_comm, Nat.div_add_mod]
  let codeAll : Fin d → (j : Fin B) → Fin (sz j) := fun i j =>
    ⟨bitStringToNat (bitSlice (ψ.basis i) (j.val * r) (j.val * r + w j) (hbit_end j)),
      by simpa [sz] using
        bitStringToNat_lt (bitSlice (ψ.basis i) (j.val * r) (j.val * r + w j) (hbit_end j))⟩
  have hcodeAll_inj : Function.Injective codeAll := by
    intro i1 i2 h
    apply ψ.basis.injective
    funext idx
    have hj_lt : idx.val / r < B := by
      dsimp only [B]; split_ifs with hmod
      · have h1 : idx.val < r * (n / r) := by
          rw [mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact idx.isLt
        exact Nat.div_lt_of_lt_mul h1
      · have h1 : idx.val / r ≤ n / r := Nat.div_le_div_right (le_of_lt idx.isLt)
        omega
    let j : Fin B := ⟨idx.val / r, hj_lt⟩
    have hval := congrArg Fin.val (congrFun h j)
    dsimp only [codeAll] at hval
    have hslice := bitStringToNat_injective hval
    have hrem_lt : idx.val % r < j.val * r + w j - j.val * r := by
      rw [Nat.add_sub_cancel_left]
      dsimp only [w, j]; split_ifs with hdiv
      · exact Nat.mod_lt idx.val hr_pos
      · have hdiv_eq : idx.val / r = n / r := by
          have : idx.val / r ≤ n / r := Nat.div_le_div_right (le_of_lt idx.isLt)
          omega
        have hdm1 := Nat.div_add_mod idx.val r
        have hdm2 := Nat.div_add_mod n r
        rw [hdiv_eq] at hdm1; omega
    have hbit := congrFun hslice ⟨idx.val % r, hrem_lt⟩
    rw [bitSlice_get, bitSlice_get] at hbit
    have hdm : j.val * r + idx.val % r = idx.val := by
      dsimp only [j]; rw [mul_comm]; exact Nat.div_add_mod idx.val r
    have hidx_eq : (⟨j.val * r + idx.val % r, by omega⟩ : Fin n) = idx := Fin.ext hdm
    simpa [hidx_eq] using hbit
  -- Step 1: General QSP on `ℓ_n` index qubits + `m - ℓ_n` ancillas, embedded at `[n, n + m)`
  have hd_le_pow : d ≤ 2 ^ ℓ_n := Nat.le_pow_clog (by omega) d
  let α : (Fin ℓ_n → Bool) → ℂ := fun z =>
    if h : bitStringToNat z < d then ψ.amp ⟨bitStringToNat z, h⟩ else 0
  have hα_norm : ∑ z : Fin ℓ_n → Bool, ‖α z‖ ^ 2 = 1 := by
    rw [sum_bitString_filter_p2 hd_le_pow (fun z => ‖α z‖ ^ 2) (fun z hz => by simp [α, hz])]
    have hcongr : ∑ i : Fin d, ‖α (natToBitString ℓ_n i.val)‖ ^ 2 = ∑ i : Fin d, ‖ψ.amp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbn := bitStringToNat_natToBitString (lt_of_lt_of_le i.isLt hd_le_pow)
      simp only [α, hbn, i.isLt, ↓reduceDIte]
    rw [hcongr, ψ.norm_sq_eq_one]
  obtain ⟨C1_raw, hC1_el, hC1_sz, hC1_dp, hC1_eval⟩ :=
    generalQSP_exists hℓn_pos hm_step1 α hα_norm
  have hℓn_le_m : ℓ_n ≤ m := by omega
  let e1 : Fin (ℓ_n + (m - ℓ_n)) ↪ Fin (n + m) := blockEmb n (by omega)
  let C1 : Circuit (n + m) := Circuit.mapWires e1 C1_raw
  -- Register embeddings for Phase 1 & Phase 2 inside `Fin (n + m)`
  have hregB_end : ∀ j : Fin B, j.val * 2 ^ r + sz j ≤ L := fun j => by
    dsimp only [sz, w]; split_ifs with hj
    · have h1 : (j.val + 1) * 2 ^ r ≤ (n / r) * 2 ^ r := Nat.mul_le_mul_right _ hj
      have h2 : (n / r) * 2 ^ r ≤ L := by
        by_cases hmod : n % r = 0
        · rw [show L = (n / r) * 2 ^ r from nrUnaryLen_of_dvd (Nat.dvd_of_mod_eq_zero hmod)]
        · rw [show L = (n / r) * 2 ^ r + 2 ^ (n % r) from nrUnaryLen_of_not_dvd hmod]
          exact Nat.le_add_right _ _
      rw [Nat.add_mul, one_mul] at h1; omega
    · have hmod : n % r ≠ 0 := by
        intro h0; have hlt :=
          j.isLt; dsimp only [B] at hlt; simp only [h0, ↓reduceIte] at hlt; omega
      have hj_eq : j.val = n / r := by
        have hlt := j.isLt; dsimp only [B] at hlt; simp only [hmod, ↓reduceIte] at hlt; omega
      have hlen : L = (n / r) * 2 ^ r + 2 ^ (n % r) := nrUnaryLen_of_not_dvd hmod
      rw [hj_eq, hlen]
  let outBlock : (j : Fin B) → Fin (w j) ↪ Fin (n + m) := fun j =>
    blockEmb (j.val * r) (by have := hbit_end j; omega)
  let idxTop : Fin p ↪ Fin (n + m) := blockEmb n (by omega)
  let idxLow : Fin ℓ_k ↪ Fin (n + m) := blockEmb (n + p) (by omega)
  let uSrc : Fin k ↪ Fin (n + m) := blockEmb (n + ℓ_n) (by omega)
  let uDst : Fin k ↪ Fin (n + m) := blockEmb (n + ℓ_n + k) (by omega)
  let workK : Fin k ↪ Fin (n + m) := blockEmb (n + ℓ_n + 2 * k) (by omega)
  let copyAnc : Fin B → Fin k ↪ Fin (n + m) := fun j =>
    blockEmb (n + ℓ_n + 3 * k + j.val * k) (by
      have h1 : (j.val + 1) * k ≤ B * k := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at h1
      have hp1 : ℓ_n + 3 * k + B * k + L ≤ m := hm_p1
      omega)
  let regB : (j : Fin B) → Fin (sz j) ↪ Fin (n + m) := fun j =>
    blockEmb (n + m - L + j.val * 2 ^ r) (by have := hregB_end j; omega)
  let ancB : (j : Fin B) → Fin (sz j) ↪ Fin (n + m) := fun j =>
    blockEmb (n + j.val * 2 ^ r) (by have := hregB_end j; omega)
  -- Block disjointness helpers
  have hblock_disj_aux : ∀ (off : ℕ) (h1 h2 : ∀ j : Fin B, off + j.val * 2 ^ r + sz j ≤ n + m),
      ∀ (j1 j2 : Fin B) (l1 : Fin (sz j1)) (l2 : Fin (sz j2)),
        (blockEmb (off + j1.val * 2 ^ r) (h1 j1) l1 : Fin (n + m)) =
          blockEmb (off + j2.val * 2 ^ r) (h2 j2) l2 → j1 = j2 := by
    intro off h1 h2 j1 j2 l1 l2 h
    have hv := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at hv
    have hpos : 0 < 2 ^ r := by positivity
    by_cases hj1 : j1.val < n / r <;> by_cases hj2 : j2.val < n / r
    · have hl1 : l1.val < 2 ^ r := by simpa [sz, w, hj1] using l1.isLt
      have hl2 : l2.val < 2 ^ r := by simpa [sz, w, hj2] using l2.isLt
      have hd1 : (l1.val + (off + j1.val * 2 ^ r) - off) / 2 ^ r = j1.val := by
        have : l1.val + (off + j1.val * 2 ^ r) - off = 2 ^ r * j1.val + l1.val := by ring_nf; omega
        rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt hl1, add_zero]
      have hd2 : (l2.val + (off + j2.val * 2 ^ r) - off) / 2 ^ r = j2.val := by
        have : l2.val + (off + j2.val * 2 ^ r) - off = 2 ^ r * j2.val + l2.val := by ring_nf; omega
        rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt hl2, add_zero]
      exact Fin.ext (by rw [← hd1, hv, hd2])
    · have hl1 : l1.val < 2 ^ r := by simpa [sz, w, hj1] using l1.isLt
      have hmul1 : (j1.val + 1) * 2 ^ r ≤ (n / r) * 2 ^ r := Nat.mul_le_mul_right _ hj1
      have hmul2 : (n / r) * 2 ^ r ≤ j2.val * 2 ^ r := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul1; omega
    · have hl2 : l2.val < 2 ^ r := by simpa [sz, w, hj2] using l2.isLt
      have hmul2 : (j2.val + 1) * 2 ^ r ≤ (n / r) * 2 ^ r := Nat.mul_le_mul_right _ hj2
      have hmul1 : (n / r) * 2 ^ r ≤ j1.val * 2 ^ r := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul2; omega
    · have hlt1 := j1.isLt; have hlt2 := j2.isLt
      dsimp only [B] at hlt1 hlt2; split_ifs at hlt1 hlt2 <;> exact Fin.ext (by omega)
  have hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2 :=
    hblock_disj_aux (n + m - L) _ _
  have hA_disj : ∀ j1 j2 l1 l2, ancB j1 l1 = ancB j2 l2 → j1 = j2 :=
    hblock_disj_aux n _ _
  have hO_disj : ∀ j1 j2 i1 i2, outBlock j1 i1 = outBlock j2 i2 → j1 = j2 := fun j1 j2 i1 i2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at hv
    have hi1 : i1.val < r := lt_of_lt_of_le i1.isLt (hw_le_r j1)
    have hi2 : i2.val < r := lt_of_lt_of_le i2.isLt (hw_le_r j2)
    have hd1 : (i1.val + j1.val * r) / r = j1.val := by
      have : i1.val + j1.val * r = r * j1.val + i1.val := by ring
      rw [this, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hi1, add_zero]
    have hd2 : (i2.val + j2.val * r) / r = j2.val := by
      have : i2.val + j2.val * r = r * j2.val + i2.val := by ring
      rw [this, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hi2, add_zero]
    exact Fin.ext (by rw [← hd1, hv, hd2])
  have hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2 := fun j1 j2 r1 r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at hv
    set off := n + ℓ_n + 3 * k
    have hd1 : (r1.val + (off + j1.val * k) - off) / k = j1.val := by
      have : r1.val + (off + j1.val * k) - off = k * j1.val + r1.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt r1.isLt, add_zero]
    have hd2 : (r2.val + (off + j2.val * k) - off) / k = j2.val := by
      have : r2.val + (off + j2.val * k) - off = k * j2.val + r2.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt r2.isLt, add_zero]
    exact Fin.ext (by rw [← hd1, hv, hd2])
  -- Pairwise disjointness between registers
  have h_pl : ∀ i1 i2, idxTop i1 ≠ idxLow i2 := fun i1 i2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_ps : ∀ i r1, idxTop i ≠ uSrc r1 := fun i r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_pd : ∀ i r1, idxTop i ≠ uDst r1 := fun i r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_pt : ∀ i r1, idxTop i ≠ workK r1 := fun i r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_pc : ∀ i j r1, idxTop i ≠ copyAnc j r1 := fun i j r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_pb : ∀ i j l, idxTop i ≠ regB j l := fun i j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_ls : ∀ i r1, idxLow i ≠ uSrc r1 := fun i r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_ld : ∀ i r1, idxLow i ≠ uDst r1 := fun i r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_lt : ∀ i r1, idxLow i ≠ workK r1 := fun i r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_lc : ∀ i j r1, idxLow i ≠ copyAnc j r1 := fun i j r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_lb : ∀ i j l, idxLow i ≠ regB j l := fun i j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_sd : ∀ r1 r2, uSrc r1 ≠ uDst r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_st : ∀ r1 r2, uSrc r1 ≠ workK r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_sc : ∀ r1 j r2, uSrc r1 ≠ copyAnc j r2 := fun r1 j r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_sb : ∀ r1 j l, uSrc r1 ≠ regB j l := fun r1 j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_td : ∀ r1 r2, workK r1 ≠ uDst r2 := fun r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_dc : ∀ r1 j r2, uDst r1 ≠ copyAnc j r2 := fun r1 j r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_db : ∀ r1 j l, uDst r1 ≠ regB j l := fun r1 j l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_ct : ∀ j r1 r2, copyAnc j r1 ≠ workK r2 := fun j r1 r2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_bt : ∀ j l r1, regB j l ≠ workK r1 := fun j l r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this; omega
  have h_bc : ∀ j1 l j2 r1, regB j1 l ≠ copyAnc j2 r1 := fun j1 l j2 r1 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this
    have hlt := fin_mul_add_lt_p2 j2 r1
    have hp1 : ℓ_n + 3 * k + B * k + L ≤ m := hm_p1
    omega
  have hUO : ∀ j1 l j2 i, regB j1 l ≠ outBlock j2 i := fun j1 l j2 i h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this
    have := hbit_end j2; omega
  have hUA : ∀ j1 l1 j2 l2, regB j1 l1 ≠ ancB j2 l2 := fun j1 l1 j2 l2 h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this
    have := hregB_end j2; omega
  have hOA : ∀ j1 i j2 l, outBlock j1 i ≠ ancB j2 l := fun j1 i j2 l h => by
    have := congrArg Fin.val h; rw [blockEmb_val_p2, blockEmb_val_p2] at this
    have := hbit_end j1; omega
  -- Assemble Phase 1 (`C2`) and Phase 2 (`C3`)
  let C2 : Circuit (n + m) := phase1BlocksOn sz codeAll idxTop idxLow uSrc uDst workK copyAnc regB
    hC_disj h_lt h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct
  let C3 : Circuit (n + m) := phase2BlocksOn w regB outBlock ancB
    (fun j l1 l2 => hUA j l1 j l2) (fun j i l => hOA j i j l)
  let C : Circuit (n + m) := C1 ++ C2 ++ C3
  have hC2_props := phase1BlocksOn_props hB_pos hk_le sz codeAll idxTop idxLow uSrc uDst workK
    copyAnc regB hB_disj hC_disj h_lt h_pt h_pd h_st h_sd h_td h_dc h_bc h_ct
  have hC3_props := phase2BlocksOn_props w hw_le_r regB outBlock ancB hB_disj hO_disj hA_disj
    hUO hUA hOA
  have hC2_dp_bound : circuitDepth C2 ≤ 33240 * (d * (Nat.clog 2 (n * k) + 1)) / k := by
    have hp_le_n : p ≤ n := le_trans (Nat.sub_le _ _) hℓn_le_n
    have hclog_p : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (n * k) + 1 := by
      have h1 : p + 1 ≤ 2 * (n * k) := by
        have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk_pos
        omega
      have h2 : Nat.clog 2 (p + 1) ≤ Nat.clog 2 (2 * (n * k)) := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (2 * (n * k)) ≤ Nat.clog 2 (n * k) + 1 := by
        have hpow : 2 * (n * k) ≤ 2 ^ (Nat.clog 2 (n * k) + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega) _)
        exact Nat.clog_le_of_le_pow hpow
      omega
    have hclog_B : Nat.clog 2 (B + 1) ≤ Nat.clog 2 (n * k) + 1 := by
      have h1 : B + 1 ≤ 2 * (n * k) := by
        have hnk : n ≤ n * k := Nat.le_mul_of_pos_right n hk_pos
        omega
      have h2 : Nat.clog 2 (B + 1) ≤ Nat.clog 2 (2 * (n * k)) := Nat.clog_mono_right 2 h1
      have h3 : Nat.clog 2 (2 * (n * k)) ≤ Nat.clog 2 (n * k) + 1 := by
        have hpow : 2 * (n * k) ≤ 2 ^ (Nat.clog 2 (n * k) + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega) _)
        exact Nat.clog_le_of_le_pow hpow
      omega
    have hℓk_le_clog : ℓ_k ≤ Nat.clog 2 (n * k) := by
      have hk_nk : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
      have h1 := Nat.clog_mono_right 2 hk_nk
      rwa [Nat.clog_pow 2 ℓ_k (by omega)] at h1
    set D := Nat.clog 2 (n * k) + 1
    have hD_pos : 1 ≤ D := by omega
    have hdp_raw : circuitDepth C2 ≤ 100 * ℓ_k + 4 + ((d + k - 1) / k) *
        (5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698) :=
      hC2_props.2.2.2
    have hstep_dp : 5402 * Nat.clog 2 (p + 1) + 5404 * Nat.clog 2 (B + 1) + 12 * ℓ_k + 5698 ≤
        16516 * D := by omega
    have hchunks_mul : ((d + k - 1) / k) * k ≤ 2 * d := by
      have := Nat.div_mul_le_self (d + k - 1) k; omega
    have htot_mul : circuitDepth C2 * k ≤ 33240 * (d * D) := by
      have h1 : circuitDepth C2 ≤ 104 * D + ((d + k - 1) / k) * (16516 * D) := by
        have := Nat.mul_le_mul_left ((d + k - 1) / k) hstep_dp; omega
      have h2 : (104 * D + ((d + k - 1) / k) * (16516 * D)) * k =
          104 * D * k + (((d + k - 1) / k) * k) * (16516 * D) := by ring
      have h3 : 104 * D * k ≤ 104 * D * d := Nat.mul_le_mul_left _ hk_le
      have h4 : (((d + k - 1) / k) * k) * (16516 * D) ≤ (2 * d) * (16516 * D) :=
        Nat.mul_le_mul_right _ hchunks_mul
      have h5 : 104 * D * d + (2 * d) * (16516 * D) ≤ 33240 * (d * D) := by
        have : 104 * D * d + (2 * d) * (16516 * D) = 33136 * (d * D) := by ring
        omega
      have hmul_le := Nat.mul_le_mul_right k h1
      omega
    exact (Nat.le_div_iff_mul_le hk_pos).mpr htot_mul
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · -- Elementarity
    exact isElementary_append.mpr
      ⟨isElementary_append.mpr ⟨isElementary_mapWires e1 hC1_el, hC2_props.1⟩, hC3_props.1⟩
  · -- Exact state preparation `PreparesWithAncillas C ψ.toQubits`
    rw [preparesWithAncillas_iff, SparseState.toQubits_eq_sum, map_sum]
    simp only [map_smul, embedState_blockEmb_zero_ket]
    dsimp only [C]
    rw [Circuit.eval_append, Circuit.eval_append]
    -- Stage 1 output
    have hinit : ket (fun _ : Fin (n + m) => false) =
        embedState e1 (fun _ => false) (ket (fun _ : Fin (ℓ_n + (m - ℓ_n)) => false)) := by
      rw [embedState_ket]; congr 1; funext q
      rw [glue_blockEmb_apply]; split_ifs <;> rfl
    have hstage1 : Circuit.eval C1 (ket (fun _ : Fin (n + m) => false)) =
        ∑ i : Fin d, ψ.amp i • ket (fun q : Fin (n + m) =>
          if h : n ≤ q.val ∧ q.val < n + ℓ_n then
            natToBitString ℓ_n i.val ⟨q.val - n, by omega⟩
          else false) := by
      dsimp only [C1]
      rw [hinit, Circuit.eval_mapWires_embedState, hC1_eval, map_sum]
      rw [sum_bitString_filter_p2 hd_le_pow
        (fun z => embedState e1 (fun _ => false) (α z • ket (padZeros z)))
        (fun z hz => by simp [α, hz])]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbn := bitStringToNat_natToBitString (lt_of_lt_of_le i.isLt hd_le_pow)
      have hαi : α (natToBitString ℓ_n i.val) = ψ.amp i := by
        simp only [α, hbn, i.isLt, ↓reduceDIte]
      rw [hαi, map_smul, embedState_ket]
      congr 2; funext q
      rw [glue_blockEmb_apply]
      by_cases hq1 : n ≤ q.val ∧ q.val < n + (ℓ_n + (m - ℓ_n))
      · simp only [hq1, and_self, ↓reduceDIte]
        by_cases hq2 : q.val < n + ℓ_n
        · have hsub : q.val - n < ℓ_n := by omega
          have hcond : n ≤ q.val ∧ q.val < n + ℓ_n := ⟨hq1.1, hq2⟩
          simp only [hcond, and_self, ↓reduceDIte]
          exact padZeros_lt (natToBitString ℓ_n i.val) hsub
        · have hge : ℓ_n ≤ q.val - n := by omega
          simp only [hq2, and_false, ↓reduceDIte]
          exact padZeros_ge (natToBitString ℓ_n i.val) hge
      · have hnot : ¬(n ≤ q.val ∧ q.val < n + ℓ_n) := by omega
        simp only [hq1, hnot, ↓reduceDIte]
    rw [hstage1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    congr 1
    -- Stage 2 (Phase 1) on basis term `i`
    have hstage2 : Circuit.eval C2 (ket (fun q : Fin (n + m) =>
        if h : n ≤ q.val ∧ q.val < n + ℓ_n then
          natToBitString ℓ_n i.val ⟨q.val - n, by omega⟩
        else false)) =
        ket (fun q : Fin (n + m) =>
          if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = q then
            decide (codeAll i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
          else false) := by
      dsimp only [C2]
      rw [eval_phase1BlocksOn hB_pos hd_pos hk_le sz codeAll hcodeAll_inj idxTop idxLow uSrc uDst
        workK copyAnc regB hB_disj hC_disj h_pl h_ps h_pd h_pt h_pc h_pb h_ls h_ld h_lt h_lc h_lb
        h_sd h_st h_sc h_sb h_td h_dc h_db h_ct h_bt h_bc _ i]
      · congr 1; funext q
        by_cases hqT : ∃ t : Fin (Nat.clog 2 d - ℓ_k), idxTop t = q
        · obtain ⟨t, rfl⟩ := hqT
          have hex : ∃ t' : Fin (Nat.clog 2 d - ℓ_k), idxTop t' = idxTop t := ⟨t, rfl⟩
          have hnoB : ¬∃ j l, regB j l = idxTop t := fun ⟨j, l, h⟩ => h_pb t j l h.symm
          simp only [hex, ↓reduceIte, hnoB, ↓reduceDIte]
        · simp only [hqT, ↓reduceIte]
          by_cases hqL : ∃ l : Fin ℓ_k, idxLow l = q
          · obtain ⟨l, rfl⟩ := hqL
            have hex : ∃ l' : Fin ℓ_k, idxLow l' = idxLow l := ⟨l, rfl⟩
            have hnoB : ¬∃ j l', regB j l' = idxLow l := fun ⟨j, l', h⟩ => h_lb l j l' h.symm
            simp only [hex, ↓reduceIte, hnoB, ↓reduceDIte]
          · simp only [hqL, ↓reduceIte]
            by_cases hqB : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = q
            · simp only [hqB, ↓reduceDIte]
            · have hnotIdx : ¬(n ≤ q.val ∧ q.val < n + ℓ_n) := by
                rintro ⟨h1, h2⟩
                by_cases h3 : q.val < n + p
                · exact hqT ⟨⟨q.val - n, by omega⟩, Fin.ext (by rw [blockEmb_val_p2]; dsimp; omega)⟩
                · exact hqL ⟨⟨q.val - (n + p), by omega⟩,
                    Fin.ext (by rw [blockEmb_val_p2]; dsimp; omega)⟩
              simp only [hqB, hnotIdx, ↓reduceDIte]
      · intro t
        have hmem : n ≤ (idxTop t).val ∧ (idxTop t).val < n + ℓ_n := by rw [blockEmb_val_p2]; omega
        simp only [hmem, and_self, ↓reduceDIte]
        have harg : (⟨(idxTop t).val - n, by omega⟩ : Fin ℓ_n) = ⟨t.val, by omega⟩ :=
          Fin.ext (by dsimp only; rw [blockEmb_val_p2]; omega)
        rw [harg]
        have hcast : ∀ (a : ℕ) (ha : a = ℓ_n) (idx : Fin a),
            natToBitString a i.val idx = natToBitString ℓ_n i.val ⟨idx.val, ha ▸ idx.isLt⟩ := by
          rintro _ rfl _; rfl
        rw [← hcast (p + ℓ_k) hp_add ⟨t.val, by omega⟩]
        rw [natToBitString_testBit, natToBitString_testBit]
        have heq : p + ℓ_k - 1 - t.val = ℓ_k + (p - 1 - t.val) := by omega
        rw [heq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          pow_add, Nat.div_div_eq_div_mul]
      · intro l
        have hmem : n ≤ (idxLow l).val ∧ (idxLow l).val < n + ℓ_n := by rw [blockEmb_val_p2]; omega
        simp only [hmem, and_self, ↓reduceDIte]
        have harg : (⟨(idxLow l).val - n, by omega⟩ : Fin ℓ_n) = ⟨p + l.val, by omega⟩ :=
          Fin.ext (by dsimp only; rw [blockEmb_val_p2]; omega)
        rw [harg]
        have hcast : ∀ (a : ℕ) (ha : a = ℓ_n) (idx : Fin a),
            natToBitString a i.val idx = natToBitString ℓ_n i.val ⟨idx.val, ha ▸ idx.isLt⟩ := by
          rintro _ rfl _; rfl
        rw [← hcast (p + ℓ_k) hp_add ⟨p + l.val, by omega⟩]
        rw [natToBitString_testBit, natToBitString_testBit]
        have heq : p + ℓ_k - 1 - (p + l.val) = ℓ_k - 1 - l.val := by omega
        have hlt : ℓ_k - 1 - l.val < ℓ_k := by omega
        rw [heq, Nat.testBit_mod_two_pow]; simp [hlt]
      · intro r1
        have hno : ¬(n ≤ (uSrc r1).val ∧ (uSrc r1).val < n + ℓ_n) := by rw [blockEmb_val_p2]; omega
        simp [hno]
      · intro r1
        have hno : ¬(n ≤ (uDst r1).val ∧ (uDst r1).val < n + ℓ_n) := by rw [blockEmb_val_p2]; omega
        simp [hno]
      · intro r1
        have hno : ¬(n ≤ (workK r1).val ∧ (workK r1).val < n + ℓ_n) := by
          rw [blockEmb_val_p2]; omega
        simp [hno]
      · intro j r1
        have hno : ¬(n ≤ (copyAnc j r1).val ∧ (copyAnc j r1).val < n + ℓ_n) := by
          rw [blockEmb_val_p2]; omega
        simp [hno]
      · intro j l
        have hno : ¬(n ≤ (regB j l).val ∧ (regB j l).val < n + ℓ_n) := by
          rw [blockEmb_val_p2]; omega
        simp [hno]
    rw [hstage2]
    -- Stage 3 (Phase 2) on basis term `i`
    dsimp only [C3]
    rw [eval_phase2BlocksOn w regB outBlock ancB hB_disj hO_disj hUO hUA hOA (codeAll i)]
    · congr 1; funext q
      by_cases hqn : q.val < n
      · have hj_lt : q.val / r < B := by
          dsimp only [B]; split_ifs with hmod
          · have h1 : q.val < r * (n / r) := by
              rw [mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact hqn
            exact Nat.div_lt_of_lt_mul h1
          · have h1 : q.val / r ≤ n / r := Nat.div_le_div_right (le_of_lt hqn)
            omega
        let j : Fin B := ⟨q.val / r, hj_lt⟩
        have hrem_lt : q.val % r < w j := by
          dsimp only [w, j]; split_ifs with hdiv
          · exact Nat.mod_lt q.val hr_pos
          · have hdiv_eq : q.val / r = n / r := by
              have : q.val / r ≤ n / r := Nat.div_le_div_right (le_of_lt hqn)
              omega
            have hdm1 := Nat.div_add_mod q.val r
            have hdm2 := Nat.div_add_mod n r
            rw [hdiv_eq] at hdm1; omega
        let idx : Fin (w j) := ⟨q.val % r, hrem_lt⟩
        have hqO : outBlock j idx = q := Fin.ext (by
          rw [blockEmb_val_p2]; dsimp only [j, idx]
          have hdm := Nat.div_add_mod q.val r; rw [mul_comm] at hdm; omega)
        have hexO : ∃ j' : Fin B, ∃ idx' : Fin (w j'), outBlock j' idx' = q := ⟨j, idx, hqO⟩
        have hsig := regB_eq_sigma outBlock hO_disj
          ((Classical.choose_spec (Classical.choose_spec hexO)).trans hqO.symm)
        simp only [hexO, ↓reduceDIte, padZeros_lt _ hqn]
        have hval_eq : natToBitString (w (Classical.choose hexO))
            (codeAll i (Classical.choose hexO)).val
            (Classical.choose (Classical.choose_spec hexO)) =
            natToBitString (w j) (codeAll i j).val idx :=
          congrArg (fun u : Σ j' : Fin B, Fin (w j') =>
            natToBitString (w u.1) (codeAll i u.1).val u.2) hsig
        rw [hval_eq]
        have hslice_len : j.val * r + w j - j.val * r = w j := Nat.add_sub_cancel_left _ _
        have hnat := natToBitString_bitStringToNat
          (bitSlice (ψ.basis i) (j.val * r) (j.val * r + w j) (hbit_end j))
        have hbit : natToBitString (w j) (codeAll i j).val idx =
            bitSlice (ψ.basis i) (j.val * r) (j.val * r + w j) (hbit_end j)
              ⟨idx.val, by omega⟩ := by
          have hcast : ∀ (a : ℕ) (ha : a = w j) (v : ℕ) (idx' : Fin a),
              natToBitString a v idx' = natToBitString (w j) v ⟨idx'.val, ha ▸ idx'.isLt⟩ := by
            rintro _ rfl _ _; rfl
          rw [← hcast _ hslice_len (codeAll i j).val ⟨idx.val, by omega⟩]
          exact congrFun hnat ⟨idx.val, by omega⟩
        rw [hbit, bitSlice_get]
        exact congrArg (ψ.basis i) (Fin.ext (by
          dsimp only [j, idx]; rw [mul_comm]; exact Nat.div_add_mod q.val r))
      · have hnoO : ¬∃ j : Fin B, ∃ idx : Fin (w j), outBlock j idx = q := fun ⟨j, idx, h⟩ => by
          have hv := congrArg Fin.val h; rw [blockEmb_val_p2] at hv
          have := hbit_end j; omega
        rw [padZeros_ge _ (by omega : n ≤ q.val)]
        simp only [hnoO, ↓reduceDIte]
        by_cases hqB : ∃ j : Fin B, ∃ l : Fin (2 ^ w j), regB j l = q
        · simp only [hqB, ↓reduceIte]
        · have hqB' : ¬∃ j : Fin B, ∃ l : Fin (sz j), regB j l = q := hqB
          simp only [hqB, ↓reduceIte, hqB', ↓reduceDIte]
    · intro j l
      have hex : ∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = regB j l := ⟨j, l, rfl⟩
      have hsig := regB_eq_sigma regB hB_disj (Classical.choose_spec (Classical.choose_spec hex))
      simp only [hex, ↓reduceDIte]
      have hdec := congrArg (fun u : Σ j' : Fin B, Fin (sz j') =>
        decide (codeAll i u.1 = u.2)) hsig
      rw [hdec]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eq_comm)
    · intro j idx
      have hno : ¬∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = outBlock j idx :=
        fun ⟨j', l', h⟩ => hUO j' l' j idx h
      simp only [hno, ↓reduceDIte]
    · intro j l
      have hno : ¬∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = ancB j l :=
        fun ⟨j', l', h⟩ => hUA j' l' j l h
      simp only [hno, ↓reduceDIte]
  · -- Size bound
    dsimp only [C, C1]
    rw [circuitSize_append, circuitSize_append, circuitSize_mapWires]
    have h3sz : circuitSize C3 ≤ 100 * L := by
      have h := hC3_props.2.1
      rw [sum_two_pow_blocks n r] at h
      exact h
    have h2sz : circuitSize C2 ≤ 20034 * B * d + 10008 * d * ℓ_n / k := hC2_props.2.2.1
    omega
  · -- Depth bound
    dsimp only [C]
    have hd1 := circuitDepth_append_le (C1 ++ C2) C3
    have hd2 := circuitDepth_append_le C1 C2
    have h1dp : (circuitDepth C1 : ℝ) ≤
        (72 * (ℓ_n : ℝ) + 48) * (2 ^ ℓ_n : ℝ) / ((m - ℓ_n : ℕ) : ℝ) + 120 * (ℓ_n : ℝ) + 130 := by
      dsimp only [C1]; rw [circuitDepth_mapWires]; exact hC1_dp
    have h2dp : (circuitDepth C2 : ℝ) ≤
        ((33240 * (d * (Nat.clog 2 (n * k) + 1)) / k : ℕ) : ℝ) := by
      exact_mod_cast hC2_dp_bound
    have h3dp : (circuitDepth C3 : ℝ) ≤ ((100 * r + 4 : ℕ) : ℝ) := by
      exact_mod_cast hC3_props.2.2
    have htot : (circuitDepth (C1 ++ C2 ++ C3) : ℝ) ≤
        (circuitDepth C1 : ℝ) + (circuitDepth C2 : ℝ) + (circuitDepth C3 : ℝ) := by
      have : circuitDepth (C1 ++ C2 ++ C3) ≤ circuitDepth C1 + circuitDepth C2 + circuitDepth C3 :=
        by omega
      exact_mod_cast this
    linarith

end Papers.arxiv_2506_16964
