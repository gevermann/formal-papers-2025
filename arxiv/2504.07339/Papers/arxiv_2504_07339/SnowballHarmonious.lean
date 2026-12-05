module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.Snowball

/-!
# Harmonious Snowball Fight Graphs and `lem:sf_existence`

This module formalizes Definition `def:snowball_harmonious` (`main.tex:651-662`) and
Lemma `lem:sf_existence` (`main.tex:664-667`): the infinite family `{L_n}_{n ≥ 1}` of
harmonious snowball fight numbered linear graphs of lengths `2 ^ n - 1`, and the proof that
both the repaired Snowball Fight! machine (`snowballMachine`) and the literal `main.tex`
machine (`snowballMachineRaw`) accept every `L_n`.

## Main definitions

- `Papers.arxiv_2504_07339.lWord`, `rWord`: inductive direction/snowball words `l_n` and `r_n`.
- `Papers.arxiv_2504_07339.sfPathGraph`: path graph over `SFLabel` induced by a word and offset.
- `Papers.arxiv_2504_07339.harmoniousGraphLift`, `harmoniousGraph`: harmonious SFNLGs `L_n`.

## Main results

- `Papers.arxiv_2504_07339.lWord_length`, `rWord_length`: `|l_n| = |r_n| = 2 ^ n - 1`.
- `Papers.arxiv_2504_07339.harmoniousGraphLift_isSFNLG`: every `L_n` is an SFNLG of length
  `2 ^ n - 1`.
- `Papers.arxiv_2504_07339.lem_sf_existence`: for every `n ≥ 1`, the unique synchronous run of
  `sfMachine repaired` on `L_n` is accepting (for both `repaired = true` and `repaired = false`).
- `Papers.arxiv_2504_07339.harmoniousGraphLift_mem_snowballAut`: every `L_n` is accepted by
  `snowballAut`.
-/

namespace Papers.arxiv_2504_07339

public section

universe u

/-! ### Harmonious Words `l_n` and `r_n` (`def:snowball_harmonious`) -/

/-- Simultaneous recursion defining `(l_n, r_n)` for `n ≥ 1` (`def:snowball_harmonious`). -/
def lrWord : ℕ → List (Dir × Bool) × List (Dir × Bool)
  | 0 => ([], [])
  | 1 => ([(.left, true)], [(.right, true)])
  | n + 2 =>
    let p := lrWord (n + 1)
    (p.2 ++ [(.right, false)] ++ p.1, p.2 ++ [(.left, false)] ++ p.1)

/-- Harmonious left-exiting word `l_n` over `{-1, +1} × {0, 1}` (`def:snowball_harmonious`). -/
def lWord (n : ℕ) : List (Dir × Bool) := (lrWord n).1

/-- Harmonious right-exiting word `r_n` over `{-1, +1} × {0, 1}` (`def:snowball_harmonious`). -/
def rWord (n : ℕ) : List (Dir × Bool) := (lrWord n).2

/-- Base case `l_1 = [(-1, 1)]`. -/
theorem lWord_one : lWord 1 = [(.left, true)] := by rfl

/-- Base case `r_1 = [(+1, 1)]`. -/
theorem rWord_one : rWord 1 = [(.right, true)] := by rfl

/-- Inductive step `l_{n+1} = r_n ++ [(+1, 0)] ++ l_n` for `n ≥ 1`. -/
theorem lWord_succ (n : ℕ) (hn : 1 ≤ n) :
    lWord (n + 1) = rWord n ++ [(.right, false)] ++ lWord n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Inductive step `r_{n+1} = r_n ++ [(-1, 0)] ++ l_n` for `n ≥ 1`. -/
theorem rWord_succ (n : ℕ) (hn : 1 ≤ n) :
    rWord (n + 1) = rWord n ++ [(.left, false)] ++ lWord n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Length of `l_n` and `r_n`: both equal `2 ^ n - 1` for `n ≥ 1`. -/
theorem lrWord_length (n : ℕ) (hn : 1 ≤ n) :
    (lWord n).length = 2 ^ n - 1 ∧ (rWord n).length = 2 ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk ih =>
    rw [lWord_succ k hk, rWord_succ k hk]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [List.length_append, List.length_singleton, ih.1, ih.2]
    have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega

/-- Length of `l_n` is `2 ^ n - 1` for `n ≥ 1`. -/
theorem lWord_length (n : ℕ) (hn : 1 ≤ n) : (lWord n).length = 2 ^ n - 1 := (lrWord_length n hn).1

/-- Length of `r_n` is `2 ^ n - 1` for `n ≥ 1`. -/
theorem rWord_length (n : ℕ) (hn : 1 ≤ n) : (rWord n).length = 2 ^ n - 1 := (lrWord_length n hn).2

/-- Helper word selector: `false` selects `lWord n`, `true` selects `rWord n`. -/
def lrSelect (isRight : Bool) (n : ℕ) : List (Dir × Bool) := if isRight then rWord n else lWord n

/-- Length of `lrSelect isRight n` is `2 ^ n - 1` for `n ≥ 1`. -/
theorem lrSelect_length (isRight : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (lrSelect isRight n).length = 2 ^ n - 1 := by
  cases isRight <;> simp only [lrSelect, Bool.false_eq_true, ↓reduceIte]
  · exact lWord_length n hn
  · exact rWord_length n hn

/-- Every even-indexed entry of `lWord n` and `rWord n` holds a snowball, and every odd-indexed
entry does not. -/
theorem lrWord_ball_parity (n : ℕ) (hn : 1 ≤ n) :
    (∀ i (hi : i < (lWord n).length), ((lWord n)[i]).2 = decide (i % 2 = 0)) ∧
    (∀ i (hi : i < (rWord n).length), ((rWord n)[i]).2 = decide (i % 2 = 0)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    constructor <;> · intro i hi; have hi0 : i = 0 := (by change i < 1 at hi; omega); subst hi0; rfl
  | succ k hk ih =>
    have hlk : (lWord k).length = 2 ^ k - 1 := lWord_length k hk
    have hrk : (rWord k).length = 2 ^ k - 1 := rWord_length k hk
    have hpow : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk; simpa using this
    have heven : 2 ^ k % 2 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.pow_succ]; omega
    have hstep : ∀ d : Dir, ∀ i (hi : i < (rWord k ++ [(d, false)] ++ lWord k).length),
          ((rWord k ++ [(d, false)] ++ lWord k)[i]).2 = decide (i % 2 = 0) := by
      intro d i hi
      have hlen1 : (rWord k ++ [(d, false)]).length = 2 ^ k := by
        simp only [List.length_append, List.length_singleton]; omega
      by_cases h1 : i < (rWord k).length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact ih.2 i h1
      · by_cases h2 : i = (rWord k).length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [show i - (rWord k).length = 0 by omega, List.getElem_singleton]
          rw [show i % 2 = 1 by omega]; rfl
        · rw [List.getElem_append_right (by omega)]
          rw [ih.1 (i - (rWord k ++ [(d, false)]).length)
            (by simp only [List.length_append, List.length_singleton] at hi ⊢; omega)]
          rw [show (i - (rWord k ++ [(d, false)]).length) % 2 = i % 2 by rw [hlen1]; omega]
    exact ⟨fun i hi ↦ by
        simpa only [← lWord_succ k hk] using hstep Dir.right i (by rwa [← lWord_succ k hk]),
      fun i hi ↦ by
        simpa only [← rWord_succ k hk] using hstep Dir.left i (by rwa [← rWord_succ k hk])⟩

/-! ### Snowball Path Graphs and Harmonious SFNLGs -/

/-- Path graph over `SFLabel` whose `i`-th vertex carries numbering `c₀ + i` and direction/snowball
from `W[i]`. -/
@[expose] def sfPathGraph (W : List (Dir × Bool)) (hW : 0 < W.length) (c₀ : ZMod 3) :
    LabelledGraph.{u} SFLabel where
  V := ULift.{u} (Fin W.length)
  graph :=
    { Adj := fun x y ↦ x.down.val + 1 = y.down.val ∨ y.down.val + 1 = x.down.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  connected := by
    have : Nonempty (ULift.{u} (Fin W.length)) := ⟨ULift.up ⟨0, hW⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hreach0 : ∀ k (hk : k < W.length),
        SimpleGraph.Reachable
          { Adj := fun a b : ULift.{u} (Fin W.length) ↦
              a.down.val + 1 = b.down.val ∨ b.down.val + 1 = a.down.val
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun _ h ↦ by omega⟩ }
          (ULift.up ⟨0, hW⟩) (ULift.up ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
    exact (hreach0 x.down.val x.down.isLt).symm.trans (hreach0 y.down.val y.down.isLt)
  finiteV := inferInstance
  label x := (c₀ + (x.down.val : ZMod 3), (W[x.down.val]).1, (W[x.down.val]).2)

/-- The `n`-th harmonious SFNLG `L_n` (`n ≥ 1`, length `2 ^ n - 1`) in universe `u`
(`def:snowball_harmonious`). -/
def harmoniousGraphLift (n : ℕ) (hn : 1 ≤ n) : LabelledGraph.{u} SFLabel :=
  sfPathGraph.{u} (lWord n) (by
    rw [lWord_length n hn]
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
    simp only [pow_one] at this; omega) 0

/-- The mirrored `n`-th harmonious SFNLG `R_n` (`n ≥ 1`, length `2 ^ n - 1`) in universe `u`. -/
def harmoniousRightGraphLift (n : ℕ) (hn : 1 ≤ n) : LabelledGraph.{u} SFLabel :=
  sfPathGraph.{u} (rWord n) (by
    rw [rWord_length n hn]
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
    simp only [pow_one] at this; omega) 0

/-- The `n`-th harmonious SFNLG `L_n` in `Type 0`. -/
abbrev harmoniousGraph (n : ℕ) (hn : 1 ≤ n) : LabelledGraph.{0} SFLabel :=
  harmoniousGraphLift.{0} n hn

/-- Every `harmoniousGraphLift n hn` is an SFNLG of exact length `2 ^ n - 1`. -/
theorem harmoniousGraphLift_isNLG_length (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : Fin (2 ^ n - 1) ≃ (harmoniousGraphLift.{u} n hn).V,
      (∀ i j : Fin (2 ^ n - 1),
        (harmoniousGraphLift.{u} n hn).graph.Adj (e i) (e j) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ i : Fin (2 ^ n - 1),
        ((harmoniousGraphLift.{u} n hn).label (e i)).1 = (i.val : ZMod 3)) := by
  have hlen : (lWord n).length = 2 ^ n - 1 := lWord_length n hn
  let e : Fin (2 ^ n - 1) ≃ (harmoniousGraphLift.{u} n hn).V :=
    (finCongr hlen.symm).trans Equiv.ulift.symm
  refine ⟨e, fun i j ↦ ?_, fun i ↦ ?_⟩
  · change (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    rfl
  · change (0 : ZMod 3) + (i.val : ZMod 3) = (i.val : ZMod 3)
    rw [zero_add]

/-- Every harmonious graph `L_n` belongs to `IsSFNLG`. -/
theorem harmoniousGraphLift_isSFNLG (n : ℕ) (hn : 1 ≤ n) :
    IsSFNLG (harmoniousGraphLift.{u} n hn) := by
  rw [isSFNLG_iff, isNLG_iff]
  obtain ⟨e, hadj, hlab⟩ := harmoniousGraphLift_isNLG_length.{u} n hn
  have hm : 1 ≤ 2 ^ n - 1 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
    simp only [pow_one] at this; omega
  exact ⟨2 ^ n - 1, hm, e, hadj, hlab⟩

/-! ### Path Vertex Helpers and Local Transition Lemmas -/

private def sfPathV (W : List (Dir × Bool)) (hW : 0 < W.length) (c₀ : ZMod 3)
    (i : ℕ) (hi : i < W.length) : (sfPathGraph.{u} W hW c₀).V :=
  ULift.up ⟨i, hi⟩

private def sfPathIdx {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    (v : (sfPathGraph.{u} W hW c₀).V) : Fin W.length :=
  v.down

private theorem sfPathV_idx (W : List (Dir × Bool)) (hW : 0 < W.length) (c₀ : ZMod 3)
    (i : ℕ) (hi : i < W.length) :
    (sfPathIdx (sfPathV.{u} W hW c₀ i hi)).val = i := rfl

private theorem sfPathV_eta {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    (v : (sfPathGraph.{u} W hW c₀).V) :
    sfPathV.{u} W hW c₀ (sfPathIdx v).val (sfPathIdx v).isLt = v := rfl

private theorem sfPathV_ext {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    {u v : (sfPathGraph.{u} W hW c₀).V} (h : (sfPathIdx u).val = (sfPathIdx v).val) :
    u = v :=
  ULift.ext (Fin.ext h)

private theorem sfPathGraph_adj_iff {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    (x y : (sfPathGraph.{u} W hW c₀).V) :
    (sfPathGraph.{u} W hW c₀).graph.Adj x y ↔
      (sfPathIdx x).val + 1 = (sfPathIdx y).val ∨ (sfPathIdx y).val + 1 = (sfPathIdx x).val :=
  Iff.rfl

private theorem sfPathGraph_label {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    (x : (sfPathGraph.{u} W hW c₀).V) :
    (sfPathGraph.{u} W hW c₀).label x =
      (c₀ + ((sfPathIdx x).val : ZMod 3), (W[(sfPathIdx x).val]).1, (W[(sfPathIdx x).val]).2) :=
  rfl

private theorem sfPathGraph_label_fst {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    (x : (sfPathGraph.{u} W hW c₀).V) :
    ((sfPathGraph.{u} W hW c₀).label x).1 = c₀ + ((sfPathIdx x).val : ZMod 3) := rfl

private theorem sfPathGraph_label_ball {W : List (Dir × Bool)} {hW : 0 < W.length} {c₀ : ZMod 3}
    (x : (sfPathGraph.{u} W hW c₀).V) :
    ((sfPathGraph.{u} W hW c₀).label x).2.2 = (W[(sfPathIdx x).val]).2 := rfl

private theorem zmod3_cast_pred (c₀ : ZMod 3) {i : ℕ} (hi : 0 < i) :
    c₀ + ((i - 1 : ℕ) : ZMod 3) = (c₀ + (i : ZMod 3)) + Dir.left.toZMod3 := by
  have h1 : ((i - 1 : ℕ) : ZMod 3) + 1 = (i : ZMod 3) := by
    have := congrArg (Nat.cast : ℕ → ZMod 3) (show i - 1 + 1 = i by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have h2 : ((i - 1 : ℕ) : ZMod 3) = (i : ZMod 3) + 2 := by
    have hsub := congrArg (fun x : ZMod 3 ↦ x + 2) h1
    rw [add_assoc, show (1 : ZMod 3) + 2 = 0 by decide, add_zero] at hsub; exact hsub
  change c₀ + ((i - 1 : ℕ) : ZMod 3) = (c₀ + (i : ZMod 3)) + 2; rw [h2, add_assoc]

private theorem zmod3_cast_succ (c₀ : ZMod 3) (i : ℕ) :
    c₀ + ((i + 1 : ℕ) : ZMod 3) = (c₀ + (i : ZMod 3)) + Dir.right.toZMod3 := by
  change c₀ + ((i + 1 : ℕ) : ZMod 3) = (c₀ + (i : ZMod 3)) + 1
  rw [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem zmod3_sub_dir_eq_add_neg (n : ZMod 3) (d : Dir) :
    n - d.toZMod3 = n + d.neg.toZMod3 := by
  cases d <;> rw [sub_eq_add_neg] <;> congr 1

/-- On any odd-length alternating-ball path graph, step 0 (`SF-init`) succeeds at every node for
both `repaired = true` and `repaired = false`. -/
private theorem sfPathGraph_step1 (repaired : Bool) (W : List (Dir × Bool)) (hW : 0 < W.length)
    (c₀ : ZMod 3) (hodd : W.length % 2 = 1)
    (hpar : ∀ i (hi : i < W.length), (W[i]).2 = decide (i % 2 = 0))
    (i : ℕ) (hi : i < W.length) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 1 (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) (W[i]).1 (W[i]).2 := by
  have h0 : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 0 (sfPathV W hW c₀ i hi) =
      .marked (c₀ + (i : ZMod 3)) (W[i]).1 (W[i]).2 := by
    rw [syncRun_zero, sfMachine_init, sfPathGraph_label]; rfl
  rw [show (1 : ℕ) = 0 + 1 by rfl, syncRun_succ, h0, sfMachine_delta_marked]
  have hnb0 : ∀ q : SFState, (q = .bot ∨ q = .check ∨ q = .box) →
      ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 0)
        (sfPathV W hW c₀ i hi) q).val := by
    intro q hq h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
    rw [syncRun_zero, sfMachine_init] at hw; rcases hq with rfl | rfl | rfl <;> cases hw
  have hno_same : ¬ 0 < sfMarkedNumSum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 0)
      (sfPathV W hW c₀ i hi)) (c₀ + (i : ZMod 3)) := by
    rw [sfMarkedNumSum_pos_iff]
    rintro ⟨w, hadj, hlab⟩
    rw [sfPathGraph_label_fst] at hlab; rw [sfPathGraph_adj_iff, sfPathV_idx] at hadj
    rcases hadj with h1 | h1
    · have hcast : c₀ + ((sfPathIdx w).val : ZMod 3) = (c₀ + (i : ZMod 3)) + 1 := by
        rw [← h1, Nat.cast_add, Nat.cast_one, add_assoc]
      exact zmod3_ne_add_one (c₀ + (i : ZMod 3)) (hlab.symm.trans hcast)
    · have hcast : c₀ + (i : ZMod 3) = (c₀ + ((sfPathIdx w).val : ZMod 3)) + 1 := by
        rw [← h1, Nat.cast_add, Nat.cast_one, add_assoc]
      exact zmod3_ne_add_one (c₀ + ((sfPathIdx w).val : ZMod 3)) (hlab.trans hcast)
  have hno_dup : ∀ m : ZMod 3, ¬ 2 ≤ sfMarkedNumSum (nbhdCount (sfMachine repaired)
      (sfPathGraph.{u} W hW c₀) (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 0)
      (sfPathV W hW c₀ i hi)) m := by
    intro m; rw [sfMarkedNumSum_ge_two_iff]
    rintro ⟨w₁, w₂, hne, ha₁, ha₂, hm₁, hm₂⟩
    rw [sfPathGraph_label_fst] at hm₁ hm₂; rw [sfPathGraph_adj_iff, sfPathV_idx] at ha₁ ha₂
    have hneq : (sfPathIdx w₁).val ≠ (sfPathIdx w₂).val := fun h ↦ hne (sfPathV_ext h)
    rcases ha₁ with h1 | h1 <;> rcases ha₂ with h2 | h2
    · omega
    · have hc1 : (c₀ + (i : ZMod 3)) + 1 = m := by
        rw [← hm₁, ← h1, Nat.cast_add, Nat.cast_one, add_assoc]
      have hc2 : (c₀ + (i : ZMod 3)) - 1 = m := by
        rw [← hm₂, ← h2, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
      exact zmod3_add_one_ne_sub_one (c₀ + (i : ZMod 3)) (hc1.trans hc2.symm)
    · have hc1 : (c₀ + (i : ZMod 3)) - 1 = m := by
        rw [← hm₁, ← h1, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
      have hc2 : (c₀ + (i : ZMod 3)) + 1 = m := by
        rw [← hm₂, ← h2, Nat.cast_add, Nat.cast_one, add_assoc]
      exact zmod3_add_one_ne_sub_one (c₀ + (i : ZMod 3)) (hc2.trans hc1.symm)
    · omega
  simp only [hnb0 .bot (Or.inl rfl), hnb0 .check (Or.inr (Or.inl rfl)),
    hnb0 .box (Or.inr (Or.inr rfl)), hno_same, hno_dup 0, hno_dup 1, hno_dup 2, or_self, ↓reduceIte]
  have hx_par := hpar i hi
  by_cases heven : i % 2 = 0
  · have hs : (W[i]).2 = true := by simpa only [heven, decide_true] using hx_par
    have hball0 : sfMarkedBallSum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 0) (sfPathV W hW c₀ i hi)) = 0 := by
      rw [sfMarkedBallSum_eq_zero_iff]; intro w hadj
      rw [sfPathGraph_label_ball, hpar (sfPathIdx w).val (sfPathIdx w).isLt]
      rw [sfPathGraph_adj_iff, sfPathV_idx] at hadj
      have hne0 : (sfPathIdx w).val % 2 ≠ 0 := by rcases hadj with h1 | h1 <;> omega
      simp only [hne0, decide_false]
    have hnot2 : ¬ 2 ≤ 0 := by omega
    cases repaired with
    | true => simp only [hs, hball0, ↓reduceIte, and_self, true_or]
    | false =>
      simp only [hs, hball0, hnot2, Bool.false_eq_true, decide_true, decide_false,
        Bool.xor_false, ↓reduceIte]
  · have hs : (W[i]).2 = false := by simpa only [heven, decide_false] using hx_par
    have hx_lt : i + 1 < W.length := by omega
    have hball2 : 2 ≤ sfMarkedBallSum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 0) (sfPathV W hW c₀ i hi)) := by
      rw [sfMarkedBallSum_ge_two_iff]
      refine ⟨sfPathV W hW c₀ (i - 1) (by omega), sfPathV W hW c₀ (i + 1) hx_lt, ?_,
        (sfPathGraph_adj_iff _ _).mpr (Or.inr (by simp only [sfPathV_idx]; omega)),
        (sfPathGraph_adj_iff _ _).mpr (Or.inl rfl), ?_, ?_⟩
      · intro heq; have := congrArg (fun z ↦ (sfPathIdx z).val) heq
        simp only [sfPathV_idx] at this; omega
      · rw [sfPathGraph_label_ball, hpar _ _]; simp only [sfPathV_idx]
        have : (i - 1) % 2 = 0 := by omega
        simp only [this, decide_true]
      · rw [sfPathGraph_label_ball, hpar _ _]; simp only [sfPathV_idx]
        have : (i + 1) % 2 = 0 := by omega
        simp only [this, decide_true]
    cases repaired with
    | true => simp only [hs, hball2, ↓reduceIte, and_self, or_true]
    | false =>
      simp only [hs, hball2, Bool.false_eq_true, decide_false, decide_true,
        Bool.false_xor, ↓reduceIte]

/-- Active neighbours helper: extract `.active` states of all neighbours of `i` on `sfPathGraph`. -/
private theorem sfPathGraph_nb_active (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t i : ℕ) (hi : i < W.length)
    (hL_act : ∀ hL : 0 < i, ∃ dL sL,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i - 1) (by omega))
        = .active (c₀ + ((i - 1 : ℕ) : ZMod 3)) dL sL)
    (hR_act : ∀ hR : i + 1 < W.length, ∃ dR sR,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i + 1) hR)
        = .active (c₀ + ((i + 1 : ℕ) : ZMod 3)) dR sR) :
    ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t)
        (sfPathV W hW c₀ i hi) SFState.bot).val ∧
    ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t)
        (sfPathV W hW c₀ i hi) SFState.box).val ∧
    ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t)
        (sfPathV W hW c₀ i hi) SFState.check).val := by
  have hall : ∀ w : (sfPathGraph.{u} W hW c₀).V,
      (sfPathGraph.{u} W hW c₀).graph.Adj (sfPathV W hW c₀ i hi) w →
      ∃ d s, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t w =
        .active (c₀ + ((sfPathIdx w).val : ZMod 3)) d s := by
    intro w ha
    rw [sfPathGraph_adj_iff, sfPathV_idx] at ha
    rcases ha with h1 | h1
    · have hR : i + 1 < W.length := by have := (sfPathIdx w).isLt; omega
      obtain ⟨dR, sR, hw⟩ := hR_act hR
      have hw_eq : w = sfPathV W hW c₀ (i + 1) hR := sfPathV_ext h1.symm
      rw [hw_eq]; exact ⟨dR, sR, hw⟩
    · have hL : 0 < i := by omega
      obtain ⟨dL, sL, hw⟩ := hL_act hL
      have hw_eq : w = sfPathV W hW c₀ (i - 1) (by omega) :=
        sfPathV_ext (by rw [sfPathV_idx]; omega)
      rw [hw_eq]; exact ⟨dL, sL, hw⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h; obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
    obtain ⟨_, _, hw'⟩ := hall w ha; rw [hw'] at hw; cases hw

/-- Active left-throw step on `sfPathGraph`. -/
private theorem sfPathGraph_active_throw_left (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t i : ℕ) (hi : i < W.length) (hipos : 0 < i)
    (hi_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) .left true)
    (hL_st : ∃ dL, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
        (sfPathV W hW c₀ (i - 1) (by omega)) = .active (c₀ + ((i - 1 : ℕ) : ZMod 3)) dL false)
    (hR_act : ∀ hR : i + 1 < W.length, ∃ dR sR,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i + 1) hR) =
        .active (c₀ + ((i + 1 : ℕ) : ZMod 3)) dR sR) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (t + 1) (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) .left false := by
  obtain ⟨dL, hL⟩ := hL_st
  obtain ⟨hnb_bot, hnb_box, hnb_chk⟩ := sfPathGraph_nb_active repaired W hW c₀ t i hi
    (fun _ ↦ ⟨dL, false, hL⟩) hR_act
  rw [syncRun_succ, hi_st, sfMachine_delta_active]
  have hadjL : (sfPathGraph.{u} W hW c₀).graph.Adj (sfPathV W hW c₀ i hi)
      (sfPathV W hW c₀ (i - 1) (by omega)) :=
    (sfPathGraph_adj_iff _ _).mpr (Or.inr (by simp only [sfPathV_idx]; omega))
  have hhasL_noball : sfHasActiveNumNoBall (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi))
      ((c₀ + (i : ZMod 3)) + Dir.left.toZMod3) :=
    (sfHasActiveNumNoBall_iff _ _ _ _ _).mpr
      ⟨sfPathV W hW c₀ (i - 1) (by omega), hadjL, dL, by rw [hL, zmod3_cast_pred c₀ hipos]⟩
  have hhasL : sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi))
      ((c₀ + (i : ZMod 3)) + Dir.left.toZMod3) :=
    (sfHasActiveNum_iff _ _ _ _ _).mpr
      ⟨sfPathV W hW c₀ (i - 1) (by omega), hadjL, dL, false, by rw [hL, zmod3_cast_pred c₀ hipos]⟩
  have hnot_e1 : ¬ (c₀ + (i : ZMod 3) = 0 ∧
      ¬ sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi)) 2) := by
    rintro ⟨h0, hno2⟩; apply hno2
    have h2 : (c₀ + (i : ZMod 3)) + Dir.left.toZMod3 = 2 := by rw [h0]; decide
    rwa [← h2]
  simp only [hnb_bot, hnb_box, hnb_chk, true_and, hnot_e1, hhasL, hhasL_noball, not_true_eq_false,
    ↓reduceIte]

/-- Active right-throw step on `sfPathGraph`. -/
private theorem sfPathGraph_active_throw_right (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t i : ℕ) (hi : i < W.length) (hiR : i + 1 < W.length)
    (hi_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) .right true)
    (hL_act : ∀ hL : 0 < i, ∃ dL sL,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i - 1) (by omega))
        = .active (c₀ + ((i - 1 : ℕ) : ZMod 3)) dL sL)
    (hR_st : ∃ dR, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
        (sfPathV W hW c₀ (i + 1) hiR) = .active (c₀ + ((i + 1 : ℕ) : ZMod 3)) dR false) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (t + 1) (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) .right false := by
  obtain ⟨dR, hR⟩ := hR_st
  obtain ⟨hnb_bot, hnb_box, hnb_chk⟩ := sfPathGraph_nb_active repaired W hW c₀ t i hi
    hL_act (fun _ ↦ ⟨dR, false, hR⟩)
  rw [syncRun_succ, hi_st, sfMachine_delta_active]
  have hadjR : (sfPathGraph.{u} W hW c₀).graph.Adj (sfPathV W hW c₀ i hi)
      (sfPathV W hW c₀ (i + 1) hiR) :=
    (sfPathGraph_adj_iff _ _).mpr (Or.inl rfl)
  have hhasR_noball : sfHasActiveNumNoBall (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi))
      ((c₀ + (i : ZMod 3)) + Dir.right.toZMod3) :=
    (sfHasActiveNumNoBall_iff _ _ _ _ _).mpr
      ⟨sfPathV W hW c₀ (i + 1) hiR, hadjR, dR, by rw [hR, zmod3_cast_succ c₀ i]⟩
  have hhasR : sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi))
      ((c₀ + (i : ZMod 3)) + Dir.right.toZMod3) :=
    (sfHasActiveNum_iff _ _ _ _ _).mpr
      ⟨sfPathV W hW c₀ (i + 1) hiR, hadjR, dR, false, by rw [hR, zmod3_cast_succ c₀ i]⟩
  have hnot_e1 : ¬ (c₀ + (i : ZMod 3) = 0 ∧ Dir.right = .left ∧
      ¬ sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi)) 2) := by
    rintro ⟨_, h, _⟩; cases h
  simp only [hnb_bot, hnb_box, hnb_chk, hnot_e1, hhasR, hhasR_noball, not_true_eq_false,
    ↓reduceIte]

/-- Active catch step on `sfPathGraph`. -/
private theorem sfPathGraph_active_catch (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t i : ℕ) (hi : i < W.length) (d : Dir)
    (hi_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) d false)
    (hL_act : ∀ hL : 0 < i, ∃ dL sL,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i - 1) (by omega))
        = .active (c₀ + ((i - 1 : ℕ) : ZMod 3)) dL sL)
    (hR_act : ∀ hR : i + 1 < W.length, ∃ dR sR,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i + 1) hR)
        = .active (c₀ + ((i + 1 : ℕ) : ZMod 3)) dR sR)
    (hthrow : match d with
      | .left => ∃ hL : 0 < i, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (i - 1) (by omega)) = .active (c₀ + ((i - 1 : ℕ) : ZMod 3)) .right true
      | .right => ∃ hR : i + 1 < W.length, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (i + 1) hR) = .active (c₀ + ((i + 1 : ℕ) : ZMod 3)) .left true) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (t + 1) (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) d.neg true := by
  obtain ⟨hnb_bot, hnb_box, hnb_chk⟩ := sfPathGraph_nb_active repaired W hW c₀ t i hi hL_act hR_act
  rw [syncRun_succ, hi_st, sfMachine_delta_active]
  have hcatch : 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi)
      (.active ((c₀ + (i : ZMod 3)) + d.toZMod3) d.neg true)).val := by
    rw [nbhdCount_pos_iff]
    cases d with
    | left =>
      obtain ⟨hL, hLst⟩ := hthrow
      refine ⟨sfPathV W hW c₀ (i - 1) (by omega),
        (sfPathGraph_adj_iff _ _).mpr (Or.inr (by simp only [sfPathV_idx]; omega)), ?_⟩
      rw [hLst, zmod3_cast_pred c₀ hL]; rfl
    | right =>
      obtain ⟨hR, hRst⟩ := hthrow
      refine ⟨sfPathV W hW c₀ (i + 1) hR, (sfPathGraph_adj_iff _ _).mpr (Or.inl rfl), ?_⟩
      rw [hRst, zmod3_cast_succ c₀ i]; rfl
  simp only [hnb_bot, hnb_box, hnb_chk, hcatch, Bool.false_eq_true, ↓reduceIte]

/-- Active idle step on `sfPathGraph`. -/
private theorem sfPathGraph_active_idle (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t i : ℕ) (hi : i < W.length) (d : Dir)
    (hi_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) d false)
    (hL_safe : ∀ hL : 0 < i, ∃ dL sL,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i - 1) (by omega))
        = .active (c₀ + ((i - 1 : ℕ) : ZMod 3)) dL sL ∧ ¬ (dL = .right ∧ sL = true))
    (hR_safe : ∀ hR : i + 1 < W.length, ∃ dR sR,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (i + 1) hR)
        = .active (c₀ + ((i + 1 : ℕ) : ZMod 3)) dR sR ∧ ¬ (dR = .left ∧ sR = true)) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (t + 1) (sfPathV W hW c₀ i hi) =
      .active (c₀ + (i : ZMod 3)) d false := by
  obtain ⟨hnb_bot, hnb_box, hnb_chk⟩ := sfPathGraph_nb_active repaired W hW c₀ t i hi
    (fun hL ↦ let ⟨dL, sL, h, _⟩ := hL_safe hL; ⟨dL, sL, h⟩)
    (fun hR ↦ let ⟨dR, sR, h, _⟩ := hR_safe hR; ⟨dR, sR, h⟩)
  rw [syncRun_succ, hi_st, sfMachine_delta_active]
  have hno_in : ∀ d0 : Dir, ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi)
      (.active ((c₀ + (i : ZMod 3)) + d0.toZMod3) d0.neg true)).val := by
    intro d0 h
    obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
    rw [sfPathGraph_adj_iff, sfPathV_idx] at ha
    rcases ha with h1 | h1
    · have hR : i + 1 < W.length := by have := (sfPathIdx w).isLt; omega
      obtain ⟨dR, sR, hRst, hRno⟩ := hR_safe hR
      have hw_eq : w = sfPathV W hW c₀ (i + 1) hR := sfPathV_ext h1.symm
      rw [hw_eq, hRst] at hw
      obtain ⟨hnum, hdir, hball⟩ := SFState.active.inj hw
      rw [zmod3_cast_succ c₀ i] at hnum
      cases d0 with
      | left => exact zmod3_add_neg_dir_ne_add_dir .left (c₀ + (i : ZMod 3)) hnum
      | right => exact hRno ⟨hdir, hball⟩
    · have hL : 0 < i := by omega
      obtain ⟨dL, sL, hLst, hLno⟩ := hL_safe hL
      have hw_eq : w = sfPathV W hW c₀ (i - 1) (by omega) :=
        sfPathV_ext (by rw [sfPathV_idx]; omega)
      rw [hw_eq, hLst] at hw
      obtain ⟨hnum, hdir, hball⟩ := SFState.active.inj hw
      rw [zmod3_cast_pred c₀ hL] at hnum
      cases d0 with
      | left => exact hLno ⟨hdir, hball⟩
      | right => exact zmod3_add_neg_dir_ne_add_dir .right (c₀ + (i : ZMod 3)) hnum
  have hno_catch := hno_in d
  have hno_hit : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW c₀)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t) (sfPathV W hW c₀ i hi)
      (.active ((c₀ + (i : ZMod 3)) - d.toZMod3) d true)).val := by
    rw [zmod3_sub_dir_eq_add_neg]
    have h := hno_in d.neg
    rwa [Dir.neg_neg] at h
  simp only [hnb_bot, hnb_box, hnb_chk, hno_catch, hno_hit, Bool.false_eq_true, ↓reduceIte]

/-! ### Single-Ball March Steps on a Slice -/

/-- One step of a single ball marching left on slice `[a .. a + L)` from `p ≥ 1` to `p - 1`. -/
private theorem sfPathGraph_march_left_step (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t a L p : ℕ) (haL : a + L ≤ W.length)
    (hp1 : 1 ≤ p) (hpL : p < L)
    (hprev : ∀ u (hu : u < L),
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (a + u) (by omega))
        = if u < p then .active (c₀ + ((a + u : ℕ) : ZMod 3)) .right false
          else if u = p then .active (c₀ + ((a + u : ℕ) : ZMod 3)) .left true
          else .active (c₀ + ((a + u : ℕ) : ZMod 3)) .left false)
    (hL : ∀ hpos : 0 < a, ∃ d s,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (a - 1) (by omega))
        = .active (c₀ + ((a - 1 : ℕ) : ZMod 3)) d s ∧ ¬ (d = .right ∧ s = true))
    (hR : ∀ hlt : a + L < W.length, ∃ d s,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (a + L) hlt)
        = .active (c₀ + ((a + L : ℕ) : ZMod 3)) d s ∧ ¬ (d = .left ∧ s = true))
    (j : ℕ) (hj : j < L) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (t + 1)
      (sfPathV W hW c₀ (a + j) (by omega)) =
      if j < p - 1 then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right false
      else if j = p - 1 then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left true
      else .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left false := by
  by_cases h1 : j < p - 1
  · have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
        (sfPathV W hW c₀ (a + j) (by omega)) =
        .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right false := by
      simpa only [show j < p by omega, ↓reduceIte] using hprev j hj
    have hnext := sfPathGraph_active_idle repaired W hW c₀ t (a + j) (by omega) .right hj_st
      (fun hpos ↦ by
        by_cases hj0 : j = 0
        · subst hj0; simpa only [Nat.add_zero] using hL (by omega)
        · have hidx : a + j - 1 = a + (j - 1) := by omega
          refine ⟨.right, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
          simpa only [hidx, show j - 1 < p by omega, ↓reduceIte] using hprev (j - 1) (by omega))
      (fun _ ↦ by
        have hidx : a + j + 1 = a + (j + 1) := by omega
        refine ⟨.right, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
        simpa only [hidx, show j + 1 < p by omega, ↓reduceIte] using hprev (j + 1) (by omega))
    simpa only [h1, ↓reduceIte] using hnext
  · by_cases h2 : j = p - 1
    · subst h2
      have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + (p - 1)) (by omega)) =
          .active (c₀ + ((a + (p - 1) : ℕ) : ZMod 3)) .right false := by
        simpa only [show p - 1 < p by omega, ↓reduceIte] using hprev (p - 1) (by omega)
      have hR_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + (p - 1) + 1) (by omega)) =
          .active (c₀ + ((a + (p - 1) + 1 : ℕ) : ZMod 3)) .left true := by
        have hidx : a + (p - 1) + 1 = a + p := by omega
        simpa only [hidx, lt_irrefl, ↓reduceIte] using hprev p hpL
      have hnext := sfPathGraph_active_catch repaired W hW c₀ t (a + (p - 1)) (by omega) .right
        hj_st
        (fun hpos ↦ by
          by_cases hj0 : p - 1 = 0
          · have hidx : a + (p - 1) - 1 = a - 1 := by omega
            obtain ⟨d, s, hst, _⟩ := hL (by omega)
            exact ⟨d, s, by simpa only [hidx] using hst⟩
          · have hidx : a + (p - 1) - 1 = a + (p - 2) := by omega
            exact ⟨.right, false, by
              simpa only [hidx, show p - 2 < p by omega, ↓reduceIte] using
                hprev (p - 2) (by omega)⟩)
        (fun _ ↦ ⟨.left, true, hR_st⟩) ⟨by omega, hR_st⟩
      simpa only [lt_irrefl, eq_self_iff_true, Dir.neg_right, ↓reduceIte] using hnext
    · by_cases h3 : j = p
      · rcases h3 with rfl
        have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
            (sfPathV W hW c₀ (a + j) (by omega)) =
            .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left true := by
          simpa only [lt_irrefl, ↓reduceIte] using hprev j hpL
        have hL_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
            (sfPathV W hW c₀ (a + j - 1) (by omega)) =
            .active (c₀ + ((a + j - 1 : ℕ) : ZMod 3)) .right false := by
          have hidx : a + j - 1 = a + (j - 1) := by omega
          simpa only [hidx, show j - 1 < j by omega, ↓reduceIte] using hprev (j - 1) (by omega)
        have hnext := sfPathGraph_active_throw_left repaired W hW c₀ t (a + j) (by omega)
          (by omega) hj_st ⟨.right, hL_st⟩
          (fun hRt ↦ by
            by_cases hlt : j + 1 < L
            · have hidx : a + j + 1 = a + (j + 1) := by omega
              exact ⟨.left, false, by
                simpa only [hidx, show ¬ j + 1 < j by omega, show j + 1 ≠ j by omega,
                  ↓reduceIte] using hprev (j + 1) hlt⟩
            · have hidx : a + j + 1 = a + L := by omega
              obtain ⟨d, s, hst, _⟩ := hR (by omega)
              exact ⟨d, s, by simpa only [hidx] using hst⟩)
        simpa only [h1, h2, ↓reduceIte] using hnext
      · have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
            (sfPathV W hW c₀ (a + j) (by omega)) =
            .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left false := by
          simpa only [show ¬ j < p by omega, h3, ↓reduceIte] using hprev j hj
        have hnext := sfPathGraph_active_idle repaired W hW c₀ t (a + j) (by omega) .left hj_st
          (fun _ ↦ by
            have hidx : a + j - 1 = a + (j - 1) := by omega
            have hpr := hprev (j - 1) (by omega)
            by_cases hje : j - 1 = p
            · refine ⟨.left, true, ?_, fun h ↦ Dir.noConfusion h.1⟩
              simpa only [hidx, hje, lt_irrefl, ↓reduceIte] using hpr
            · refine ⟨.left, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
              simpa only [hidx, show ¬ j - 1 < p by omega, hje, ↓reduceIte] using hpr)
          (fun hRt ↦ by
            by_cases hlt : j + 1 < L
            · have hidx : a + j + 1 = a + (j + 1) := by omega
              refine ⟨.left, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
              simpa only [hidx, show ¬ j + 1 < p by omega, show j + 1 ≠ p by omega,
                ↓reduceIte] using hprev (j + 1) hlt
            · have hidx : a + j + 1 = a + L := by omega
              obtain ⟨d, s, hst, hno⟩ := hR (by omega)
              exact ⟨d, s, by simpa only [hidx] using hst, hno⟩)
        simpa only [h1, h2, ↓reduceIte] using hnext

/-- One step of a single ball marching right on slice `[a .. a + L)` from `p` to `p + 1 < L`. -/
private theorem sfPathGraph_march_right_step (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (t a L p : ℕ) (haL : a + L ≤ W.length)
    (hpL : p + 1 < L)
    (hprev : ∀ u (hu : u < L),
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (a + u) (by omega))
        = if u < p then .active (c₀ + ((a + u : ℕ) : ZMod 3)) .right false
          else if u = p then .active (c₀ + ((a + u : ℕ) : ZMod 3)) .right true
          else .active (c₀ + ((a + u : ℕ) : ZMod 3)) .left false)
    (hL : ∀ hpos : 0 < a, ∃ d s,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (a - 1) (by omega))
        = .active (c₀ + ((a - 1 : ℕ) : ZMod 3)) d s ∧ ¬ (d = .right ∧ s = true))
    (hR : ∀ hlt : a + L < W.length, ∃ d s,
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t (sfPathV W hW c₀ (a + L) hlt)
        = .active (c₀ + ((a + L : ℕ) : ZMod 3)) d s ∧ ¬ (d = .left ∧ s = true))
    (j : ℕ) (hj : j < L) :
    syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (t + 1)
      (sfPathV W hW c₀ (a + j) (by omega)) =
      if j < p + 1 then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right false
      else if j = p + 1 then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right true
      else .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left false := by
  by_cases h1 : j < p
  · have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
        (sfPathV W hW c₀ (a + j) (by omega)) =
        .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right false := by
      simpa only [h1, ↓reduceIte] using hprev j hj
    have hnext := sfPathGraph_active_idle repaired W hW c₀ t (a + j) (by omega) .right hj_st
      (fun hpos ↦ by
        by_cases hj0 : j = 0
        · subst hj0; simpa only [Nat.add_zero] using hL (by omega)
        · have hidx : a + j - 1 = a + (j - 1) := by omega
          refine ⟨.right, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
          simpa only [hidx, show j - 1 < p by omega, ↓reduceIte] using hprev (j - 1) (by omega))
      (fun _ ↦ by
        have hidx : a + j + 1 = a + (j + 1) := by omega
        have hpr := hprev (j + 1) (by omega)
        by_cases hje : j + 1 < p
        · refine ⟨.right, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
          simpa only [hidx, hje, ↓reduceIte] using hpr
        · have hjeq : j + 1 = p := by omega
          refine ⟨.right, true, ?_, fun h ↦ Dir.noConfusion h.1⟩
          simpa only [hidx, hjeq, lt_irrefl, ↓reduceIte] using hpr)
    simpa only [show j < p + 1 by omega, ↓reduceIte] using hnext
  · by_cases h2 : j = p
    · rcases h2 with rfl
      have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + j) (by omega)) =
          .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right true := by
        simpa only [lt_irrefl, ↓reduceIte] using hprev j (by omega)
      have hR_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + j + 1) (by omega)) =
          .active (c₀ + ((a + j + 1 : ℕ) : ZMod 3)) .left false := by
        have hidx : a + j + 1 = a + (j + 1) := by omega
        simpa only [hidx, show ¬ j + 1 < j by omega, show j + 1 ≠ j by omega,
          ↓reduceIte] using hprev (j + 1) hpL
      have hnext := sfPathGraph_active_throw_right repaired W hW c₀ t (a + j) (by omega)
        (by omega) hj_st
        (fun hpos ↦ by
          by_cases hp0 : j = 0
          · subst hp0; obtain ⟨d, s, hst, _⟩ := hL (by omega)
            exact ⟨d, s, by simpa only [Nat.add_zero] using hst⟩
          · have hidx : a + j - 1 = a + (j - 1) := by omega
            exact ⟨.right, false, by
              simpa only [hidx, show j - 1 < j by omega, ↓reduceIte] using
                hprev (j - 1) (by omega)⟩)
        ⟨.left, hR_st⟩
      simpa only [show j < j + 1 by omega, ↓reduceIte] using hnext
    · by_cases h3 : j = p + 1
      · subst h3
        have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
            (sfPathV W hW c₀ (a + (p + 1)) (by omega)) =
            .active (c₀ + ((a + (p + 1) : ℕ) : ZMod 3)) .left false := by
          simpa only [show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega,
            ↓reduceIte] using hprev (p + 1) hpL
        have hL_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
            (sfPathV W hW c₀ (a + (p + 1) - 1) (by omega)) =
            .active (c₀ + ((a + (p + 1) - 1 : ℕ) : ZMod 3)) .right true := by
          have hidx : a + (p + 1) - 1 = a + p := by omega
          simpa only [hidx, lt_irrefl, ↓reduceIte] using hprev p (by omega)
        have hnext := sfPathGraph_active_catch repaired W hW c₀ t (a + (p + 1)) (by omega) .left
          hj_st (fun _ ↦ ⟨.right, true, hL_st⟩)
          (fun hRt ↦ by
            by_cases hlt : p + 2 < L
            · have hidx : a + (p + 1) + 1 = a + (p + 2) := by omega
              exact ⟨.left, false, by
                simpa only [hidx, show ¬ p + 2 < p by omega, show p + 2 ≠ p by omega,
                  ↓reduceIte] using hprev (p + 2) hlt⟩
            · have hidx : a + (p + 1) + 1 = a + L := by omega
              obtain ⟨d, s, hst, _⟩ := hR (by omega)
              exact ⟨d, s, by simpa only [hidx] using hst⟩)
          ⟨by omega, hL_st⟩
        simpa only [lt_irrefl, eq_self_iff_true, Dir.neg_left, ↓reduceIte] using hnext
      · have hj_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
            (sfPathV W hW c₀ (a + j) (by omega)) =
            .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left false := by
          simpa only [h1, h2, ↓reduceIte] using hprev j hj
        have hnext := sfPathGraph_active_idle repaired W hW c₀ t (a + j) (by omega) .left hj_st
          (fun _ ↦ by
            have hidx : a + j - 1 = a + (j - 1) := by omega
            refine ⟨.left, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
            simpa only [hidx, show ¬ j - 1 < p by omega, show j - 1 ≠ p by omega,
              ↓reduceIte] using hprev (j - 1) (by omega))
          (fun hRt ↦ by
            by_cases hlt : j + 1 < L
            · have hidx : a + j + 1 = a + (j + 1) := by omega
              refine ⟨.left, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
              simpa only [hidx, show ¬ j + 1 < p by omega, show j + 1 ≠ p by omega,
                ↓reduceIte] using hprev (j + 1) hlt
            · have hidx : a + j + 1 = a + L := by omega
              obtain ⟨d, s, hst, hno⟩ := hR (by omega)
              exact ⟨d, s, by simpa only [hidx] using hst, hno⟩)
        simpa only [show ¬ j < p + 1 by omega, h3, ↓reduceIte] using hnext

/-! ### Harmonious Slice Induction Theorem -/

/-- Horizon-parametrized slice invariant for harmonious words inside an arbitrary odd-length
alternating-ball path graph. -/
private theorem sfPathGraph_harmonious_slice (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (c₀ : ZMod 3) (hodd : W.length % 2 = 1)
    (hpar : ∀ i (hi : i < W.length), (W[i]).2 = decide (i % 2 = 0))
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ (isRight : Bool) (a T : ℕ) (ha : a + (2 ^ n - 1) ≤ W.length)
      (_hT1 : 1 ≤ T) (_hTk : T ≤ 2 ^ n - 1)
      (_hslice : ∀ j (hj : j < 2 ^ n - 1),
        W[a + j]'(by omega) =
          (lrSelect isRight n)[j]'(by rw [lrSelect_length isRight n hn]; exact hj))
      (_hL_safe : ∀ hpos : 0 < a, ∀ t, 1 ≤ t → t < T →
        ∃ d s, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a - 1) (by omega)) = .active (c₀ + ((a - 1 : ℕ) : ZMod 3)) d s ∧
          ¬ (d = .right ∧ s = true))
      (_hR_safe : ∀ hlt : a + (2 ^ n - 1) < W.length, ∀ t, 1 ≤ t → t < T →
        ∃ d s, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + (2 ^ n - 1)) hlt) =
            .active (c₀ + ((a + (2 ^ n - 1) : ℕ) : ZMod 3)) d s ∧ ¬ (d = .left ∧ s = true)),
      (∀ t, 1 ≤ t → t ≤ T → ∀ j (hj : j < 2 ^ n - 1),
        ∃ d s, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + j) (by omega)) = .active (c₀ + ((a + j : ℕ) : ZMod 3)) d s) ∧
      (∀ t, 1 ≤ t → t ≤ T → t < 2 ^ n - 1 →
        (∃ d s, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ a (by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
            simp only [pow_one] at this; omega)) =
            .active (c₀ + (a : ZMod 3)) d s ∧ ¬ (d = .left ∧ s = true)) ∧
        (∃ d s, syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) t
          (sfPathV W hW c₀ (a + (2 ^ n - 1) - 1) (by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
            simp only [pow_one] at this; omega)) =
            .active (c₀ + ((a + (2 ^ n - 1) - 1 : ℕ) : ZMod 3)) d s ∧
            ¬ (d = .right ∧ s = true))) ∧
      (T = 2 ^ n - 1 → ∀ j (hj : j < 2 ^ n - 1),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (2 ^ n - 1)
          (sfPathV W hW c₀ (a + j) (by omega)) =
          if isRight then
            .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right (decide (j = 2 ^ n - 2))
          else
            .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left (decide (j = 0))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro isRight a T ha hT1 hTk hslice _ _
    have hT_eq : T = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro t ht1 htT j hj
      have ht_eq : t = 1 := by omega
      rw [ht_eq, sfPathGraph_step1 repaired W hW c₀ hodd hpar]; exact ⟨_, _, rfl⟩
    · intro t ht1 _ hlt; omega
    · intro _ j hj
      have hj0 : j = 0 := by omega
      subst hj0
      have hst := sfPathGraph_step1 repaired W hW c₀ hodd hpar (a + 0) (by omega)
      have hsl := hslice 0 (by omega)
      change syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) 1
        (sfPathV W hW c₀ (a + 0) (by omega)) = _
      rw [hst]
      cases isRight <;> simp only [lrSelect, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      · simp only [lWord_one, List.getElem_singleton] at hsl; rw [hsl]; rfl
      · simp only [rWord_one, List.getElem_singleton] at hsl; rw [hsl]; rfl
  | succ k hk ih =>
    intro isRight a T ha hT1 hTk hslice hL_safe hR_safe
    set m : ℕ := 2 ^ k - 1
    have hm_pos : 1 ≤ m := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk; simp only [pow_one] at this; omega
    have hm2 : 2 ^ (k + 1) - 1 = 2 * m + 1 := by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
    have hlen_r : (rWord k).length = m := rWord_length k hk
    have hlen_l : (lWord k).length = m := lWord_length k hk
    let d_mid : Dir := if isRight then .left else .right
    have hslice_eq : ∀ j (hj : j < 2 * m + 1),
        W[a + j]'(by omega) = (rWord k ++ [(d_mid, false)] ++ lWord k)[j]'(by
          simp only [List.length_append, List.length_singleton, hlen_r, hlen_l]; omega) := by
      intro j hj
      have h := hslice j (by omega)
      cases isRight with
      | false =>
        simp only [lrSelect, Bool.false_eq_true, ↓reduceIte] at h
        simpa only [lWord_succ k hk, d_mid, Bool.false_eq_true, ↓reduceIte] using h
      | true =>
        simp only [lrSelect, ↓reduceIte] at h
        simpa only [rWord_succ k hk, d_mid, ↓reduceIte] using h
    have hsliceL : ∀ j (hj : j < m), W[a + j]'(by omega) =
        (lrSelect true k)[j]'(by rw [lrSelect_length true k hk]; exact hj) := by
      intro j hj; have h := hslice_eq j (by omega)
      have h1 : j < (rWord k).length := by omega
      have h2 : j < (rWord k ++ [(d_mid, false)]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [List.getElem_append_left h2, List.getElem_append_left h1] at h
      simpa only [lrSelect, ↓reduceIte] using h
    have hsliceMid : W[a + m]'(by omega) = (d_mid, false) := by
      have h := hslice_eq m (by omega)
      have h1 : m < (rWord k ++ [(d_mid, false)]).length := by
        simp only [List.length_append, List.length_singleton, hlen_r]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right (by omega)] at h
      have hsub : m - (rWord k).length = 0 := by omega
      simpa only [hsub, List.getElem_singleton] using h
    have hsliceR : ∀ j (hj : j < m),
        W[(a + m + 1) + j]'(by omega) =
          (lrSelect false k)[j]'(by rw [lrSelect_length false k hk]; exact hj) := by
      intro j hj
      have h := hslice_eq (m + 1 + j) (by omega)
      have hge : (rWord k ++ [(d_mid, false)]).length ≤ m + 1 + j := by
        simp only [List.length_append, List.length_singleton, hlen_r]; omega
      rw [List.getElem_append_right hge] at h
      have hsub : m + 1 + j - (rWord k ++ [(d_mid, false)]).length = j := by
        simp only [List.length_append, List.length_singleton, hlen_r]; omega
      have hidx : a + (m + 1 + j) = (a + m + 1) + j := by omega
      simpa only [hidx, hsub, lrSelect, Bool.false_eq_true, ↓reduceIte] using h
    -- Phase 1: `mid = a + m` stays `(d_mid, false)` throughout `1 ≤ s ≤ min T m`.
    have hmid_stay : ∀ S, 1 ≤ S → S ≤ T → S ≤ m →
        ∀ s, 1 ≤ s → s ≤ S →
          syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) s
            (sfPathV W hW c₀ (a + m) (by omega)) =
            .active (c₀ + ((a + m : ℕ) : ZMod 3)) d_mid false := by
      intro S hS1
      induction S, hS1 using Nat.le_induction with
      | base =>
        intro _ _ s hs1 hsle
        have hs_eq : s = 1 := by omega
        rw [hs_eq, sfPathGraph_step1 repaired W hW c₀ hodd hpar, hsliceMid]
      | succ S hS1 ihS =>
        intro hST hSm s hs1 hsle
        by_cases hs_old : s ≤ S
        · exact ihS (by omega) (by omega) s hs1 hs_old
        · have hs_eq : s = S + 1 := by omega
          rw [hs_eq]
          have hIH_L := ih true a S (by omega) hS1 (by omega) hsliceL
            (fun hpos t ht1 htS ↦ hL_safe hpos t ht1 (by omega))
            (fun _ t ht1 htS ↦ ⟨d_mid, false, ihS (by omega) (by omega) t ht1 (by omega),
              fun h ↦ Bool.noConfusion h.2⟩)
          have hIH_R := ih false (a + m + 1) S (by omega) hS1 (by omega) hsliceR
            (fun _ t ht1 htS ↦ by
              have hidx : a + m + 1 - 1 = a + m := by omega
              refine ⟨d_mid, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
              simpa only [hidx] using ihS (by omega) (by omega) t ht1 (by omega))
            (fun hlt t ht1 htS ↦ by
              have hidx : (a + m + 1) + (2 ^ k - 1) = a + (2 ^ (k + 1) - 1) := by omega
              obtain ⟨d, sb, hst, hnoL⟩ := hR_safe (by omega) t ht1 (by omega)
              exact ⟨d, sb, by simpa only [hidx] using hst, hnoL⟩)
          refine sfPathGraph_active_idle repaired W hW c₀ S (a + m) (by omega) d_mid
            (ihS (by omega) (by omega) S hS1 (le_refl S))
            (fun _ ↦ (hIH_L.2.1 S hS1 (le_refl S) (by omega)).2)
            (fun _ ↦ (hIH_R.2.1 S hS1 (le_refl S) (by omega)).1)
    set T₁ : ℕ := min T m
    have hT₁_ge1 : 1 ≤ T₁ := le_min hT1 hm_pos
    have hT₁_leT : T₁ ≤ T := Nat.min_le_left T m
    have hT₁_lem : T₁ ≤ m := Nat.min_le_right T m
    have hIH_L := ih true a T₁ (by omega) hT₁_ge1 hT₁_lem hsliceL
      (fun hpos t ht1 htT ↦ hL_safe hpos t ht1 (by omega))
      (fun _ t ht1 htT ↦ ⟨d_mid, false, hmid_stay T₁ hT₁_ge1 hT₁_leT hT₁_lem t ht1 (by omega),
        fun h ↦ Bool.noConfusion h.2⟩)
    have hIH_R := ih false (a + m + 1) T₁ (by omega) hT₁_ge1 hT₁_lem hsliceR
      (fun _ t ht1 htT ↦ by
        have hidx : a + m + 1 - 1 = a + m := by omega
        refine ⟨d_mid, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
        simpa only [hidx] using hmid_stay T₁ hT₁_ge1 hT₁_leT hT₁_lem t ht1 (by omega))
      (fun hlt t ht1 htT ↦ by
        have hidx : (a + m + 1) + (2 ^ k - 1) = a + (2 ^ (k + 1) - 1) := by omega
        obtain ⟨d, sb, hst, hnoL⟩ := hR_safe (by omega) t ht1 (by omega)
        exact ⟨d, sb, by simpa only [hidx] using hst, hnoL⟩)
    have hstate_m : m ≤ T → ∀ j (hj : j < 2 * m + 1),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) m
          (sfPathV W hW c₀ (a + j) (by omega)) =
          if j < m then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right (decide (j = m - 1))
          else if j = m then .active (c₀ + ((a + j : ℕ) : ZMod 3)) d_mid false
          else .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left (decide (j = m + 1)) := by
      intro hmT j hj
      have hT₁_eq : T₁ = m := Nat.min_eq_right hmT
      by_cases hjm : j < m
      · have h := hIH_L.2.2 hT₁_eq j hjm
        have hm2' : 2 ^ k - 2 = m - 1 := by omega
        simp only [hjm, ↓reduceIte] at h ⊢; simpa only [hm2'] using h
      · by_cases hjeq : j = m
        · subst hjeq; simp only [lt_irrefl, ↓reduceIte]
          exact hmid_stay m hm_pos hmT (le_refl m) m hm_pos (le_refl m)
        · have h := hIH_R.2.2 hT₁_eq (j - (m + 1)) (by omega)
          have hidx : (a + m + 1) + (j - (m + 1)) = a + j := by omega
          have hjgt : m + 1 ≤ j := by omega
          have hdec : decide (j - (m + 1) = 0) = decide (j = m + 1) := by
            congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hjm, hjeq] at h ⊢
          simpa only [hidx, hdec] using h
    -- Phase 2 & 3: Merge at `m → m + 1`, then single-ball march for `r ≤ m`.
    have hmarch : ∀ r, r ≤ m → m + 1 + r ≤ T → ∀ j (hj : j < 2 * m + 1),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (m + 1 + r)
          (sfPathV W hW c₀ (a + j) (by omega)) =
          if isRight then
            if j < m + r then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right false
            else if j = m + r then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right true
            else .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left false
          else
            if j < m - r then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .right false
            else if j = m - r then .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left true
            else .active (c₀ + ((a + j : ℕ) : ZMod 3)) .left false := by
      intro r
      induction r with
      | zero =>
        intro _ hm1T j hj
        rw [Nat.add_zero]
        have hat_m := hstate_m (by omega)
        have hact_m : ∀ u (hu : u < 2 * m + 1), ∃ d s,
            syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) m
              (sfPathV W hW c₀ (a + u) (by omega)) = .active (c₀ + ((a + u : ℕ) : ZMod 3)) d s := by
          intro u hu; rw [hat_m u hu]; split_ifs <;> exact ⟨_, _, rfl⟩
        by_cases hjlt : j < m - 1
        · have hnext := sfPathGraph_active_idle repaired W hW c₀ m (a + j) (by omega) .right
            (by simpa only [show j < m by omega, show j ≠ m - 1 by omega, decide_false,
              ↓reduceIte] using hat_m j hj)
            (fun hL ↦ by
              by_cases hj0 : j = 0
              · subst hj0; simpa only [Nat.add_zero] using hL_safe (by omega) m hm_pos (by omega)
              · refine ⟨.right, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
                simpa only [show a + j - 1 = a + (j - 1) by omega, show j - 1 < m by omega,
                  show j - 1 ≠ m - 1 by omega, decide_false, ↓reduceIte] using
                  hat_m (j - 1) (by omega))
            (fun _ ↦ ⟨.right, decide (j + 1 = m - 1),
              by simpa only [show a + j + 1 = a + (j + 1) by omega, show j + 1 < m by omega,
                ↓reduceIte] using hat_m (j + 1) (by omega), fun h ↦ Dir.noConfusion h.1⟩)
          rw [hnext]; cases isRight <;> simp only [Nat.add_zero, Nat.sub_zero,
            Bool.false_eq_true, show j < m by omega, ↓reduceIte]
        · by_cases hjm1 : j = m - 1
          · have hnext := sfPathGraph_active_throw_right repaired W hW c₀ m (a + j) (by omega)
              (by omega)
              (by simpa only [hjm1, show m - 1 < m by omega, decide_true, ↓reduceIte] using
                hat_m j hj)
              (fun hL ↦ by
                by_cases hj0 : j = 0
                · subst hj0; obtain ⟨d, s, hst, _⟩ := hL_safe (by omega) m hm_pos (by omega)
                  exact ⟨d, s, by simpa only [Nat.add_zero] using hst⟩
                · obtain ⟨d, s, hst⟩ := hact_m (j - 1) (by omega)
                  exact ⟨d, s, by simpa only [show a + j - 1 = a + (j - 1) by omega] using hst⟩)
              ⟨d_mid, (by
                simpa only [show a + j + 1 = a + m by omega, lt_irrefl, ↓reduceIte] using
                  hat_m m (by omega))⟩
            rw [hnext]; cases isRight <;>
              simp only [Nat.add_zero, Nat.sub_zero, Bool.false_eq_true,
                show j < m by omega, ↓reduceIte]
          · by_cases hjm : j = m
            · subst hjm
              have hL_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) m
                  (sfPathV W hW c₀ (a + m - 1) (by omega)) =
                  .active (c₀ + ((a + m - 1 : ℕ) : ZMod 3)) .right true := by
                simpa only [show a + m - 1 = a + (m - 1) by omega, show m - 1 < m by omega,
                  decide_true, ↓reduceIte] using hat_m (m - 1) (by omega)
              have hR_st : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) m
                  (sfPathV W hW c₀ (a + m + 1) (by omega)) =
                  .active (c₀ + ((a + m + 1 : ℕ) : ZMod 3)) .left true := by
                simpa only [show a + m + 1 = a + (m + 1) by omega, show ¬ m + 1 < m by omega,
                  show m + 1 ≠ m by omega, decide_true, ↓reduceIte] using hat_m (m + 1) (by omega)
              have hnext := sfPathGraph_active_catch repaired W hW c₀ m (a + m) (by omega) d_mid
                (by simpa only [lt_irrefl, ↓reduceIte] using hat_m m (by omega))
                (fun _ ↦ ⟨.right, true, hL_st⟩) (fun _ ↦ ⟨.left, true, hR_st⟩)
                (by cases isRight with
                    | false => exact ⟨by omega, hR_st⟩
                    | true => exact ⟨by omega, hL_st⟩)
              rw [hnext]; cases isRight <;>
                simp only [Nat.add_zero, Nat.sub_zero, lt_irrefl, Bool.false_eq_true, ↓reduceIte,
                  d_mid, Dir.neg_right, Dir.neg_left]
            · by_cases hjm1' : j = m + 1
              · have hnext := sfPathGraph_active_throw_left repaired W hW c₀ m (a + j) (by omega)
                  (by omega)
                  (by simpa only [hjm1', show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega,
                    decide_true, ↓reduceIte] using hat_m j hj)
                  ⟨d_mid, (by
                    simpa only [show a + j - 1 = a + m by omega, lt_irrefl, ↓reduceIte] using
                      hat_m m (by omega))⟩
                  (fun hR ↦ by
                    by_cases hlast : j + 1 < 2 * m + 1
                    · obtain ⟨d, s, hst⟩ := hact_m (j + 1) hlast
                      exact ⟨d, s, by simpa only [show a + j + 1 = a + (j + 1) by omega] using hst⟩
                    · obtain ⟨d, s, hst, _⟩ := hR_safe (by omega) m hm_pos (by omega)
                      exact ⟨d, s, by
                        simpa only [show a + j + 1 = a + (2 ^ (k + 1) - 1) by omega] using hst⟩)
                rw [hnext]; cases isRight <;>
                  simp only [Nat.add_zero, Nat.sub_zero, Bool.false_eq_true,
                    show ¬ j < m by omega, hjm, ↓reduceIte]
              · have hnext := sfPathGraph_active_idle repaired W hW c₀ m (a + j) (by omega) .left
                  (by simpa only [show ¬ j < m by omega, hjm, hjm1', decide_false,
                    ↓reduceIte] using hat_m j hj)
                  (fun _ ↦ ⟨.left, decide (j - 1 = m + 1),
                    (by
                      simpa only [show a + j - 1 = a + (j - 1) by omega, show ¬ j - 1 < m by omega,
                        show j - 1 ≠ m by omega, ↓reduceIte] using hat_m (j - 1) (by omega)),
                    fun h ↦ Dir.noConfusion h.1⟩)
                  (fun hR ↦ by
                    by_cases hlast : j + 1 < 2 * m + 1
                    · refine ⟨.left, false, ?_, fun h ↦ Bool.noConfusion h.2⟩
                      simpa only [show a + j + 1 = a + (j + 1) by omega, show ¬ j + 1 < m by omega,
                        show j + 1 ≠ m by omega, show j + 1 ≠ m + 1 by omega, decide_false,
                        ↓reduceIte] using hat_m (j + 1) hlast
                    · obtain ⟨d, s, hst, hnoL⟩ := hR_safe (by omega) m hm_pos (by omega)
                      exact ⟨d, s, by
                        simpa only [show a + j + 1 = a + (2 ^ (k + 1) - 1) by omega] using hst,
                        hnoL⟩)
                rw [hnext]; cases isRight <;>
                  simp only [Nat.add_zero, Nat.sub_zero, Bool.false_eq_true,
                    show ¬ j < m by omega, hjm, ↓reduceIte]
      | succ r ihr =>
        intro hrm hT_le j hj
        have hprev := ihr (by omega) (by omega)
        have hR' : ∀ hlt : a + (2 * m + 1) < W.length, ∃ d s,
            syncRun (sfMachine repaired) (sfPathGraph.{u} W hW c₀) (m + 1 + r)
              (sfPathV W hW c₀ (a + (2 * m + 1)) hlt) =
              .active (c₀ + ((a + (2 * m + 1) : ℕ) : ZMod 3)) d s ∧ ¬ (d = .left ∧ s = true) := by
          intro hlt
          have hidx : a + (2 * m + 1) = a + (2 ^ (k + 1) - 1) := by omega
          obtain ⟨d, s, hst, hno⟩ := hR_safe (by omega) (m + 1 + r) (by omega) (by omega)
          exact ⟨d, s, by simpa only [hidx] using hst, hno⟩
        rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega]
        cases isRight with
        | false =>
          have h := sfPathGraph_march_left_step repaired W hW c₀ (m + 1 + r) a (2 * m + 1) (m - r)
            (by omega) (by omega) (by omega)
            (fun u hu ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using hprev u hu)
            (fun hpos ↦ hL_safe hpos (m + 1 + r) (by omega) (by omega)) hR' j hj
          simpa only [Bool.false_eq_true, ↓reduceIte, show m - r - 1 = m - (r + 1) by omega] using h
        | true =>
          have h := sfPathGraph_march_right_step repaired W hW c₀ (m + 1 + r) a (2 * m + 1) (m + r)
            (by omega) (by omega)
            (fun u hu ↦ by simpa only [↓reduceIte] using hprev u hu)
            (fun hpos ↦ hL_safe hpos (m + 1 + r) (by omega) (by omega)) hR' j hj
          simpa only [↓reduceIte, show m + r + 1 = m + (r + 1) by omega] using h
    refine ⟨?_, ?_, ?_⟩
    · intro t ht1 htT j hj
      by_cases htm : t ≤ m
      · by_cases hjm : j < m
        · exact hIH_L.1 t ht1 (le_min htT htm) j hjm
        · by_cases hjeq : j = m
          · subst hjeq
            exact ⟨d_mid, false, hmid_stay T₁ hT₁_ge1 hT₁_leT hT₁_lem t ht1 (le_min htT htm)⟩
          · obtain ⟨d, s, hst⟩ := hIH_R.1 t ht1 (le_min htT htm) (j - (m + 1)) (by omega)
            exact ⟨d, s, by
              simpa only [show (a + m + 1) + (j - (m + 1)) = a + j by omega] using hst⟩
      · have h := hmarch (t - (m + 1)) (by omega) (by omega) j (by omega)
        rw [show m + 1 + (t - (m + 1)) = t by omega] at h; rw [h]; split_ifs <;> exact ⟨_, _, rfl⟩
    · intro t ht1 htT htlt
      by_cases htm : t < m
      · refine ⟨(hIH_L.2.1 t ht1 (le_min htT (by omega)) htm).1, ?_⟩
        obtain ⟨d, s, hst, hnoR⟩ := (hIH_R.2.1 t ht1 (le_min htT (by omega)) htm).2
        have hidx : (a + m + 1) + (2 ^ k - 1) - 1 = a + (2 ^ (k + 1) - 1) - 1 := by omega
        exact ⟨d, s, by simpa only [hidx] using hst, hnoR⟩
      · have hidxL : a + 0 = a := by omega
        have hidxR : a + 2 * m = a + (2 ^ (k + 1) - 1) - 1 := by omega
        by_cases ht_eq : t = m
        · subst ht_eq
          refine ⟨⟨.right, decide (0 = m - 1), ?_, fun h ↦ Dir.noConfusion h.1⟩,
            ⟨.left, decide (2 * m = m + 1), ?_, fun h ↦ Dir.noConfusion h.1⟩⟩
          · simpa only [hidxL, show 0 < m by omega, ↓reduceIte] using hstate_m htT 0 (by omega)
          · simpa only [hidxR, show ¬ 2 * m < m by omega, show 2 * m ≠ m by omega, ↓reduceIte]
              using hstate_m htT (2 * m) (by omega)
        · have h0 := hmarch (t - (m + 1)) (by omega) (by omega) 0 (by omega)
          have hlast := hmarch (t - (m + 1)) (by omega) (by omega) (2 * m) (by omega)
          rw [show m + 1 + (t - (m + 1)) = t by omega] at h0 hlast
          cases isRight with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, show 0 < m - (t - (m + 1)) by omega] at h0
            simp only [Bool.false_eq_true, ↓reduceIte, show ¬ 2 * m < m - (t - (m + 1)) by omega,
              show 2 * m ≠ m - (t - (m + 1)) by omega] at hlast
            exact ⟨⟨.right, false, by simpa only [hidxL] using h0, fun h ↦ Bool.noConfusion h.2⟩,
              ⟨.left, false, by simpa only [hidxR] using hlast, fun h ↦ Bool.noConfusion h.2⟩⟩
          | true =>
            simp only [↓reduceIte, show 0 < m + (t - (m + 1)) by omega] at h0
            simp only [↓reduceIte, show ¬ 2 * m < m + (t - (m + 1)) by omega,
              show 2 * m ≠ m + (t - (m + 1)) by omega] at hlast
            exact ⟨⟨.right, false, by simpa only [hidxL] using h0, fun h ↦ Bool.noConfusion h.2⟩,
              ⟨.left, false, by simpa only [hidxR] using hlast, fun h ↦ Bool.noConfusion h.2⟩⟩
    · intro hTeq j hj
      have h := hmarch m (le_refl m) (by omega) j (by omega)
      rw [show m + 1 + m = 2 ^ (k + 1) - 1 by omega] at h; rw [h]
      cases isRight with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.not_lt_zero]
        by_cases hj0 : j = 0 <;> simp only [hj0, decide_true, decide_false, ↓reduceIte]
      | true =>
        simp only [↓reduceIte, show 2 ^ (k + 1) - 2 = m + m by omega]
        by_cases hjlt : j < m + m
        · simp only [hjlt, show j ≠ m + m by omega, decide_false, ↓reduceIte]
        · have hjeq : j = m + m := by omega
          subst hjeq; simp only [lt_irrefl, decide_true, ↓reduceIte]

/-! ### `.box` / `.check` Acceptance Wave on `sfPathGraph` -/

/-- Once vertex `0` is `.box` and all `j > 0` are `.active (j : ZMod 3) .left false` on
`sfPathGraph W hW 0`, the run propagates `.box` forward and `.check` backward and accepts. -/
private theorem sfPathGraph_box_wave_accept (repaired : Bool) (W : List (Dir × Bool))
    (hW : 0 < W.length) (t₀ : ℕ)
    (ht₀ : ∀ j (hj : j < W.length),
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t₀ (sfPathV W hW 0 j hj) =
        if j = 0 then .box else .active (j : ZMod 3) .left false) :
    IsAcceptingRun (sfMachine repaired)
      (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0)) := by
  set K := W.length
  by_cases hK1 : K = 1
  · have hchk : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + 1)
        (sfPathV W hW 0 0 hW) = .check := by
      rw [syncRun_succ, ht₀ 0 hW]; simp only [↓reduceIte, sfMachine_delta_box]
      have hno_nb : ∀ q : SFState, (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t₀)
          (sfPathV W hW 0 0 hW) q).val = 0 := by
        intro q; rw [nbhdCount_eq_zero_iff]; intro w ha _
        rw [sfPathGraph_adj_iff, sfPathV_idx] at ha; have := (sfPathIdx w).isLt; omega
      have hnb_bot : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t₀)
          (sfPathV W hW 0 0 hW) SFState.bot).val := by rw [hno_nb]; omega
      have hcond : 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t₀)
          (sfPathV W hW 0 0 hW) SFState.check).val ∨
          ∀ r : SFState, (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
            (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t₀)
            (sfPathV W hW 0 0 hW) r).val = 0 := Or.inr hno_nb
      simp only [hnb_bot, hcond, ↓reduceIte]
    rw [isAcceptingRun_iff]
    refine ⟨t₀ + 1, fun i hi v ↦ ?_⟩
    have hv0 : v = sfPathV W hW 0 0 hW := sfPathV_ext (by have := (sfPathIdx v).isLt; omega)
    rw [hv0, sfMachine_mem_accept_iff]
    exact sfMachine_check_stay repaired (sfPathGraph.{u} W hW 0) hchk i hi
  · have hhas_nb : ∀ j (hj : j < W.length),
        ∃ w : (sfPathGraph.{u} W hW 0).V,
          (sfPathGraph.{u} W hW 0).graph.Adj (sfPathV W hW 0 j hj) w := by
      intro j hj
      by_cases hj0 : j = 0
      · exact ⟨sfPathV W hW 0 1 (by omega),
          (sfPathGraph_adj_iff _ _).mpr (Or.inl (by simp only [sfPathV_idx]; omega))⟩
      · exact ⟨sfPathV W hW 0 (j - 1) (by omega),
          (sfPathGraph_adj_iff _ _).mpr (Or.inr (by simp only [sfPathV_idx]; omega))⟩
    have hbox_stay : ∀ t (j : ℕ) (hj : j < W.length),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t (sfPathV W hW 0 j hj) = .box →
        (∀ w : (sfPathGraph.{u} W hW 0).V,
          syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t w ≠ .bot ∧
          ((sfPathGraph.{u} W hW 0).graph.Adj (sfPathV W hW 0 j hj) w →
            syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t w ≠ .check)) →
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t + 1)
          (sfPathV W hW 0 j hj) = .box := by
      intro t j hj hbox hno
      rw [syncRun_succ, hbox, sfMachine_delta_box]
      have hnb_bot : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t)
          (sfPathV W hW 0 j hj) SFState.bot).val := by
        intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h; exact (hno w).1 hw
      have hnb_chk : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t)
          (sfPathV W hW 0 j hj) SFState.check).val := by
        intro h; obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h; exact (hno w).2 ha hw
      have hne0 : ¬ ∀ q : SFState, (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t)
          (sfPathV W hW 0 j hj) q).val = 0 := by
        intro hall; obtain ⟨w, haw⟩ := hhas_nb j hj
        have hp := (nbhdCount_pos_iff (sfMachine repaired) (sfPathGraph.{u} W hW 0)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t) (sfPathV W hW 0 j hj)
          (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t w)).mpr ⟨w, haw, rfl⟩
        have := hall (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t w); omega
      simp only [hnb_bot, hnb_chk, hne0, or_self, ↓reduceIte]
    have hbox_wave : ∀ r, r + 1 < K → ∀ j (hj : j < W.length),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r) (sfPathV W hW 0 j hj) =
          if j ≤ r then .box else .active (j : ZMod 3) .left false := by
      intro r
      induction r with
      | zero =>
        intro _ j hj; rw [Nat.add_zero, ht₀ j hj]
        by_cases hj0 : j = 0
        · simp only [hj0, le_refl, ↓reduceIte]
        · simp only [hj0, show ¬ j ≤ 0 by omega, ↓reduceIte]
      | succ r ihr =>
        intro hr j hj
        have hpr := ihr (by omega)
        rw [show t₀ + (r + 1) = (t₀ + r) + 1 by omega]
        have hno_bc : ∀ w : (sfPathGraph.{u} W hW 0).V,
            syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r) w ≠ .bot ∧
            syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r) w ≠ .check := by
          intro w; rw [← sfPathV_eta w, hpr (sfPathIdx w).val (sfPathIdx w).isLt]
          split_ifs <;> exact ⟨by simp, by simp⟩
        by_cases hjr : j ≤ r
        · rw [hbox_stay (t₀ + r) j hj (by simpa only [hjr, ↓reduceIte] using hpr j hj)
            (fun w ↦ ⟨(hno_bc w).1, fun _ ↦ (hno_bc w).2⟩)]
          simp only [show j ≤ r + 1 by omega, ↓reduceIte]
        · by_cases hjeq : j = r + 1
          · rcases hjeq with rfl
            rw [syncRun_succ, hpr (r + 1) hj]
            simp only [hjr, le_refl, ↓reduceIte, sfMachine_delta_active]
            have hnb_bot : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
                (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r))
                (sfPathV W hW 0 (r + 1) hj) SFState.bot).val := by
              intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
              exact (hno_bc w).1 hw
            have hnb_box : 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
                (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r))
                (sfPathV W hW 0 (r + 1) hj) SFState.box).val :=
              (nbhdCount_pos_iff _ _ _ _ _).mpr ⟨sfPathV W hW 0 r (by omega),
                (sfPathGraph_adj_iff _ _).mpr (Or.inr rfl),
                by simpa only [le_refl, ↓reduceIte] using hpr r (by omega)⟩
            have hhas_next : sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
                (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r))
                (sfPathV W hW 0 (r + 1) hj)) (((r + 1 : ℕ) : ZMod 3) + 1) := by
              rw [sfHasActiveNum_iff]
              refine ⟨sfPathV W hW 0 (r + 2) (by omega),
                (sfPathGraph_adj_iff _ _).mpr (Or.inl rfl), .left, false, ?_⟩
              rw [hpr (r + 2) (by omega)]; simp only [show ¬ r + 2 ≤ r by omega, ↓reduceIte]
              congr 1; rw [show r + 2 = (r + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
            simp only [hnb_bot, hnb_box, hhas_next, ↓reduceIte]
          · have hst : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + r)
                (sfPathV W hW 0 j hj) = .active ((0 : ZMod 3) + (j : ZMod 3)) .left false := by
              rw [zero_add, hpr j hj]; simp only [hjr, ↓reduceIte]
            have hnext := sfPathGraph_active_idle repaired W hW 0 (t₀ + r) j hj .left hst
              (fun _ ↦ ⟨.left, false,
                by rw [zero_add, hpr (j - 1) (by omega)]
                   simp only [show ¬ j - 1 ≤ r by omega, ↓reduceIte],
                fun h ↦ Bool.noConfusion h.2⟩)
              (fun hR ↦ ⟨.left, false,
                by rw [zero_add, hpr (j + 1) hR]
                   simp only [show ¬ j + 1 ≤ r by omega, ↓reduceIte],
                fun h ↦ Bool.noConfusion h.2⟩)
            simpa only [zero_add, show ¬ j ≤ r + 1 by omega, ↓reduceIte] using hnext
    set t₁ : ℕ := t₀ + (K - 2) + 1
    have ht₁ : ∀ j (hj : j < W.length),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) t₁ (sfPathV W hW 0 j hj) =
          if j < K - 1 then .box else .check := by
      intro j hj
      have hpen := hbox_wave (K - 2) (by omega)
      have hno_bc : ∀ w : (sfPathGraph.{u} W hW 0).V,
          syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + (K - 2)) w ≠ .bot ∧
          syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + (K - 2)) w ≠ .check := by
        intro w; rw [← sfPathV_eta w, hpen (sfPathIdx w).val (sfPathIdx w).isLt]
        split_ifs <;> exact ⟨by simp, by simp⟩
      by_cases hlt : j < K - 1
      · rw [hbox_stay (t₀ + (K - 2)) j hj
          (by simpa only [show j ≤ K - 2 by omega, ↓reduceIte] using hpen j hj)
          (fun w ↦ ⟨(hno_bc w).1, fun _ ↦ (hno_bc w).2⟩)]
        simp only [hlt, ↓reduceIte]
      · rw [syncRun_succ, hpen j hj]
        simp only [show ¬ j ≤ K - 2 by omega, hlt, ↓reduceIte, sfMachine_delta_active]
        have hnb_bot : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
            (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + (K - 2)))
            (sfPathV W hW 0 j hj) SFState.bot).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h; exact (hno_bc w).1 hw
        have hnb_box : 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
            (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + (K - 2)))
            (sfPathV W hW 0 j hj) SFState.box).val :=
          (nbhdCount_pos_iff _ _ _ _ _).mpr ⟨sfPathV W hW 0 (K - 2) (by omega),
            (sfPathGraph_adj_iff _ _).mpr (Or.inr (by simp only [sfPathV_idx]; omega)),
            by simpa only [le_refl, ↓reduceIte] using hpen (K - 2) (by omega)⟩
        have hnonext : ¬ sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
            (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₀ + (K - 2)))
            (sfPathV W hW 0 j hj)) ((j : ZMod 3) + 1) := by
          rw [sfHasActiveNum_iff]
          rintro ⟨w, ha, _, _, hw⟩
          rw [sfPathGraph_adj_iff, sfPathV_idx] at ha
          have hw_le : (sfPathIdx w).val ≤ K - 2 := by
            have := (sfPathIdx w).isLt; rcases ha with h1 | h1 <;> omega
          rw [← sfPathV_eta w, hpen (sfPathIdx w).val (sfPathIdx w).isLt] at hw
          simp only [hw_le, ↓reduceIte] at hw; cases hw
        simp only [hnb_bot, hnb_box, hnonext, ↓reduceIte]
    have hchk_wave : ∀ r, r < K → ∀ j (hj : j < W.length),
        syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₁ + r) (sfPathV W hW 0 j hj) =
          if K - 1 - r ≤ j then .check else .box := by
      intro r
      induction r with
      | zero =>
        intro _ j hj; rw [Nat.add_zero, ht₁ j hj]
        by_cases hlt : j < K - 1
        · simp only [hlt, show ¬ K - 1 - 0 ≤ j by omega, ↓reduceIte]
        · simp only [hlt, show K - 1 - 0 ≤ j by omega, ↓reduceIte]
      | succ r ihr =>
        intro hr j hj
        have hpr := ihr (by omega)
        rw [show t₁ + (r + 1) = (t₁ + r) + 1 by omega]
        by_cases hge : K - 1 - r ≤ j
        · have hchk : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₁ + r)
              (sfPathV W hW 0 j hj) = .check := by
            simpa only [hge, ↓reduceIte] using hpr j hj
          rw [sfMachine_check_stay repaired (sfPathGraph.{u} W hW 0) hchk _ (by omega)]
          simp only [show K - 1 - (r + 1) ≤ j by omega, ↓reduceIte]
        · by_cases hjeq : j = K - 1 - (r + 1)
          · rw [syncRun_succ, hpr j hj]; simp only [hge, ↓reduceIte, sfMachine_delta_box]
            have hnb_bot : ¬ 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
                (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₁ + r))
                (sfPathV W hW 0 j hj) SFState.bot).val := by
              intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
              rw [← sfPathV_eta w, hpr (sfPathIdx w).val (sfPathIdx w).isLt] at hw
              split_ifs at hw
            have hnb_chk : 0 < (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
                (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) (t₁ + r))
                (sfPathV W hW 0 j hj) SFState.check).val :=
              (nbhdCount_pos_iff _ _ _ _ _).mpr ⟨sfPathV W hW 0 (j + 1) (by omega),
                (sfPathGraph_adj_iff _ _).mpr (Or.inl rfl),
                by simpa only [show K - 1 - r ≤ j + 1 by omega, ↓reduceIte] using
                  hpr (j + 1) (by omega)⟩
            simp only [hnb_bot, hnb_chk, true_or, show K - 1 - (r + 1) ≤ j by omega, ↓reduceIte]
          · rw [hbox_stay (t₁ + r) j hj (by simpa only [hge, ↓reduceIte] using hpr j hj)]
            · simp only [show ¬ K - 1 - (r + 1) ≤ j by omega, ↓reduceIte]
            · intro w
              refine ⟨?_, ?_⟩
              · rw [← sfPathV_eta w, hpr (sfPathIdx w).val (sfPathIdx w).isLt]
                split_ifs <;> simp
              · intro ha
                rw [sfPathGraph_adj_iff, sfPathV_idx] at ha
                rw [← sfPathV_eta w, hpr (sfPathIdx w).val (sfPathIdx w).isLt]
                have hlt : ¬ K - 1 - r ≤ (sfPathIdx w).val := by rcases ha with h1 | h1 <;> omega
                simp only [hlt, ↓reduceIte]; simp
    rw [isAcceptingRun_iff]
    refine ⟨t₁ + (K - 1), fun i hi v ↦ ?_⟩
    have hv_chk : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0)
        (t₁ + (K - 1)) v = .check := by
      rw [← sfPathV_eta v, hchk_wave (K - 1) (by omega) (sfPathIdx v).val (sfPathIdx v).isLt]
      simp only [show K - 1 - (K - 1) = 0 by omega, Nat.zero_le, ↓reduceIte]
    rw [sfMachine_mem_accept_iff]
    exact sfMachine_check_stay repaired (sfPathGraph.{u} W hW 0) hv_chk i hi

/-! ### `lem:sf_existence` (`main.tex:664-667`) -/

/-- **Lemma `lem:sf_existence`** (`main.tex:664-667`): for every `n ≥ 1`, the unique synchronous
run of `sfMachine repaired` on the harmonious SFNLG `L_n` (`harmoniousGraphLift n hn`) is
accepting. This holds for both the repaired machine (`snowballMachine`, `repaired = true`) and
the literal `main.tex` machine (`snowballMachineRaw`, `repaired = false`). -/
theorem lem_sf_existence (repaired : Bool) (n : ℕ) (hn : 1 ≤ n) :
    IsAcceptingRun (sfMachine repaired)
      (syncRun (sfMachine repaired) (harmoniousGraphLift.{u} n hn)) := by
  let W := lWord n
  have hlen : W.length = 2 ^ n - 1 := lWord_length n hn
  have hpow : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hn; simp only [pow_one] at this; omega
  have hW : 0 < W.length := by omega
  have hodd : W.length % 2 = 1 := by
    have heven : 2 ^ n % 2 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.pow_succ]; omega
    omega
  have hpar : ∀ i (hi : i < W.length), (W[i]).2 = decide (i % 2 = 0) :=
    (lrWord_ball_parity n hn).1
  change IsAcceptingRun (sfMachine repaired)
    (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0))
  set K : ℕ := 2 ^ n - 1
  have hslice := (sfPathGraph_harmonious_slice repaired W hW 0 hodd hpar n hn false 0 K
    (by omega) (by omega) (le_refl K)
    (fun j hj ↦ by simp only [Nat.zero_add, lrSelect, Bool.false_eq_true, ↓reduceIte]; rfl)
    (fun hpos ↦ by omega) (fun hlt ↦ by omega)).2.2 rfl
  have hat_K : ∀ j (hj : j < W.length),
      syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) K (sfPathV W hW 0 j hj) =
        .active (j : ZMod 3) .left (decide (j = 0)) := by
    intro j hj
    simpa only [Nat.zero_add, zero_add, Bool.false_eq_true, ↓reduceIte] using hslice j (by omega)
  refine sfPathGraph_box_wave_accept repaired W hW (K + 1) (fun j hj ↦ ?_)
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨hnb_bot, hnb_box, hnb_chk⟩ := sfPathGraph_nb_active repaired W hW 0 K 0 hj
      (fun h ↦ by omega)
      (fun hR ↦ ⟨.left, decide (1 = 0),
        by simpa only [Nat.zero_add, zero_add] using hat_K 1 hR⟩)
    rw [syncRun_succ, hat_K 0 hj, sfMachine_delta_active]
    have hno2 : ¬ sfHasActiveNum (nbhdCount (sfMachine repaired) (sfPathGraph.{u} W hW 0)
        (syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) K) (sfPathV W hW 0 0 hj)) 2 := by
      rw [sfHasActiveNum_iff]
      rintro ⟨w, ha, _, _, hw⟩
      rw [← sfPathV_eta w, hat_K (sfPathIdx w).val (sfPathIdx w).isLt] at hw
      rw [sfPathGraph_adj_iff, sfPathV_idx] at ha
      have hw1 : (sfPathIdx w).val = 1 := by rcases ha with h1 | h1 <;> omega
      have hnum := (SFState.active.inj hw).1
      rw [hw1] at hnum; exact absurd hnum (by decide)
    simp only [Nat.cast_zero, decide_true, hnb_bot, hnb_box, hnb_chk, hno2,
      not_false_eq_true, and_self, ↓reduceIte]
  · have hst : syncRun (sfMachine repaired) (sfPathGraph.{u} W hW 0) K (sfPathV W hW 0 j hj) =
        .active ((0 : ZMod 3) + (j : ZMod 3)) .left false := by
      rw [zero_add, hat_K j hj]; simp only [hj0, decide_false]
    have hnext := sfPathGraph_active_idle repaired W hW 0 K j hj .left hst
      (fun _ ↦ ⟨.left, decide (j - 1 = 0),
        by rw [zero_add]; exact hat_K (j - 1) (by omega), fun h ↦ Dir.noConfusion h.1⟩)
      (fun hR ↦ ⟨.left, false,
        by rw [zero_add, hat_K (j + 1) hR]; simp only [show j + 1 ≠ 0 by omega, decide_false],
        fun h ↦ Bool.noConfusion h.2⟩)
    simpa only [zero_add, hj0, ↓reduceIte] using hnext

/-- Every harmonious SFNLG `L_n` (`n ≥ 1`) belongs to `snowballAut.language`. -/
theorem harmoniousGraphLift_mem_snowballAut (n : ℕ) (hn : 1 ≤ n) :
    harmoniousGraphLift.{u} n hn ∈ snowballAut.{u}.language := by
  rw [snowballAut_mem_language_iff]
  exact lem_sf_existence.{u} true n hn

end

end Papers.arxiv_2504_07339
