module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.toc_v021a009.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refutation of the Literal Two-Gate Bound in Lemma 3.7

This module proves under standard Lean axioms that the literal two-gate formulation of Lemma 3.7
in Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing,
Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`) does not hold with linear size `O(n)`:
any binary semigroup program answering every range of length `≥ Nat.log 2 n` in at most **two**
additional binary gates (even over the commutative idempotent semigroup `(Finset ℕ, ∪)`, without
regularity) requires size `Ω(n log log n)` along `n = 2 ^ (2 ^ K)`
(`three_set_cover_tower_lower`, `not_exists_linear_two_gate_long_range_circuit`).

The sharp **three-gate** repair is proved in `Papers.«toc-v021a009».LongRange`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## Part 1: Refutation of the Literal Two-Gate Lemma 3.7 -/

/-- A range `q` is computable from the wires of a binary program `p` using at most two additional
binary gates if appending 0, 1, or 2 binary `mul` gates to `p` yields a wire evaluating to
`q.eval x` over every semigroup `S`. -/
@[expose] def ComputableInTwoExtraGates {n s : ℕ}
    (p : Program semigroupBinarySig n s) (q : Range n) : Prop :=
  (∃ w : Wire n s, ∀ (S : Type) [Semigroup S] (x : Fin n → S),
    p.trace (binSemigroupInterp S) x w = q.eval x) ∨
  (∃ l₁ : Line semigroupBinarySig n s, ∃ w : Wire n (s + 1),
    ∀ (S : Type) [Semigroup S] (x : Fin n → S),
      (p.gate l₁).trace (binSemigroupInterp S) x w = q.eval x) ∨
  (∃ l₁ : Line semigroupBinarySig n s, ∃ l₂ : Line semigroupBinarySig n (s + 1),
    ∃ w : Wire n (s + 2), ∀ (S : Type) [Semigroup S] (x : Fin n → S),
      ((p.gate l₁).gate l₂).trace (binSemigroupInterp S) x w = q.eval x)

/-- A family `F` of finite sets of naturals 3-covers all contiguous ranges of length `≥ b` inside
`[lo, lo + len)` if every `[l, r] ⊆ [lo, lo + len)` with `r - l + 1 ≥ b` is a union of three sets
from `F`. -/
def ThreeCoversLongRanges (F : Finset (Finset ℕ)) (lo len b : ℕ) : Prop :=
  ∀ l r : ℕ, lo ≤ l → l ≤ r → r < lo + len → b ≤ r - l + 1 →
    ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ∪ B ∪ C = Finset.Icc l r

@[instance_reducible]
private def unionSemigroup : Semigroup (Finset ℕ) where
  mul := (· ∪ ·)
  mul_assoc := Finset.union_assoc

private theorem finset_union_eval_range {n : ℕ} (q : Range n) :
    @Range.eval (Finset ℕ) unionSemigroup _ (fun j : Fin n ↦ ({j.val} : Finset ℕ)) q =
      Finset.Icc q.left.val q.right.val := by
  let _ : Semigroup (Finset ℕ) := unionSemigroup
  change q.eval (fun j : Fin n ↦ ({j.val} : Finset ℕ)) = Finset.Icc q.left.val q.right.val
  rw [Range.eval_eq, Range.word_eq, lift_freeSemigroupOfList]
  have hlist : ∀ (l : List (Fin n)) (hl : l ≠ []),
      listProd (l.map fun j : Fin n ↦ ({j.val} : Finset ℕ)) (by simpa using hl) =
        l.toFinset.image Fin.val := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil =>
        change listProd [{a.val}] _ = _
        rw [listProd_singleton]
        ext k; simp
      | cons b t' =>
        change listProd ({a.val} :: {b.val} :: t'.map fun j : Fin n ↦ ({j.val} : Finset ℕ)) _ = _
        rw [listProd_cons_cons]
        have hih := ih (List.cons_ne_nil b t')
        change ({a.val} : Finset ℕ) ∪
          listProd ((b :: t').map fun j : Fin n ↦ ({j.val} : Finset ℕ)) _ = _
        rw [hih]
        ext k
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, List.mem_toFinset,
          List.mem_cons]
        constructor
        · rintro (rfl | ⟨c, hc, rfl⟩)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨c, Or.inr hc, rfl⟩
        · rintro ⟨c, rfl | hc, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c, hc, rfl⟩
  rw [hlist q.toList q.toList_ne_nil]
  ext k
  simp only [Finset.mem_image, List.mem_toFinset, Range.mem_toList, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hkn : k < n := lt_of_le_of_lt h2 q.right.isLt
    exact ⟨⟨k, hkn⟩, ⟨h1, h2⟩, rfl⟩

private theorem computableInTwoExtraGates_implies_threeCovers {n s b : ℕ}
    (p : Program semigroupBinarySig n s)
    (hcov : ∀ q : Range n, b ≤ q.length → ComputableInTwoExtraGates p q) :
    ∃ F : Finset (Finset ℕ), F.card ≤ n + s ∧ ThreeCoversLongRanges F 0 n b := by
  classical
  let _ : Semigroup (Finset ℕ) := unionSemigroup
  let x : Fin n → Finset ℕ := fun j ↦ {j.val}
  let val : Wire n s → Finset ℕ := fun w ↦ p.trace (binSemigroupInterp (Finset ℕ)) x w
  let F : Finset (Finset ℕ) :=
    (Finset.univ.image fun j : Fin n ↦ val (.input j)) ∪
    (Finset.univ.image fun g : Fin s ↦ val (.gate g))
  have hval_mem : ∀ w : Wire n s, val w ∈ F := by
    intro w
    cases w with
    | input j => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    | gate g => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))
  have hcard : F.card ≤ n + s := by
    calc
      F.card ≤ (Finset.univ.image fun j : Fin n ↦ val (.input j)).card +
               (Finset.univ.image fun g : Fin s ↦ val (.gate g)).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin s)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = n + s := by simp
  refine ⟨F, hcard, fun l r _ hlr hrn hlen ↦ ?_⟩
  let q : Range n := ⟨⟨l, by omega⟩, ⟨r, by omega⟩, hlr⟩
  have hqlen : b ≤ q.length := by rw [Range.length_eq]; exact hlen
  have hqeval : q.eval x = Finset.Icc l r := finset_union_eval_range q
  have htrace1 : ∀ (l₁ : Line semigroupBinarySig n s) (w : Wire n (s + 1)),
      ∃ A ∈ F, ∃ B ∈ F, (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x w = A ∪ B := by
    intro l₁ w
    cases w with
    | input j =>
      refine ⟨val (.input j), hval_mem _, val (.input j), hval_mem _, ?_⟩
      change ({j.val} : Finset ℕ) = _
      simp [val, x]
    | gate g =>
      refine Fin.lastCases ?_ ?_ g
      · rw [Program.trace_gate_last]
        cases l₁ with
        | mk op ws =>
          cases op
          exact ⟨val (ws 0), hval_mem _, val (ws 1), hval_mem _, rfl⟩
      · intro g'
        have hcs := Program.trace_gate_castSucc p l₁ (binSemigroupInterp (Finset ℕ)) x (.gate g')
        refine ⟨val (.gate g'), hval_mem _, val (.gate g'), hval_mem _, ?_⟩
        change (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x (Wire.gate g').castSucc = _
        rw [hcs, Finset.union_idempotent]
  rcases hcov q hqlen with ⟨w, hw⟩ | ⟨l₁, w, hw⟩ | ⟨l₁, l₂, w, hw⟩
  · refine ⟨val w, hval_mem w, val w, hval_mem w, val w, hval_mem w, ?_⟩
    rw [Finset.union_idempotent, Finset.union_idempotent, ← hqeval]
    exact hw (Finset ℕ) x
  · obtain ⟨A, hA, B, hB, heq⟩ := htrace1 l₁ w
    refine ⟨A, hA, B, hB, B, hB, ?_⟩
    rw [Finset.union_assoc, Finset.union_idempotent, ← heq, ← hqeval]
    exact hw (Finset ℕ) x
  · have htr2 : ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F,
        ((p.gate l₁).gate l₂).trace (binSemigroupInterp (Finset ℕ)) x w = A ∪ B ∪ C := by
      cases w with
      | input j =>
        refine ⟨val (.input j), hval_mem _, val (.input j), hval_mem _, val (.input j), hval_mem _,
          ?_⟩
        simp [val, x]
      | gate g =>
        refine Fin.lastCases ?_ ?_ g
        · rw [Program.trace_gate_last]
          cases l₂ with
          | mk op ws =>
            cases op
            have hcase : ∀ u : Wire n (s + 1),
                (∃ A ∈ F, (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x u = A) ∨
                (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x u =
                  (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x (.gate (Fin.last s)) := by
              intro u
              cases u with
              | input j => exact Or.inl ⟨val (.input j), hval_mem _, rfl⟩
              | gate g' =>
                refine Fin.lastCases (Or.inr rfl) (fun g'' ↦ ?_) g'
                exact Or.inl ⟨val (.gate g''), hval_mem _,
                  Program.trace_gate_castSucc p l₁ (binSemigroupInterp (Finset ℕ)) x (.gate g'')⟩
            obtain ⟨X, hX, Y, hY, hlast⟩ := htrace1 l₁ (.gate (Fin.last s))
            have hmuleq :
                binSemigroupInterp (Finset ℕ) SemigroupBinOp.mul
                  (fun a ↦ (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x (ws a)) =
                (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x (ws 0) ∪
                  (p.gate l₁).trace (binSemigroupInterp (Finset ℕ)) x (ws 1) := rfl
            rcases hcase (ws 0) with ⟨A, hA, h0⟩ | h0 <;>
            rcases hcase (ws 1) with ⟨B, hB, h1⟩ | h1
            · refine ⟨A, hA, B, hB, B, hB, ?_⟩
              rw [hmuleq, h0, h1, Finset.union_assoc, Finset.union_idempotent]
            · refine ⟨A, hA, X, hX, Y, hY, ?_⟩
              rw [hmuleq, h0, h1, hlast, Finset.union_assoc]
            · refine ⟨X, hX, Y, hY, B, hB, ?_⟩
              rw [hmuleq, h0, h1, hlast]
            · refine ⟨X, hX, Y, hY, Y, hY, ?_⟩
              rw [hmuleq, h0, h1, hlast, Finset.union_idempotent, Finset.union_assoc,
                Finset.union_idempotent]
        · intro g'
          have hcs := Program.trace_gate_castSucc (p.gate l₁) l₂
            (binSemigroupInterp (Finset ℕ)) x (.gate g')
          obtain ⟨A, hA, B, hB, heq⟩ := htrace1 l₁ (.gate g')
          refine ⟨A, hA, B, hB, B, hB, ?_⟩
          change ((p.gate l₁).gate l₂).trace (binSemigroupInterp (Finset ℕ)) x
            (Wire.gate g').castSucc = _
          rw [hcs, heq, Finset.union_assoc, Finset.union_idempotent]
    obtain ⟨A, hA, B, hB, C, hC, heq⟩ := htr2
    exact ⟨A, hA, B, hB, C, hC, heq.symm.trans ((hw (Finset ℕ) x).trans hqeval)⟩

/-- Within-block restriction of a 3-covering family `F` to block `[lo + i*L, lo + (i+1)*L)`. -/
private theorem three_cover_within_block {F : Finset (Finset ℕ)} {lo t L b : ℕ}
    (hcov : ThreeCoversLongRanges F lo (t * L) b) (i : Fin t) :
    let blk (k : Fin t) : Finset ℕ := Finset.Ico (lo + k.val * L) (lo + (k.val + 1) * L)
    ThreeCoversLongRanges (F.filter fun S ↦ S.Nonempty ∧ S ⊆ blk i) (lo + i.val * L) L b := by
  classical
  intro blk l r hl hlr hr hlen
  have hlt_tot : r < lo + t * L := by
    have hmul : (i.val + 1) * L ≤ t * L := Nat.mul_le_mul_right L i.isLt
    have hadd : lo + i.val * L + L = lo + (i.val + 1) * L := by ring
    omega
  obtain ⟨A, hA, B, hB, C, hC, hunion⟩ := hcov l r (by omega) hlr hlt_tot hlen
  have hsub_icc : Finset.Icc l r ⊆ blk i := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [blk, Finset.mem_Ico]
    have hadd : lo + (i.val + 1) * L = lo + i.val * L + L := by ring
    omega
  have hAsub_icc : A ⊆ Finset.Icc l r :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans (by rw [hunion]))
  have hBsub_icc : B ⊆ Finset.Icc l r :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans (by rw [hunion]))
  have hCsub_icc : C ⊆ Finset.Icc l r :=
    Finset.subset_union_right.trans (by rw [hunion])
  have hne_icc : (Finset.Icc l r).Nonempty := ⟨l, Finset.mem_Icc.mpr ⟨le_refl _, hlr⟩⟩
  obtain ⟨D, hDF, hDne, hDsub_icc⟩ : ∃ D ∈ F, D.Nonempty ∧ D ⊆ Finset.Icc l r := by
    obtain ⟨x, hx⟩ := hne_icc
    rw [← hunion] at hx
    rcases Finset.mem_union.mp hx with hAB | hCx
    · rcases Finset.mem_union.mp hAB with hAx | hBx
      · exact ⟨A, hA, ⟨x, hAx⟩, hAsub_icc⟩
      · exact ⟨B, hB, ⟨x, hBx⟩, hBsub_icc⟩
    · exact ⟨C, hC, ⟨x, hCx⟩, hCsub_icc⟩
  let pick (X : Finset ℕ) : Finset ℕ := if X.Nonempty then X else D
  have hpick_mem : ∀ X ∈ F, X ⊆ Finset.Icc l r →
      pick X ∈ F.filter fun S ↦ S.Nonempty ∧ S ⊆ blk i := by
    intro X hXF hXsub
    simp only [pick]
    split_ifs with hXne
    · exact Finset.mem_filter.mpr ⟨hXF, hXne, hXsub.trans hsub_icc⟩
    · exact Finset.mem_filter.mpr ⟨hDF, hDne, hDsub_icc.trans hsub_icc⟩
  refine ⟨pick A, hpick_mem A hA hAsub_icc, pick B, hpick_mem B hB hBsub_icc,
    pick C, hpick_mem C hC hCsub_icc, ?_⟩
  ext x
  simp only [Finset.mem_union]
  constructor
  · intro hx
    have hX : ∀ X, X ⊆ Finset.Icc l r → x ∈ pick X → x ∈ Finset.Icc l r := by
      intro X hX hxX
      simp only [pick] at hxX
      split_ifs at hxX
      · exact hX hxX
      · exact hDsub_icc hxX
    rcases hx with (h | h) | h
    · exact hX A hAsub_icc h
    · exact hX B hBsub_icc h
    · exact hX C hCsub_icc h
  · intro hx
    rw [← hunion] at hx
    rcases Finset.mem_union.mp hx with hAB | hCx
    · rcases Finset.mem_union.mp hAB with hAx | hBx
      · left; left; simp [pick, show A.Nonempty from ⟨x, hAx⟩, hAx]
      · left; right; simp [pick, show B.Nonempty from ⟨x, hBx⟩, hBx]
    · right; simp [pick, show C.Nonempty from ⟨x, hCx⟩, hCx]

/-- Helper for `three_cover_block_step`: for any good block pair `(i, j)` with `i + 3 ≤ j`,
some crossing set `M ∈ Fcross` hits `(i, j)` via its `(minBlock, maxBlock)` 4-neighborhood. -/
private theorem three_cover_pair_hit {F Fcross : Finset (Finset ℕ)} {lo t L b : ℕ}
    (hb : 1 ≤ b) (hLb : b ≤ L) (hcov : ThreeCoversLongRanges F lo (t * L) b)
    (blk : Fin t → Finset ℕ)
    (hblk_def : ∀ k : Fin t, blk k = Finset.Ico (lo + k.val * L) (lo + (k.val + 1) * L))
    (hblk_disj : ∀ a b : Fin t, a ≠ b → Disjoint (blk a) (blk b))
    (hFcross_def : ∀ S, S ∈ Fcross ↔ S ∈ F ∧
      ∃ a c : Fin t, a ≠ c ∧ (S ∩ blk a).Nonempty ∧ (S ∩ blk c).Nonempty)
    (minVal maxVal : Finset ℕ → ℕ)
    (hminVal : ∀ S (h : S.Nonempty), minVal S = S.min' h)
    (hmaxVal : ∀ S (h : S.Nonempty), maxVal S = S.max' h)
    (i j : Fin t) (hij3 : i.val + 3 ≤ j.val)
    (l r : ℕ) (hl_blk : l ∈ blk i) (hr_blk : r ∈ blk j)
    (hl_not : l ∉ Fcross.image minVal) (hr_not : r ∉ Fcross.image maxVal) :
    ∃ M ∈ Fcross,
      let mb := (minVal M - lo) / L
      let xb := (maxVal M - lo) / L
      (i.val = mb ∨ i.val = mb - 1) ∧ (j.val = xb ∨ j.val = xb + 1) := by
  classical
  have hLpos : 0 < L := by omega
  have hl_ico : lo + i.val * L ≤ l ∧ l < lo + (i.val + 1) * L := by
    rw [hblk_def i] at hl_blk; exact Finset.mem_Ico.mp hl_blk
  have hr_ico : lo + j.val * L ≤ r ∧ r < lo + (j.val + 1) * L := by
    rw [hblk_def j] at hr_blk; exact Finset.mem_Ico.mp hr_blk
  have hlr : l ≤ r := by
    have : (i.val + 1) * L ≤ j.val * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hlen_ge : b ≤ r - l + 1 := by
    have h1 : (i.val + 2) * L ≤ j.val * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (i.val + 2) * L = (i.val + 1) * L + L := by ring
    omega
  have hr_lt : r < lo + t * L := by
    have : (j.val + 1) * L ≤ t * L := Nat.mul_le_mul_right L j.isLt
    omega
  obtain ⟨A, hA, B, hB, C, hC, hunion⟩ := hcov l r (by omega) hlr hr_lt hlen_ge
  have hsub_all : ∀ X ∈ ([A, B, C] : List (Finset ℕ)), X ⊆ Finset.Icc l r := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact Finset.subset_union_left.trans (Finset.subset_union_left.trans (by rw [hunion]))
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact Finset.subset_union_right.trans (Finset.subset_union_left.trans (by rw [hunion]))
      · rcases List.mem_singleton.mp hX with rfl
        exact Finset.subset_union_right.trans (by rw [hunion])
  have hno_cross_l : ∀ X ∈ ([A, B, C] : List (Finset ℕ)), l ∈ X → X ∉ Fcross := by
    intro X hX hlX hXc
    have hXne : X.Nonempty := ⟨l, hlX⟩
    have hmin : X.min' hXne = l := le_antisymm (Finset.min'_le X l hlX)
      (Finset.mem_Icc.mp (hsub_all X hX (Finset.min'_mem X hXne))).1
    exact hl_not (Finset.mem_image.mpr ⟨X, hXc, (hminVal X hXne).trans hmin⟩)
  have hno_cross_r : ∀ X ∈ ([A, B, C] : List (Finset ℕ)), r ∈ X → X ∉ Fcross := by
    intro X hX hrX hXc
    have hXne : X.Nonempty := ⟨r, hrX⟩
    have hmax : X.max' hXne = r := le_antisymm
      (Finset.mem_Icc.mp (hsub_all X hX (Finset.max'_mem X hXne))).2 (Finset.le_max' X r hrX)
    exact hr_not (Finset.mem_image.mpr ⟨X, hXc, (hmaxVal X hXne).trans hmax⟩)
  have hsingle_blk : ∀ X ∈ F, X ⊆ Finset.Icc l r → X ∉ Fcross → ∀ (k : Fin t) (x : ℕ),
      x ∈ X → x ∈ blk k → X ⊆ blk k := by
    intro X hXF hXsub hXnc k x hxX hxk y hyX
    have hy_icc := Finset.mem_Icc.mp (hXsub hyX)
    have hyt : y - lo < t * L := by omega
    let k' : Fin t := ⟨(y - lo) / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hyt)⟩
    have hyk' : y ∈ blk k' := by
      rw [hblk_def k', Finset.mem_Ico]
      have h1 : (y - lo) / L * L ≤ y - lo := Nat.div_mul_le_self (y - lo) L
      have hdiv := Nat.div_add_mod (y - lo) L
      have hmod := Nat.mod_lt (y - lo) hLpos
      rw [mul_comm] at hdiv
      have hmul : ((y - lo) / L + 1) * L = (y - lo) / L * L + L := by ring
      dsimp only [k']
      omega
    by_cases hkk' : k = k'
    · exact hkk' ▸ hyk'
    · exfalso
      exact hXnc ((hFcross_def X).mpr ⟨hXF, k, k', hkk',
        ⟨x, Finset.mem_inter.mpr ⟨hxX, hxk⟩⟩, ⟨y, Finset.mem_inter.mpr ⟨hyX, hyk'⟩⟩⟩)
  let i1 : Fin t := ⟨i.val + 1, by have := j.isLt; omega⟩
  let j1 : Fin t := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hmid_sub_icc : ∀ (k : Fin t), i.val + 1 ≤ k.val → k.val ≤ j.val - 1 →
      blk k ⊆ Finset.Icc l r := by
    intro k hk1 hk2 x hx
    rw [hblk_def k, Finset.mem_Ico] at hx
    rw [Finset.mem_Icc]
    have h1 : (i.val + 1) * L ≤ k.val * L := Nat.mul_le_mul_right L hk1
    have h2 : (k.val + 1) * L ≤ j.val * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hcover_k : ∀ (X Y Z : Finset ℕ), X ∪ Y ∪ Z = Finset.Icc l r →
      X ⊆ blk i → Y ⊆ blk j → blk i1 ⊆ Z ∧ blk j1 ⊆ Z := by
    intro X Y Z hu hXi hYj
    have hstep : ∀ k : Fin t,
        i.val + 1 ≤ k.val → k.val ≤ j.val - 1 → k ≠ i → k ≠ j → blk k ⊆ Z := by
      intro k hk1 hk2 hki hkj x hx
      have hxicc : x ∈ X ∪ Y ∪ Z := by rw [hu]; exact hmid_sub_icc k hk1 hk2 hx
      rcases Finset.mem_union.mp hxicc with hXY | hZ
      · rcases Finset.mem_union.mp hXY with hX | hY
        · exact absurd (hXi hX) (Finset.disjoint_left.mp (hblk_disj k i hki) hx)
        · exact absurd (hYj hY) (Finset.disjoint_left.mp (hblk_disj k j hkj) hx)
      · exact hZ
    refine ⟨hstep i1 (le_refl _) (by dsimp only [i1]; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp only [i1] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp only [i1] at this; omega),
      hstep j1 (by dsimp only [j1]; omega) (le_refl _)
        (fun h ↦ by have := congrArg Fin.val h; dsimp only [j1] at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp only [j1] at this; omega)⟩
  have hnot_both : ∀ X ∈ ([A, B, C] : List (Finset ℕ)), X ∈ F → ¬ (l ∈ X ∧ r ∈ X) := by
    intro X hX hXF ⟨hlX, hrX⟩
    exact hno_cross_l X hX hlX ((hFcross_def X).mpr ⟨hXF, i, j,
      fun h ↦ by have := congrArg Fin.val h; omega,
      ⟨l, Finset.mem_inter.mpr ⟨hlX, hl_blk⟩⟩, ⟨r, Finset.mem_inter.mpr ⟨hrX, hr_blk⟩⟩⟩)
  have hsub_l : ∀ X ∈ ([A, B, C] : List (Finset ℕ)), X ∈ F → l ∈ X → X ⊆ blk i :=
    fun X hX hXF hlX ↦ hsingle_blk X hXF (hsub_all X hX) (hno_cross_l X hX hlX) i l hlX hl_blk
  have hsub_r : ∀ X ∈ ([A, B, C] : List (Finset ℕ)), X ∈ F → r ∈ X → X ⊆ blk j :=
    fun X hX hXF hrX ↦ hsingle_blk X hXF (hsub_all X hX) (hno_cross_r X hX hrX) j r hrX hr_blk
  have hl_mem : l ∈ A ∪ B ∪ C := by rw [hunion]; exact Finset.mem_Icc.mpr ⟨le_refl _, hlr⟩
  have hr_mem : r ∈ A ∪ B ∪ C := by rw [hunion]; exact Finset.mem_Icc.mpr ⟨hlr, le_refl _⟩
  have hl_cases : l ∈ A ∨ l ∈ B ∨ l ∈ C := by
    rcases Finset.mem_union.mp hl_mem with hAB | hC'
    · rcases Finset.mem_union.mp hAB with hA' | hB'
      · exact Or.inl hA'
      · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr hC')
  have hr_cases : r ∈ A ∨ r ∈ B ∨ r ∈ C := by
    rcases Finset.mem_union.mp hr_mem with hAB | hC'
    · rcases Finset.mem_union.mp hAB with hA' | hB'
      · exact Or.inl hA'
      · exact Or.inr (Or.inl hB')
    · exact Or.inr (Or.inr hC')
  have hmid : ∃ M ∈ ([A, B, C] : List (Finset ℕ)), M ∈ F ∧ blk i1 ⊆ M ∧ blk j1 ⊆ M := by
    rcases hl_cases with hlA | hlB | hlC <;> rcases hr_cases with hrA | hrB | hrC
    · exact absurd ⟨hlA, hrA⟩ (hnot_both A (by simp) hA)
    · have h := hcover_k A B C hunion (hsub_l A (by simp) hA hlA) (hsub_r B (by simp) hB hrB)
      exact ⟨C, by simp, hC, h.1, h.2⟩
    · have h := hcover_k A C B (by rw [← hunion]; ext x; simp; tauto)
        (hsub_l A (by simp) hA hlA) (hsub_r C (by simp) hC hrC)
      exact ⟨B, by simp, hB, h.1, h.2⟩
    · have h := hcover_k B A C (by rw [← hunion]; ext x; simp; tauto)
        (hsub_l B (by simp) hB hlB) (hsub_r A (by simp) hA hrA)
      exact ⟨C, by simp, hC, h.1, h.2⟩
    · exact absurd ⟨hlB, hrB⟩ (hnot_both B (by simp) hB)
    · have h := hcover_k B C A (by rw [← hunion]; ext x; simp; tauto)
        (hsub_l B (by simp) hB hlB) (hsub_r C (by simp) hC hrC)
      exact ⟨A, by simp, hA, h.1, h.2⟩
    · have h := hcover_k C A B (by rw [← hunion]; ext x; simp; tauto)
        (hsub_l C (by simp) hC hlC) (hsub_r A (by simp) hA hrA)
      exact ⟨B, by simp, hB, h.1, h.2⟩
    · have h := hcover_k C B A (by rw [← hunion]; ext x; simp; tauto)
        (hsub_l C (by simp) hC hlC) (hsub_r B (by simp) hB hrB)
      exact ⟨A, by simp, hA, h.1, h.2⟩
    · exact absurd ⟨hlC, hrC⟩ (hnot_both C (by simp) hC)
  obtain ⟨M, hMlist, hMF, hM1, hM2⟩ := hmid
  have h1_mem : lo + i1.val * L ∈ blk i1 := by
    rw [hblk_def i1, Finset.mem_Ico]
    refine ⟨le_refl _, ?_⟩
    have : (i1.val + 1) * L = i1.val * L + L := by ring
    omega
  have h2_mem : lo + j1.val * L ∈ blk j1 := by
    rw [hblk_def j1, Finset.mem_Ico]
    refine ⟨le_refl _, ?_⟩
    have : (j1.val + 1) * L = j1.val * L + L := by ring
    omega
  have hx1 : lo + i1.val * L ∈ M := hM1 h1_mem
  have hx2 : lo + j1.val * L ∈ M := hM2 h2_mem
  have hMcross : M ∈ Fcross := (hFcross_def M).mpr ⟨hMF, i1, j1,
    fun h ↦ by have := congrArg Fin.val h; dsimp only [i1, j1] at this; omega,
    ⟨_, Finset.mem_inter.mpr ⟨hx1, h1_mem⟩⟩, ⟨_, Finset.mem_inter.mpr ⟨hx2, h2_mem⟩⟩⟩
  have hMne : M.Nonempty := ⟨_, hx1⟩
  have hMsub := hsub_all M hMlist
  refine ⟨M, hMcross, ?_⟩
  dsimp only
  rw [hminVal M hMne, hmaxVal M hMne]
  have hmin_ge : i.val ≤ (M.min' hMne - lo) / L := by
    have hm := (Finset.mem_Icc.mp (hMsub (Finset.min'_mem M hMne))).1
    exact (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
  have hmin_le : (M.min' hMne - lo) / L ≤ i.val + 1 := by
    have hm := Finset.min'_le M _ hx1
    dsimp only [i1] at hm
    exact Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
  have hmax_ge : j.val - 1 ≤ (M.max' hMne - lo) / L := by
    have hm := Finset.le_max' M _ hx2
    dsimp only [j1] at hm
    exact (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
  have hmax_le : (M.max' hMne - lo) / L ≤ j.val := by
    have hm := (Finset.mem_Icc.mp (hMsub (Finset.max'_mem M hMne))).2
    have hlt := Nat.div_lt_of_lt_mul (m := M.max' hMne - lo) (n := L) (k := j.val + 1)
      (by rw [mul_comm]; omega)
    omega
  omega

/-- Core block-crossing step for the `Ω(n log log n)` lower bound: partitioning `[lo, lo + t * L)`
into `t` blocks of size `L ≥ b` (`t ≥ 16`), any 3-covering family `F` splits into disjoint
within-block families `F_i` (each 3-covering block `i`) plus `F_cross` of size at least
`min ((t / 8) * L) ((t / 4) * (t / 4) / 4)`. -/
private theorem three_cover_block_step {F : Finset (Finset ℕ)} {lo t L b : ℕ}
    (ht : 16 ≤ t) (hb : 1 ≤ b) (hLb : b ≤ L) (hcov : ThreeCoversLongRanges F lo (t * L) b) :
    ∃ (Fcross : Finset (Finset ℕ)) (Fblk : Fin t → Finset (Finset ℕ)),
      Fcross.card + ∑ i : Fin t, (Fblk i).card ≤ F.card ∧
      min ((t / 8) * L) ((t / 4) * (t / 4) / 4) ≤ Fcross.card ∧
      ∀ i : Fin t, ThreeCoversLongRanges (Fblk i) (lo + i.val * L) L b := by
  classical
  let blk (i : Fin t) : Finset ℕ := Finset.Ico (lo + i.val * L) (lo + (i.val + 1) * L)
  have hblk_card : ∀ i : Fin t, (blk i).card = L := by
    intro i; simp only [blk, Nat.card_Ico]; ring_nf; omega
  have hblk_disj : ∀ i j : Fin t, i ≠ j → Disjoint (blk i) (blk j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [blk, Finset.mem_Ico] at hxi hxj
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.val + 1) * L ≤ j.val * L := Nat.mul_le_mul_right L hlt
      omega
    · have : (j.val + 1) * L ≤ i.val * L := Nat.mul_le_mul_right L hgt
      omega
  let Fcross : Finset (Finset ℕ) :=
    F.filter fun S ↦ ∃ i j : Fin t, i ≠ j ∧ (S ∩ blk i).Nonempty ∧ (S ∩ blk j).Nonempty
  let Fblk (i : Fin t) : Finset (Finset ℕ) :=
    F.filter fun S ↦ S.Nonempty ∧ S ⊆ blk i
  have hdisj_cross : ∀ i : Fin t, Disjoint Fcross (Fblk i) := by
    intro i
    rw [Finset.disjoint_left]
    intro S hSc hSi
    rcases (Finset.mem_filter.mp hSc).2 with ⟨i₁, i₂, hne, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    have hsub : S ⊆ blk i := (Finset.mem_filter.mp hSi).2.2
    have heq1 : i = i₁ := by
      by_contra h
      exact Finset.disjoint_left.mp (hblk_disj i i₁ h)
        (hsub (Finset.mem_inter.mp hx₁).1) (Finset.mem_inter.mp hx₁).2
    have heq2 : i = i₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (hblk_disj i i₂ h)
        (hsub (Finset.mem_inter.mp hx₂).1) (Finset.mem_inter.mp hx₂).2
    exact hne (heq1.symm.trans heq2)
  have hdisj_blk : ∀ i j : Fin t, i ≠ j → Disjoint (Fblk i) (Fblk j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro S hSi hSj
    obtain ⟨⟨x, hx⟩, hsubi⟩ := (Finset.mem_filter.mp hSi).2
    have hsubj := (Finset.mem_filter.mp hSj).2.2
    exact Finset.disjoint_left.mp (hblk_disj i j hij) (hsubi hx) (hsubj hx)
  have hcard_le : Fcross.card + ∑ i : Fin t, (Fblk i).card ≤ F.card := by
    have hbiUnion_card : (Finset.univ.biUnion Fblk).card = ∑ i : Fin t, (Fblk i).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hdisj_blk i j hij
    have hdisj_u : Disjoint Fcross (Finset.univ.biUnion Fblk) := by
      rw [Finset.disjoint_left]
      intro S hSc hSu
      rcases Finset.mem_biUnion.mp hSu with ⟨i, _, hSi⟩
      exact Finset.disjoint_left.mp (hdisj_cross i) hSc hSi
    rw [← hbiUnion_card, ← Finset.card_union_of_disjoint hdisj_u]
    refine Finset.card_le_card ?_
    intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact (Finset.mem_filter.mp hS).1
    · rcases Finset.mem_biUnion.mp hS with ⟨i, _, hSi⟩
      exact (Finset.mem_filter.mp hSi).1
  have hcov_blk : ∀ i : Fin t, ThreeCoversLongRanges (Fblk i) (lo + i.val * L) L b :=
    fun i ↦ three_cover_within_block hcov i
  have hcross_ge : min ((t / 8) * L) ((t / 4) * (t / 4) / 4) ≤ Fcross.card := by
    by_cases hbig : (t / 8) * L ≤ Fcross.card
    · exact (min_le_left _ _).trans hbig
    · push Not at hbig
      refine (min_le_right _ _).trans ?_
      let minVal (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0
      let maxVal (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.max' h else 0
      let badL : Finset ℕ := Fcross.image minVal
      let badR : Finset ℕ := Fcross.image maxVal
      have hbadL_card : badL.card ≤ Fcross.card := Finset.card_image_le
      have hbadR_card : badR.card ≤ Fcross.card := Finset.card_image_le
      let badBlkL : Finset (Fin t) := Finset.univ.filter fun i ↦ blk i ⊆ badL
      let badBlkR : Finset (Fin t) := Finset.univ.filter fun i ↦ blk i ⊆ badR
      have hbad_bound : ∀ (bad : Finset ℕ) (hbad : bad.card ≤ Fcross.card),
          (Finset.univ.filter fun i : Fin t ↦ blk i ⊆ bad).card < t / 8 := by
        intro bad hbad
        let badBlk := Finset.univ.filter fun i : Fin t ↦ blk i ⊆ bad
        have hmul : badBlk.card * L ≤ bad.card := by
          have h1 : (badBlk.biUnion blk).card = ∑ i ∈ badBlk, (blk i).card :=
            Finset.card_biUnion fun i _ j _ hij ↦ hblk_disj i j hij
          have h2 : ∑ i ∈ badBlk, (blk i).card = badBlk.card * L := by simp [hblk_card]
          rw [← h2, ← h1]
          refine Finset.card_le_card fun x hx ↦ ?_
          rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
          exact (Finset.mem_filter.mp hi).2 hxi
        by_contra hge
        push Not at hge
        have : (t / 8) * L ≤ badBlk.card * L := Nat.mul_le_mul_right L hge
        omega
      have hbadBlkL_lt : badBlkL.card < t / 8 := hbad_bound badL hbadL_card
      have hbadBlkR_lt : badBlkR.card < t / 8 := hbad_bound badR hbadR_card
      let leftZone : Finset (Fin t) := Finset.univ.filter fun i ↦ i.val + 2 < t / 2
      let rightZone : Finset (Fin t) := Finset.univ.filter fun j ↦ t / 2 + 1 ≤ j.val
      have hleft_card : leftZone.card = t / 2 - 2 := by
        refine (Finset.card_bij (s := leftZone) (t := Finset.range (t / 2 - 2))
            (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range _)
        · intro i hi
          simp only [leftZone, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]; omega
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [leftZone, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hright_card : rightZone.card = t - (t / 2 + 1) := by
        refine (Finset.card_bij (s := rightZone) (t := Finset.range (t - (t / 2 + 1)))
            (fun j _ ↦ j.val - (t / 2 + 1)) ?_ ?_ ?_).trans (Finset.card_range _)
        · intro j hj
          simp only [rightZone, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := j.isLt
          simp only [Finset.mem_range]; omega
        · intro a ha b hb hab
          simp only [rightZone, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k + (t / 2 + 1), by omega⟩, ?_, by simp⟩
          simp only [rightZone, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      let goodL : Finset (Fin t) := leftZone \ badBlkL
      let goodR : Finset (Fin t) := rightZone \ badBlkR
      have hgoodL_card : t / 4 ≤ goodL.card := by
        have hsub : leftZone.card - badBlkL.card ≤ goodL.card := Finset.le_card_sdiff _ _
        omega
      have hgoodR_card : t / 4 ≤ goodR.card := by
        have hsub : rightZone.card - badBlkR.card ≤ goodR.card := Finset.le_card_sdiff _ _
        omega
      let hitPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
        let mb := (minVal S - lo) / L
        let xb := (maxVal S - lo) / L
        {(mb, xb), (mb, xb + 1), (mb - 1, xb), (mb - 1, xb + 1)}
      have hhit_card : ∀ S, (hitPairs S).card ≤ 4 := fun S ↦ by
        simp only [hitPairs]
        exact (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
      have hpair_hit : ∀ p ∈ goodL ×ˢ goodR,
          (p.1.val, p.2.val) ∈ Fcross.biUnion hitPairs := by
        intro ⟨i, j⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
        have hi_zone := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hj_zone := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        dsimp only at hi_zone hj_zone
        have hi_good : ¬ (blk i ⊆ badL) := fun hsub ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
        have hj_good : ¬ (blk j ⊆ badR) := fun hsub ↦
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
        obtain ⟨l, hl_blk, hl_not⟩ := Finset.not_subset.mp hi_good
        obtain ⟨r, hr_blk, hr_not⟩ := Finset.not_subset.mp hj_good
        obtain ⟨M, hMc, h1, h2⟩ := three_cover_pair_hit hb hLb hcov blk (fun _ ↦ rfl) hblk_disj
          (fun S ↦ Finset.mem_filter) minVal maxVal
          (fun S h ↦ by simp [minVal, h]) (fun S h ↦ by simp [maxVal, h])
          i j (by omega) l r hl_blk hr_blk hl_not hr_not
        refine Finset.mem_biUnion.mpr ⟨M, hMc, ?_⟩
        simp only [hitPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
      have hcard_prod : (goodL ×ˢ goodR).card ≤ (Fcross.biUnion hitPairs).card := by
        have hcard_img : ((goodL ×ˢ goodR).image fun p : Fin t × Fin t ↦ (p.1.val, p.2.val)).card =
            (goodL ×ˢ goodR).card := by
          refine Finset.card_image_of_injective _ ?_
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        rw [← hcard_img]
        refine Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact hpair_hit p hp
      have hcard_bi : (Fcross.biUnion hitPairs).card ≤ 4 * Fcross.card := by
        calc
          (Fcross.biUnion hitPairs).card ≤ ∑ S ∈ Fcross, (hitPairs S).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ Fcross, 4 := Finset.sum_le_sum fun S _ ↦ hhit_card S
          _ = 4 * Fcross.card := by simp [mul_comm]
      have hprod_ge : (t / 4) * (t / 4) ≤ (goodL ×ˢ goodR).card := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul hgoodL_card hgoodR_card
      omega
  exact ⟨Fcross, Fblk, hcard_le, hcross_ge, hcov_blk⟩

/-- Exact doubly-exponential sizes `towerTwo k = 2 ^ (2 ^ k)` satisfy `towerTwo (k + 1) =
towerTwo k * towerTwo k` with zero rounding loss. -/
def towerTwo (k : ℕ) : ℕ := 2 ^ (2 ^ k)

theorem towerTwo_succ (k : ℕ) : towerTwo (k + 1) = towerTwo k * towerTwo k := by
  simp only [towerTwo, Nat.pow_succ, Nat.mul_two, Nat.pow_add]

theorem dvd_towerTwo_of_three_le {k : ℕ} (hk : 3 ≤ k) : 128 ∣ towerTwo k := by
  have h1 : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have h2 : 2 ^ 7 ∣ 2 ^ (2 ^ k) := Nat.pow_dvd_pow 2 (by omega)
  simpa [towerTwo] using h2

/-- Multi-level `Ω(n log log n)` lower bound for 3-covering all long ranges of length `≥ b`
on `[lo, lo + towerTwo (k₀ + r))` whenever `3 ≤ k₀` and `b ≤ towerTwo k₀`. -/
theorem three_set_cover_tower_lower {k₀ b : ℕ} (hk₀ : 3 ≤ k₀) (hb : 1 ≤ b)
    (hbk : b ≤ towerTwo k₀) :
    ∀ (r lo : ℕ) (F : Finset (Finset ℕ)),
      ThreeCoversLongRanges F lo (towerTwo (k₀ + r)) b →
      r * (towerTwo (k₀ + r) / 128) ≤ F.card := by
  intro r
  induction r with
  | zero =>
    intro lo F _
    simp
  | succ r ih =>
    intro lo F hcov
    have hstep_eq : towerTwo (k₀ + (r + 1)) = towerTwo (k₀ + r) * towerTwo (k₀ + r) := by
      have : k₀ + (r + 1) = (k₀ + r) + 1 := by omega
      rw [this, towerTwo_succ]
    rw [hstep_eq] at hcov ⊢
    have htk : 16 ≤ towerTwo (k₀ + r) := by
      have h1 : 2 ^ 3 ≤ 2 ^ (k₀ + r) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ 8 ≤ 2 ^ (2 ^ (k₀ + r)) := Nat.pow_le_pow_right (by omega) h1
      simpa [towerTwo] using (show 16 ≤ 2 ^ 8 by decide).trans h2
    have hLb : b ≤ towerTwo (k₀ + r) := by
      refine hbk.trans ?_
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨Fcross, Fblk, hcard_le, hcross_ge, hcov_blk⟩ :=
      three_cover_block_step htk hb hLb hcov
    have hdvd : 128 ∣ towerTwo (k₀ + r) := dvd_towerTwo_of_three_le (by omega)
    have hcross_128 : towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128 ≤ Fcross.card := by
      have h1 : towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128 ≤
          (towerTwo (k₀ + r) / 8) * towerTwo (k₀ + r) := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq]
        have hdiv8 : 128 * q / 8 = 16 * q := by omega
        have hdiv128 : 128 * q * (128 * q) / 128 = 128 * q * q := by
          rw [Nat.mul_assoc, Nat.mul_div_right _ (by omega)]; ring
        rw [hdiv8, hdiv128]
        nlinarith
      have h2 : towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128 ≤
          (towerTwo (k₀ + r) / 4) * (towerTwo (k₀ + r) / 4) / 4 := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq]
        have h1 : 128 * q / 4 = 32 * q := by omega
        have h2' : 128 * q * (128 * q) / 128 = 128 * q * q := by
          rw [Nat.mul_assoc, Nat.mul_div_right _ (by omega)]; ring
        have h3 : 32 * q * (32 * q) / 4 = 256 * q * q := by
          have : 32 * q * (32 * q) = 4 * (256 * q * q) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [h1, h2', h3]
        nlinarith
      exact (le_min h1 h2).trans hcross_ge
    have hsum_ih :
        towerTwo (k₀ + r) * (r * (towerTwo (k₀ + r) / 128)) ≤
          ∑ i : Fin (towerTwo (k₀ + r)), (Fblk i).card := by
      calc
        towerTwo (k₀ + r) * (r * (towerTwo (k₀ + r) / 128))
            = ∑ _ : Fin (towerTwo (k₀ + r)), r * (towerTwo (k₀ + r) / 128) := by simp
        _ ≤ ∑ i : Fin (towerTwo (k₀ + r)), (Fblk i).card :=
            Finset.sum_le_sum fun i _ ↦ ih (lo + i.val * towerTwo (k₀ + r)) (Fblk i) (hcov_blk i)
    have hmul_div :
        towerTwo (k₀ + r) * (r * (towerTwo (k₀ + r) / 128)) =
          r * (towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128) := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq]
      have hdiv1 : 128 * q / 128 = q := Nat.mul_div_right q (by omega)
      have hdiv2 : 128 * q * (128 * q) / 128 = 128 * q * q := by
        rw [Nat.mul_assoc, Nat.mul_div_right _ (by omega)]; ring
      rw [hdiv1, hdiv2]
      ring
    rw [hmul_div] at hsum_ih
    have hadd :
        (r + 1) * (towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128) =
          towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128 +
          r * (towerTwo (k₀ + r) * towerTwo (k₀ + r) / 128) := by ring
    omega

/-- **Refutation of the literal two-gate Lemma 3.7**: there is NO constant `c : ℕ` such that
for all `n ≥ 2` some binary program of size `≤ c * n` answers every range of length
`≥ Nat.log 2 n` using at most two additional binary gates (even over commutative semigroups and
without requiring regularity). -/
theorem not_exists_linear_two_gate_long_range_circuit :
    ¬ ∃ c : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∃ (s : ℕ) (p : Program semigroupBinarySig n s),
        s ≤ c * n ∧
        ∀ q : Range n, Nat.log 2 n ≤ q.length → ComputableInTwoExtraGates p q := by
  rintro ⟨c, hc⟩
  let m : ℕ := 128 * c + 260
  have hm3 : 3 ≤ m := by omega
  have hpow : ∀ k : ℕ, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have := Nat.pow_succ 2 k
      omega
  have hlin : m + (128 * (c + 1) + 1) ≤ 2 * m + 1 := by
    dsimp only [m]; omega
  have h2m : 2 * m + 1 ≤ 2 ^ m := hpow m hm3
  let K : ℕ := 2 ^ m
  have hK_ge : m + (128 * (c + 1) + 1) ≤ K := hlin.trans h2m
  let n : ℕ := towerTwo K
  have hn2 : 2 ≤ n := by
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
    have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ K) := Nat.pow_le_pow_right (by omega) h1
    simpa [n, towerTwo] using h2
  obtain ⟨s, p, hs, hcov⟩ := hc n hn2
  obtain ⟨F, hFcard, hFcov⟩ := computableInTwoExtraGates_implies_threeCovers p hcov
  have hlog : Nat.log 2 n = 2 ^ K := by
    simp [n, towerTwo]
  have hb1 : 1 ≤ Nat.log 2 n := by rw [hlog]; exact Nat.one_le_pow K 2 (by omega)
  have hbm : Nat.log 2 n ≤ towerTwo m := by
    rw [hlog]
    simp [towerTwo, K]
  let r : ℕ := K - m
  have hmr : m + r = K := Nat.add_sub_of_le (le_trans (Nat.le_add_right m _) hK_ge)
  have hFcov' : ThreeCoversLongRanges F 0 (towerTwo (m + r)) (Nat.log 2 n) := by
    rw [hmr]; exact hFcov
  have hlow := three_set_cover_tower_lower hm3 hb1 hbm r 0 F hFcov'
  rw [hmr] at hlow
  have hdvd : 128 ∣ n :=
    dvd_towerTwo_of_three_le (hm3.trans (le_trans (Nat.le_add_right m _) hK_ge))
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hqeq, mul_zero] at hq
    exact absurd (hq ▸ hn2) (by decide)
  have hdiv : n / 128 = q := by rw [hq]; exact Nat.mul_div_right q (by omega)
  have hF_le : F.card ≤ (c + 1) * n := by
    calc
      F.card ≤ n + s := hFcard
      _ ≤ n + c * n := Nat.add_le_add_left hs n
      _ = (c + 1) * n := by ring
  have hr_gt : 128 * (c + 1) < r := by
    have hsub : 128 * (c + 1) + 1 ≤ r := Nat.le_sub_of_add_le' hK_ge
    exact Nat.lt_of_succ_le hsub
  rw [hdiv] at hlow
  have h1 : (128 * (c + 1) + 1) * q ≤ r * q := Nat.mul_le_mul_right q hr_gt
  have h2 : (c + 1) * n = (128 * (c + 1)) * q := by rw [hq]; ring
  nlinarith


end Papers.toc_v021a009
