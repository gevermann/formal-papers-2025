module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.ShadowBracket
public import Papers.arxiv_2508_10410.MatchingGluingAlgebra
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# The 4-Tangle Algebraic Framework and Diagram Monoid $\mathcal{K}_4$

This module formalizes the 4-tangle framework of Section 4 of Franck Ramaharo, *The bracket
polynomial of the Celtic link shadow $CK_4^{2n}$* (`arXiv:2508.10410`). A 4-tangle diagram `T`
with `m` crossings has `4 * m` crossing half-edges and `8` boundary endpoints (`Fin 8`, ordered
clockwise: top `0, 1, 2, 3` left-to-right and bottom `4, 5, 6, 7` right-to-left).

Smoothing all `m` crossings of `T` resolves `T` into `k` closed internal loops together with a
crossingless boundary matching `g` in the 14-element basis `{g₁, …, g₁₄}` of the 4-strand
diagram monoid $\mathcal{K}_4$.

## Main declarations

* `Papers.arxiv_2508_10410.FourTangle`: 4-tangle diagram with `m` crossings.
* `Papers.arxiv_2508_10410.basisG`: the 14 basis elements $g_1, \dots, g_{14}$ of
  $\mathcal{K}_4$ as `PerfectMatching (Fin 8)`.
* `Papers.arxiv_2508_10410.FourTangle.stateBasis` and `FourTangle.stateLoopCount`: resolved
  boundary matching and closed loop count of a state `s : Fin m → Bool`.
* `Papers.arxiv_2508_10410.FourTangle.coeff`: polynomial coefficient $a_i(T) \in \mathbb{Z}[x]$ of
  $\langle g_i \rangle$ in $\langle T \rangle = \sum_{i=1}^{14} a_i(T) \langle g_i \rangle$.
* `Papers.arxiv_2508_10410.FourTangle.concat` and `FourTangle.iterConcat`: vertical tangle
  concatenation $T T'$ and iterated self-concatenation $T_n$ with $T_0 = g_1$.
* `Papers.arxiv_2508_10410.FourTangle.closure` and `shadowBracket_closure_of_planar`: numerator
  closure $\overline{T}$ as a `TauCeti.PDCode m` and its expansion in terms of $a_1, \dots, a_{14}$.

## Source correspondence

* `main.tex`:
  * Basis of $\mathcal{K}_4$: `basisG`, `basisG_injective`.
  * Tangle concatenation and $T_n$: `FourTangle.concat`, `FourTangle.iterConcat`,
    `FourTangle.iterConcat_zero`, `FourTangle.iterConcat_succ`.
  * Numerator closure $\overline{T}$ and expansion: `FourTangle.closure`, `closureLoopCount_basisG`,
    `shadowBracket_closure_of_planar`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm


section FourTangleDefs

/-- A 4-tangle shadow diagram with `m` crossings: `4 * m` crossing half-edges and `8` boundary
endpoints (`Fin 8`, ordered clockwise: top `0, 1, 2, 3` left-to-right and bottom `4, 5, 6, 7`
right-to-left) paired by a perfect matching, plus `crossinglessComponentCount` closed circles. -/
@[ext]
structure FourTangle (m : ℕ) where
  /-- Cyclic ordering of the four slots at each crossing. -/
  halfEdge : Equiv.Perm (Fin (4 * m))
  /-- Perfect matching pairing crossing half-edges and the 8 boundary endpoints. -/
  edgePair : PerfectMatching (Fin (4 * m) ⊕ Fin 8)
  /-- Number of closed crossingless circles disjoint from the crossings and boundary. -/
  crossinglessComponentCount : ℕ

/-- Local smoothing permutation on the `4 * m` crossing half-edges of a 4-tangle `T` at state
`s : Fin m → Bool`. -/
def FourTangle.localSmoothingTurn {m : ℕ} (T : FourTangle m) (s : Fin m → Bool) :
    Equiv.Perm (Fin (4 * m)) :=
  T.halfEdge.permCongr
    ((crossingSlotEquiv m).permCongr (Equiv.prodCongrRight fun i ↦ slotSmoothing (s i)))

theorem FourTangle.localSmoothingTurn_def {m : ℕ} (T : FourTangle m) (s : Fin m → Bool) :
    T.localSmoothingTurn s =
      T.halfEdge.permCongr
        ((crossingSlotEquiv m).permCongr (Equiv.prodCongrRight fun i ↦ slotSmoothing (s i))) := rfl

theorem FourTangle.localSmoothingTurn_apply_apply {m : ℕ} (T : FourTangle m)
    (s : Fin m → Bool) (h : Fin (4 * m)) :
    T.localSmoothingTurn s (T.localSmoothingTurn s h) = h := by
  obtain ⟨x, rfl⟩ := T.halfEdge.surjective h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv m).surjective x
  simp [FourTangle.localSmoothingTurn]

theorem FourTangle.localSmoothingTurn_ne {m : ℕ} (T : FourTangle m)
    (s : Fin m → Bool) (h : Fin (4 * m)) :
    T.localSmoothingTurn s h ≠ h := by
  obtain ⟨x, rfl⟩ := T.halfEdge.surjective h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv m).surjective x
  simp [FourTangle.localSmoothingTurn]

/-- The resolved crossingless boundary matching on `Fin 8` obtained by smoothing every crossing of
`T` according to `s : Fin m → Bool`. -/
def FourTangle.stateBasis {m : ℕ} (T : FourTangle m) (s : Fin m → Bool) :
    PerfectMatching (Fin 8) :=
  glueMatching (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
    (T.localSmoothingTurn s) (T.localSmoothingTurn_apply_apply s) (T.localSmoothingTurn_ne s)

theorem FourTangle.stateBasis_def {m : ℕ} (T : FourTangle m) (s : Fin m → Bool) :
    T.stateBasis s =
      glueMatching (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
        (T.localSmoothingTurn s) (T.localSmoothingTurn_apply_apply s)
        (T.localSmoothingTurn_ne s) := rfl

/-- The number of closed circles in the state `s : Fin m → Bool` of `T`. -/
def FourTangle.stateLoopCount {m : ℕ} (T : FourTangle m) (s : Fin m → Bool) : ℕ :=
  T.crossinglessComponentCount +
    glueLoopCount Fin.val
      (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
      (T.localSmoothingTurn s)

theorem FourTangle.stateLoopCount_def {m : ℕ} (T : FourTangle m) (s : Fin m → Bool) :
    T.stateLoopCount s =
      T.crossinglessComponentCount +
        glueLoopCount Fin.val
          (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
          (T.localSmoothingTurn s) := rfl

end FourTangleDefs

section BasisK4

/-- Construct a `PerfectMatching (Fin 8)` from an involution `v : Fin 8 → Fin 8` without
fixed points. -/
def mkFin8Matching (v : Fin 8 → Fin 8)
    (hinv : ∀ x, v (v x) = x) (hne : ∀ x, v x ≠ x) : PerfectMatching (Fin 8) :=
  ⟨{ toFun := v, invFun := v, left_inv := hinv, right_inv := hinv },
   isPerfectMatching_iff.mpr ⟨hinv, hne⟩⟩

/-- The 14 crossingless basis elements $g_1, \dots, g_{14}$ of the 4-strand diagram monoid
$\mathcal{K}_4$, represented as perfect matchings of the 8 boundary endpoints `Fin 8`. -/
def basisG : Fin 14 → PerfectMatching (Fin 8)
  | 0  => mkFin8Matching ![7, 6, 5, 4, 3, 2, 1, 0] (by decide) (by decide)
  | 1  => mkFin8Matching ![1, 0, 5, 4, 3, 2, 7, 6] (by decide) (by decide)
  | 2  => mkFin8Matching ![7, 2, 1, 4, 3, 6, 5, 0] (by decide) (by decide)
  | 3  => mkFin8Matching ![7, 6, 3, 2, 5, 4, 1, 0] (by decide) (by decide)
  | 4  => mkFin8Matching ![5, 2, 1, 4, 3, 0, 7, 6] (by decide) (by decide)
  | 5  => mkFin8Matching ![1, 0, 7, 4, 3, 6, 5, 2] (by decide) (by decide)
  | 6  => mkFin8Matching ![7, 4, 3, 2, 1, 6, 5, 0] (by decide) (by decide)
  | 7  => mkFin8Matching ![7, 2, 1, 6, 5, 4, 3, 0] (by decide) (by decide)
  | 8  => mkFin8Matching ![3, 2, 1, 0, 5, 4, 7, 6] (by decide) (by decide)
  | 9  => mkFin8Matching ![3, 2, 1, 0, 7, 6, 5, 4] (by decide) (by decide)
  | 10 => mkFin8Matching ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)
  | 11 => mkFin8Matching ![1, 0, 3, 2, 7, 6, 5, 4] (by decide) (by decide)
  | 12 => mkFin8Matching ![5, 4, 3, 2, 1, 0, 7, 6] (by decide) (by decide)
  | 13 => mkFin8Matching ![1, 0, 7, 6, 5, 4, 3, 2] (by decide) (by decide)

/-- The 14 basis elements $g_1, \dots, g_{14}$ of $\mathcal{K}_4$ are pairwise distinct. -/
theorem basisG_injective : Function.Injective basisG := by
  intro i j hij
  have hval : (basisG i).val = (basisG j).val := congrArg Subtype.val hij
  fin_cases i <;> fin_cases j <;>
    (first
      | rfl
      | exact absurd (congrArg (fun f ↦ f 0) hval) (by decide)
      | exact absurd (congrArg (fun f ↦ f 1) hval) (by decide)
      | exact absurd (congrArg (fun f ↦ f 2) hval) (by decide)
      | exact absurd (congrArg (fun f ↦ f 4) hval) (by decide))

/-- Lift a boundary matching on `Fin 8` to a 0-crossing matching on `Fin 0 ⊕ Fin 8`. -/
def sumEmptyMatching (g : PerfectMatching (Fin 8)) : PerfectMatching (Fin 0 ⊕ Fin 8) :=
  ⟨{ toFun := fun | .inl h => h.elim0 | .inr b => .inr (g.val b)
     invFun := fun | .inl h => h.elim0 | .inr b => .inr (g.val b)
     left_inv := fun | .inl h => h.elim0 | .inr b => by simp [g.apply_apply]
     right_inv := fun | .inl h => h.elim0 | .inr b => by simp [g.apply_apply] },
   isPerfectMatching_iff.mpr
    ⟨fun | .inl h => h.elim0 | .inr b => by simp [g.apply_apply],
     fun z hz ↦ by
       rcases z with h | b
       · exact h.elim0
       · exact g.apply_ne b (Sum.inr.inj hz)⟩⟩

/-- The 0-crossing 4-tangle representing basis element `basisG i`. -/
def basisTangle (i : Fin 14) : FourTangle 0 where
  halfEdge := 1
  edgePair := sumEmptyMatching (basisG i)
  crossinglessComponentCount := 0

/-- The polynomial coefficient $a_i(T) \in \mathbb{Z}[x]$ of $\langle g_i \rangle$ in the
basis decomposition $\langle T \rangle = \sum_{i=1}^{14} a_i(T) \langle g_i \rangle$. -/
noncomputable def FourTangle.coeff {m : ℕ} (T : FourTangle m) (i : Fin 14) : Polynomial ℤ :=
  ∑ s : Fin m → Bool, if T.stateBasis s = basisG i then Polynomial.X ^ T.stateLoopCount s else 0

theorem FourTangle.coeff_def {m : ℕ} (T : FourTangle m) (i : Fin 14) :
    T.coeff i = ∑ s : Fin m → Bool,
      if T.stateBasis s = basisG i then Polynomial.X ^ T.stateLoopCount s else 0 := rfl

/-- The 14-component bracket coefficient vector $A(T) = (a_1(T), \dots, a_{14}(T))^\intercal$. -/
noncomputable def FourTangle.bracketVec {m : ℕ} (T : FourTangle m) : Fin 14 → Polynomial ℤ :=
  fun i ↦ T.coeff i

theorem FourTangle.bracketVec_def {m : ℕ} (T : FourTangle m) :
    T.bracketVec = fun i ↦ T.coeff i := rfl

end BasisK4

section ClosureAndConcat

/-- Numerator closure matching on `Fin 8`: connects top endpoints `0 ↔ 1`, `2 ↔ 3` and bottom
endpoints `4 ↔ 5`, `6 ↔ 7`. -/
def closureMatching : PerfectMatching (Fin 8) :=
  mkFin8Matching ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)

/-- Numerator closure $\overline{T}$ of a 4-tangle `T` with `m` crossings,
producing a `PDCode m`. -/
def FourTangle.closure {m : ℕ} (T : FourTangle m) : PDCode m where
  halfEdge := T.halfEdge
  edgePair := glueMatching T.edgePair closureMatching.val
    closureMatching.apply_apply closureMatching.apply_ne
  crossinglessComponentCount :=
    T.crossinglessComponentCount + glueLoopCount Fin.val T.edgePair closureMatching.val
  overPair := fun _ ↦ false

theorem FourTangle.closure_def {m : ℕ} (T : FourTangle m) :
    T.closure =
      { halfEdge := T.halfEdge
        edgePair := glueMatching T.edgePair closureMatching.val
          closureMatching.apply_apply closureMatching.apply_ne
        crossinglessComponentCount :=
          T.crossinglessComponentCount + glueLoopCount Fin.val T.edgePair closureMatching.val
        overPair := fun _ ↦ false } := rfl

/-- Number of circles in the numerator closure $\overline{g}$ of a boundary matching `g`. -/
def closureLoopCount (g : PerfectMatching (Fin 8)) : ℕ :=
  glueLoopCount Fin.val (sumEmptyMatching g) closureMatching.val

theorem closureLoopCount_def (g : PerfectMatching (Fin 8)) :
    closureLoopCount g = glueLoopCount Fin.val (sumEmptyMatching g) closureMatching.val := rfl

/-- Closed-loop counts of the 14 basis closures $\overline{g_1}, \dots, \overline{g_{14}}$
(Figure `fig:Nclosure` in `arXiv:2508.10410`). -/
theorem closureLoopCount_basisG :
    (fun i : Fin 14 ↦ closureLoopCount (basisG i)) =
      ![2, 3, 1, 3, 2, 2, 2, 2, 3, 2, 4, 3, 3, 3] := by
  ext i
  fin_cases i <;> decide

/-- Bracket polynomial of the numerator closure $\overline{g_i}$ of each basis element
$g_1, \dots, g_{14}$. -/
theorem shadowBracket_basisTangle_closure (i : Fin 14) :
    shadowBracket (basisTangle i).closure = Polynomial.X ^ closureLoopCount (basisG i) := by
  rw [shadowBracket_def, Fintype.sum_unique]
  simp [FourTangle.closure, basisTangle, closureLoopCount]

/-- Reindexing equivalence separating the 8 outer endpoints and `Fin 4 ⊕ Fin 4` glued interface
when vertically concatenating an `m`-crossing 4-tangle and a `k`-crossing 4-tangle. -/
def concatExtEquiv (m k : ℕ) :
    ((Fin (4 * m) ⊕ Fin (4 * k)) ⊕ Fin 8) ⊕ (Fin 4 ⊕ Fin 4) ≃
      (Fin (4 * m) ⊕ Fin 8) ⊕ (Fin (4 * k) ⊕ Fin 8) where
  toFun
    | .inl (.inl (.inl h)) => .inl (.inl h)
    | .inl (.inl (.inr h)) => .inr (.inl h)
    | .inl (.inr b) =>
        if hb : b.val < 4 then .inl (.inr b) else .inr (.inr b)
    | .inr (.inl j) => .inl (.inr ⟨7 - j.val, by omega⟩)
    | .inr (.inr j) => .inr (.inr ⟨j.val, by omega⟩)
  invFun
    | .inl (.inl h) => .inl (.inl (.inl h))
    | .inl (.inr b) =>
        if hb : b.val < 4 then .inl (.inr b)
        else .inr (.inl ⟨7 - b.val, by omega⟩)
    | .inr (.inl h) => .inl (.inl (.inr h))
    | .inr (.inr b) =>
        if hb : b.val < 4 then .inr (.inr ⟨b.val, by omega⟩)
        else .inl (.inr b)
  left_inv z := by
    rcases z with ((h | h) | b) | (j | j)
    · rfl
    · rfl
    · by_cases hb : b.val < 4 <;> simp [hb]
    · have hnot : ¬ (7 - j.val < 4) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · simp [j.isLt]
  right_inv z := by
    rcases z with (h | b) | (h | b)
    · rfl
    · by_cases hb : b.val < 4
      · simp [hb]
      · simp only [hb, ↓reduceDIte]
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp only; omega))
    · rfl
    · by_cases hb : b.val < 4
      · simp only [hb, ↓reduceDIte]
      · simp [hb]

@[simp] theorem concatExtEquiv_apply_inl_inl (m k : ℕ) (h : Fin (4 * m)) :
    concatExtEquiv m k (.inl (.inl (.inl h))) = .inl (.inl h) := rfl

@[simp] theorem concatExtEquiv_apply_inl_inr (m k : ℕ) (h : Fin (4 * k)) :
    concatExtEquiv m k (.inl (.inl (.inr h))) = .inr (.inl h) := rfl

@[simp] theorem concatExtEquiv_apply_inl_ext (m k : ℕ) (b : Fin 8) :
    concatExtEquiv m k (.inl (.inr b)) =
      if b.val < 4 then .inl (.inr b) else .inr (.inr b) := rfl

@[simp] theorem concatExtEquiv_apply_inr_inl (m k : ℕ) (j : Fin 4) :
    concatExtEquiv m k (.inr (.inl j)) = .inl (.inr ⟨7 - j.val, by omega⟩) := rfl

@[simp] theorem concatExtEquiv_apply_inr_inr (m k : ℕ) (j : Fin 4) :
    concatExtEquiv m k (.inr (.inr j)) = .inr (.inr ⟨j.val, by omega⟩) := rfl

@[simp] theorem concatExtEquiv_symm_apply_inl_inl (m k : ℕ) (h : Fin (4 * m)) :
    (concatExtEquiv m k).symm (.inl (.inl h)) = .inl (.inl (.inl h)) := rfl

@[simp] theorem concatExtEquiv_symm_apply_inl_inr (m k : ℕ) (b : Fin 8) :
    (concatExtEquiv m k).symm (.inl (.inr b)) =
      if hb : b.val < 4 then .inl (.inr b) else .inr (.inl ⟨7 - b.val, by omega⟩) := rfl

@[simp] theorem concatExtEquiv_symm_apply_inr_inl (m k : ℕ) (h : Fin (4 * k)) :
    (concatExtEquiv m k).symm (.inr (.inl h)) = .inl (.inl (.inr h)) := rfl

@[simp] theorem concatExtEquiv_symm_apply_inr_inr (m k : ℕ) (b : Fin 8) :
    (concatExtEquiv m k).symm (.inr (.inr b)) =
      if hb : b.val < 4 then .inr (.inr ⟨b.val, by omega⟩) else .inl (.inr b) := rfl

/-- Vertical concatenation $T T'$ of two 4-tangles `T` (`m` crossings, placed on top) and `T'`
(`k` crossings, placed below), identifying bottom endpoint `b ∈ {4,5,6,7}` of `T` with top
endpoint `7 - b ∈ {0,1,2,3}` of `T'`. -/
def FourTangle.concat {m k : ℕ} (T : FourTangle m) (T' : FourTangle k) : FourTangle (m + k) :=
  let interfaceSwap : Perm (Fin 4 ⊕ Fin 4) := Equiv.sumComm (Fin 4) (Fin 4)
  let pairSum := congrPM (concatExtEquiv m k).symm (sumPerfectMatching T.edgePair T'.edgePair)
  let glued := glueMatching pairSum interfaceSwap
    (fun x ↦ by rcases x with j | j <;> rfl)
    (fun x ↦ by rcases x with j | j <;> simp [interfaceSwap])
  let halfEquiv : Fin (4 * m) ⊕ Fin (4 * k) ≃ Fin (4 * (m + k)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  { halfEdge := halfEquiv.permCongr (Perm.sumCongr T.halfEdge T'.halfEdge)
    edgePair := congrPM (Equiv.sumCongr halfEquiv (Equiv.refl (Fin 8))) glued
    crossinglessComponentCount :=
      T.crossinglessComponentCount + T'.crossinglessComponentCount +
        glueLoopCount (Sum.elim (fun j : Fin 4 ↦ j.val) (fun j : Fin 4 ↦ j.val + 4))
          pairSum interfaceSwap }

theorem FourTangle.concat_halfEdge {m k : ℕ} (T : FourTangle m) (T' : FourTangle k) :
    (T.concat T').halfEdge =
      (finSumFinEquiv.trans (finCongr (by omega))).permCongr
        (Perm.sumCongr T.halfEdge T'.halfEdge) := rfl

theorem FourTangle.concat_edgePair {m k : ℕ} (T : FourTangle m) (T' : FourTangle k) :
    (T.concat T').edgePair =
      congrPM
        (Equiv.sumCongr (finSumFinEquiv.trans (finCongr (by omega))) (Equiv.refl (Fin 8)))
        (glueMatching
          (congrPM (concatExtEquiv m k).symm (sumPerfectMatching T.edgePair T'.edgePair))
          (Equiv.sumComm (Fin 4) (Fin 4))
          (fun x ↦ by rcases x with j | j <;> rfl)
          (fun x ↦ by rcases x with j | j <;> simp)) := rfl

theorem FourTangle.concat_crossinglessComponentCount {m k : ℕ}
    (T : FourTangle m) (T' : FourTangle k) :
    (T.concat T').crossinglessComponentCount =
      T.crossinglessComponentCount + T'.crossinglessComponentCount +
        glueLoopCount (Sum.elim (fun j : Fin 4 ↦ j.val) (fun j : Fin 4 ↦ j.val + 4))
          (congrPM (concatExtEquiv m k).symm (sumPerfectMatching T.edgePair T'.edgePair))
          (Equiv.sumComm (Fin 4) (Fin 4)) := rfl

/-- Iterated self-concatenation $T_n = T \cdots T$ (`n` copies of `T`), with $T_0 = g_1$. -/
def FourTangle.iterConcat {m : ℕ} (T : FourTangle m) : (n : ℕ) → FourTangle (n * m)
  | 0 => (Nat.zero_mul m).symm ▸ basisTangle 0
  | n + 1 => (Nat.succ_mul n m).symm ▸ (T.iterConcat n).concat T

/-- Base case $T_0 = g_1$ (Definition 4.1 of `arXiv:2508.10410`). -/
theorem FourTangle.iterConcat_zero {m : ℕ} (T : FourTangle m) :
    T.iterConcat 0 = (Nat.zero_mul m).symm ▸ basisTangle 0 := rfl

/-- Inductive step $T_{n+1} = T_n T$ (Definition 4.1 of `arXiv:2508.10410`). -/
theorem FourTangle.iterConcat_succ {m : ℕ} (T : FourTangle m) (n : ℕ) :
    T.iterConcat (n + 1) = (Nat.succ_mul n m).symm ▸ (T.iterConcat n).concat T := rfl

end ClosureAndConcat

section FundamentalTangle

/-- Arc-pairing function on `Fin 12 ⊕ Fin 8` defining the fundamental 3-crossing 4-tangle $G$. -/
def fundamentalEdgePairFun : Fin 12 ⊕ Fin 8 → Fin 12 ⊕ Fin 8
  | .inl 0  => .inr 2
  | .inl 1  => .inr 1
  | .inl 2  => .inl 4
  | .inl 3  => .inl 9
  | .inl 4  => .inl 2
  | .inl 5  => .inr 0
  | .inl 6  => .inr 7
  | .inl 7  => .inr 6
  | .inl 8  => .inr 3
  | .inl 9  => .inl 3
  | .inl 10 => .inr 5
  | .inl 11 => .inr 4
  | .inr 0  => .inl 5
  | .inr 1  => .inl 1
  | .inr 2  => .inl 0
  | .inr 3  => .inl 8
  | .inr 4  => .inl 11
  | .inr 5  => .inl 10
  | .inr 6  => .inl 7
  | .inr 7  => .inl 6

/-- The fundamental 3-crossing 4-tangle $G$ (Section 4 of `arXiv:2508.10410`), with crossings
`0` (between strands 1 and 2), `1` (between strands 0 and 1), and `2` (between strands 2 and 3). -/
def fundamentalTangle : FourTangle 3 where
  halfEdge := 1
  edgePair :=
    ⟨{ toFun := fundamentalEdgePairFun
       invFun := fundamentalEdgePairFun
       left_inv := fun z ↦ by
         rcases z with h | b <;> (first | fin_cases h <;> rfl | fin_cases b <;> rfl)
       right_inv := fun z ↦ by
         rcases z with h | b <;> (first | fin_cases h <;> rfl | fin_cases b <;> rfl) },
     isPerfectMatching_iff.mpr
       ⟨fun z ↦ by rcases z with h | b <;> (first | fin_cases h <;> rfl | fin_cases b <;> rfl),
        fun z ↦ by
          rcases z with h | b <;> (first | fin_cases h <;> decide | fin_cases b <;> decide)⟩⟩
  crossinglessComponentCount := 0

private def state3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool := ![b₀, b₁, b₂]

private theorem state3_bijective :
    Function.Bijective (fun t : Bool × Bool × Bool ↦ state3 t.1 t.2.1 t.2.2) :=
  ⟨fun t₁ t₂ h ↦ by
      have h0 : t₁.1 = t₂.1 := congrFun h 0
      have h1 : t₁.2.1 = t₂.2.1 := congrFun h 1
      have h2 : t₁.2.2 = t₂.2.2 := congrFun h 2
      exact Prod.ext h0 (Prod.ext h1 h2),
   fun s ↦ ⟨(s 0, s 1, s 2), by funext i; fin_cases i <;> rfl⟩⟩

private def fundamentalStateIndex : Bool → Bool → Bool → Fin 14
  | false, false, false => 0
  | false, true,  false => 1
  | true,  false, false => 2
  | false, false, true  => 3
  | true,  true,  false => 4
  | true,  false, true  => 7
  | true,  true,  true  => 8
  | false, true,  true  => 10

private def explicitSmoothingTurn (b₀ b₁ b₂ : Bool) (h : Fin 12) : Fin 12 :=
  let b := state3 b₀ b₁ b₂ ⟨h.val / 4, by omega⟩
  let s' : Fin 4 := (if b then ![1, 0, 3, 2] else ![3, 2, 1, 0]) ⟨h.val % 4, by omega⟩
  ⟨s'.val + 4 * (h.val / 4), by omega⟩

private theorem slotSmoothing_eq_vec (b : Bool) (slot : Fin 4) :
    slotSmoothing b slot =
      (if b then (![1, 0, 3, 2] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) slot := by
  cases b <;> fin_cases slot <;>
    simp only [slotSmoothing_true, slotSmoothing_false] <;> decide

private theorem fundamentalTangle_localSmoothingTurn_eq (b₀ b₁ b₂ : Bool) :
    (fundamentalTangle.localSmoothingTurn (state3 b₀ b₁ b₂) : Fin 12 → Fin 12) =
      explicitSmoothingTurn b₀ b₁ b₂ := by
  funext h
  obtain ⟨⟨i, slot⟩, rfl⟩ := (crossingSlotEquiv 3).surjective h
  refine Fin.ext ?_
  have h1 : (fundamentalTangle.localSmoothingTurn (state3 b₀ b₁ b₂)
      (crossingSlotEquiv 3 (i, slot))).val =
      (slotSmoothing (state3 b₀ b₁ b₂ i) slot).val + 4 * i.val := by
    simp [FourTangle.localSmoothingTurn, fundamentalTangle, crossingSlotEquiv_apply_val i _]
  have h2 : (explicitSmoothingTurn b₀ b₁ b₂ (crossingSlotEquiv 3 (i, slot))).val =
      ((if state3 b₀ b₁ b₂ i = true then (![1, 0, 3, 2] : Fin 4 → Fin 4) else ![3, 2, 1, 0])
        slot).val + 4 * i.val := by
    fin_cases i <;> fin_cases slot <;> simp [explicitSmoothingTurn, crossingSlotEquiv_apply_val _ _]
  rw [h1, h2, slotSmoothing_eq_vec]

private theorem fundamentalTangle_stateBasis_false (b₁ b₂ : Bool) :
    fundamentalTangle.stateBasis (state3 false b₁ b₂) =
      basisG (fundamentalStateIndex false b₁ b₂) := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rw [FourTangle.stateBasis_def, glueMatching_apply, fundamentalTangle_localSmoothingTurn_eq,
    glueFn_def]
  simp only [traceWalk_zero, traceWalk_succ, walkStepFun_inl, walkStepFun_inr,
    congrPM_val_apply, Equiv.sumComm_apply, Equiv.sumComm_symm, Fintype.card_fin]
  cases b₁ <;> cases b₂ <;> fin_cases x <;> decide

private theorem fundamentalTangle_stateBasis_true (b₁ b₂ : Bool) :
    fundamentalTangle.stateBasis (state3 true b₁ b₂) =
      basisG (fundamentalStateIndex true b₁ b₂) := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rw [FourTangle.stateBasis_def, glueMatching_apply, fundamentalTangle_localSmoothingTurn_eq,
    glueFn_def]
  simp only [traceWalk_zero, traceWalk_succ, walkStepFun_inl, walkStepFun_inr,
    congrPM_val_apply, Equiv.sumComm_apply, Equiv.sumComm_symm, Fintype.card_fin]
  cases b₁ <;> cases b₂ <;> fin_cases x <;> decide

private theorem fundamentalTangle_stateBasis_state3 (b₀ b₁ b₂ : Bool) :
    fundamentalTangle.stateBasis (state3 b₀ b₁ b₂) =
      basisG (fundamentalStateIndex b₀ b₁ b₂) := by
  cases b₀
  · exact fundamentalTangle_stateBasis_false b₁ b₂
  · exact fundamentalTangle_stateBasis_true b₁ b₂

private theorem fundamentalTangle_stateLoopCount_state3 (b₀ b₁ b₂ : Bool) :
    fundamentalTangle.stateLoopCount (state3 b₀ b₁ b₂) = 0 := by
  rw [FourTangle.stateLoopCount_def, fundamentalTangle_localSmoothingTurn_eq, glueLoopCount_def]
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- Bracket decomposition of the fundamental 3-crossing 4-tangle $G$:
$\langle G \rangle = \langle g_1 \rangle + \langle g_2 \rangle + \langle g_3 \rangle +
\langle g_4 \rangle + \langle g_5 \rangle + \langle g_8 \rangle + \langle g_9 \rangle +
\langle g_{11} \rangle$ (Equation `\label{eq:basisstates}` in `arXiv:2508.10410`). -/
theorem fundamentalTangle_bracketVec :
    fundamentalTangle.bracketVec = ![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] := by
  funext i
  change fundamentalTangle.coeff i = _
  rw [FourTangle.coeff,
    ← Fintype.sum_bijective (fun t : Bool × Bool × Bool ↦ state3 t.1 t.2.1 t.2.2)
      state3_bijective
      (fun t : Bool × Bool × Bool ↦
        if fundamentalStateIndex t.1 t.2.1 t.2.2 = i then (1 : Polynomial ℤ) else 0)
      _
      (fun t ↦ by
        simp only [fundamentalTangle_stateBasis_state3, fundamentalTangle_stateLoopCount_state3,
          basisG_injective.eq_iff, pow_zero])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases i <;> simp [fundamentalStateIndex]

/-- The $14 \times 14$ states matrix $M(x)$ governing vertical concatenation with the fundamental
tangle $G$ (Equation `\label{eq:matrixdefinition}` in `arXiv:2508.10410`). -/
noncomputable def statesMatrix14 (x : Polynomial ℤ) : Matrix (Fin 14) (Fin 14) (Polynomial ℤ) :=
  let s := x + 1
  let t := x + 2
  let u := x ^ 2 + 3 * x + 2
  let v := x ^ 2 + 3 * x + 3
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, t, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, s, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, t, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
    ![1, 0, s, 0, t, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
    ![1, 0, s, 0, 1, 0, 0, t, 0, 0, 0, 0, 0, 0],
    ![1, 0, s, 0, t, 0, 0, t, v, u, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0, 0, 0],
    ![1, t, 0, t, 0, s, s, 0, 0, 0, v, u, t, t],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0],
    ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, t, 0],
    ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, t]]

theorem statesMatrix14_def (x : Polynomial ℤ) :
    statesMatrix14 x =
      let s := x + 1
      let t := x + 2
      let u := x ^ 2 + 3 * x + 2
      let v := x ^ 2 + 3 * x + 3
      ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1, t, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
        ![1, 0, s, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        ![1, 0, 0, t, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
        ![1, 0, s, 0, t, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 1],
        ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, 1, 0],
        ![1, 0, s, 0, 1, 0, 0, t, 0, 0, 0, 0, 0, 0],
        ![1, 0, s, 0, t, 0, 0, t, v, u, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0, 0, 0],
        ![1, t, 0, t, 0, s, s, 0, 0, 0, v, u, t, t],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, s, 0, 0],
        ![0, 0, 0, 1, 0, 0, s, 0, 0, 0, 0, 0, t, 0],
        ![0, 1, 0, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, t]] := rfl

end FundamentalTangle

end Papers.arxiv_2508_10410
