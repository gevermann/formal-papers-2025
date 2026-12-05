module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.Combinatorics.Young.RowLens
public import PaperLib.RepresentationTheory.ClassicalGroups.Koike
public import PaperLib.RepresentationTheory.ClassicalGroups.RationalPieri
public import PaperLib.RepresentationTheory.ClassicalGroups.SpecialUnitaryIntegration
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent

/-!
# Admissible Sequences, Barred Young Diagrams, and Young Diagram Pairs

This module develops the foundational definitions and rank-specialization properties for
*An $N$-independent tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by
Stefan Keppeler, Malin Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.IsAdmissibleSeq`: admissibility of sequences over a strict order,
  together with `isAdmissibleSeq_iff_isLatticeWord` on initial natural alphabets and concrete
  admissibility/non-admissibility witnesses.
* `Papers.arxiv_2507_22981.barredDiagram`: the fixed-$N$ ordinary Young diagram obtained from
  a barred diagram $\overline{\rho}$ by $180^\circ$ rotation and removal from an $N \times \rho_0$
  rectangle (`YoungDiagram.boxComplement`), together with $\mathrm{SU}(N)$ character conjugation
  (`specialUnitaryWeylChar_barredDiagram`).
* `Papers.arxiv_2507_22981.YoungDiagramPair`: $N$-independent pairs $(\overline{\rho}, \sigma)$
  of Young diagrams (`barred`, `ordinary`), their intrinsic minimum rank `minRank`, fixed-$N$
  ordinary Young diagram `toYoungDiagram N`, composite dominant weight `toDominantWeight`, and
  $\mathrm{SU}(N)$ character compatibility (`specialUnitaryWeylChar_toYoungDiagram`).

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 2, eqs. `\label{eq:cut out}` and `\label{eq:bullet-diagrams}`:
    `barredDiagram`, `colLen_barredDiagram_of_lt`, `rowLen_barredDiagram_of_lt`,
    `specialUnitaryWeylChar_barredDiagram`, `barredDiagram_example_four`,
    `barredDiagram_example_three`.
  - Section 3, Definition 1:
    `IsAdmissibleSeq`, `isAdmissibleSeq_iff_isLatticeWord`, `isAdmissibleSeq_example_pos`,
    `not_isAdmissibleSeq_example_neg`.
  - Section 4, eq. `\label{eq:pair_notation}`, and
    Appendix A:
    `YoungDiagramPair`, `YoungDiagramPair.minRank`, `YoungDiagramPair.toYoungDiagram`,
    `YoungDiagramPair.toDominantWeight`,
    `YoungDiagramPair.isSUDominantWeight_weightOfShape_toYoungDiagram`,
    `YoungDiagramPair.specialUnitaryWeylChar_toYoungDiagram`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset MvPolynomial TauCeti

/-! ### Admissible sequences (Definition 1) -/

section Admissible

/-- A finite sequence `w : List α` over a strict order is **admissible** if for all `j < k` that
both appear at least once in `w`, every prefix of `w` contains at least as many occurrences of `j`
as of `k`. -/
def IsAdmissibleSeq {α : Type*} [LT α] [DecidableEq α] (w : List α) : Prop :=
  ∀ j k : α, j < k → j ∈ w → k ∈ w → ∀ p : List α, p <+: w → p.count k ≤ p.count j

theorem isAdmissibleSeq_iff {α : Type*} [LT α] [DecidableEq α] {w : List α} :
    IsAdmissibleSeq w ↔
      ∀ j k : α, j < k → j ∈ w → k ∈ w → ∀ p : List α, p <+: w → p.count k ≤ p.count j :=
  Iff.rfl

@[simp]
theorem isAdmissibleSeq_nil {α : Type*} [LT α] [DecidableEq α] : IsAdmissibleSeq ([] : List α) :=
  fun _ _ _ hj ↦ False.elim (List.not_mem_nil hj)

@[simp]
theorem isAdmissibleSeq_singleton {α : Type*} [Preorder α] [DecidableEq α] (a : α) :
    IsAdmissibleSeq [a] := by
  intro j k hjk hj hk
  rw [List.mem_singleton] at hj hk
  subst hj; subst hk
  exact False.elim (lt_irrefl _ hjk)

/-- Order-embedding invariance of `IsAdmissibleSeq`: relabeling letters by a strictly monotone
map preserves admissibility. -/
theorem isAdmissibleSeq_map_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) {w : List α} :
    IsAdmissibleSeq (w.map f) ↔ IsAdmissibleSeq w := by
  have hinj : Function.Injective f := hf.injective
  constructor
  · intro h j k hjk hj hk p hp
    have hp' : p.map f <+: w.map f := hp.map f
    have hc := h (f j) (f k) (hf hjk) (List.mem_map_of_mem hj) (List.mem_map_of_mem hk) _ hp'
    rwa [List.count_map_of_injective p f hinj, List.count_map_of_injective p f hinj] at hc
  · intro h j' k' hjk' hj' hk' p' hp'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk'
    have hjk : j < k := hf.lt_iff_lt.mp hjk'
    obtain ⟨q, hq, rfl⟩ : ∃ q : List α, q <+: w ∧ p' = q.map f := by
      rw [List.prefix_iff_eq_take] at hp'
      exact ⟨w.take p'.length, List.take_prefix _ _, hp'.trans (List.map_take).symm⟩
    rw [List.count_map_of_injective q f hinj, List.count_map_of_injective q f hinj]
    exact h j k hjk hj hk q hq

/-- Every lattice word over `ℕ` is an admissible sequence. -/
theorem IsLatticeWord.isAdmissibleSeq {w : List ℕ} (hw : w.IsLatticeWord) : IsAdmissibleSeq w := by
  intro j k hjk _ _ p hp
  have hp_lat := hw.of_prefix hp
  have hstep : ∀ d : ℕ, p.count (j + d) ≤ p.count j := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => exact (hp_lat.count_succ_le (j + d)).trans ih
  simpa [Nat.add_sub_of_le hjk.le] using hstep (k - j)

/-- On a word `w : List ℕ` whose set of occurring letters is downward-closed (every `a < k` with
`k ∈ w` also satisfies `a ∈ w`), admissibility is equivalent to `List.IsLatticeWord`. -/
theorem isAdmissibleSeq_iff_isLatticeWord {w : List ℕ}
    (hdown : ∀ k ∈ w, ∀ j < k, j ∈ w) :
    IsAdmissibleSeq w ↔ w.IsLatticeWord := by
  refine ⟨fun h ↦ List.isLatticeWord_iff.mpr fun p hp i ↦ ?_, IsLatticeWord.isAdmissibleSeq⟩
  by_cases hi1 : i + 1 ∈ w
  · exact h i (i + 1) (Nat.lt_succ_self i) (hdown (i + 1) hi1 i (Nat.lt_succ_self i)) hi1 p hp
  · have hp_not : i + 1 ∉ p := fun hm ↦ hi1 (hp.subset hm)
    rw [List.count_eq_zero_of_not_mem hp_not]
    exact Nat.zero_le _

/-- Positive benchmark from Section 3: `[1, 2, 1, 2, 3, 3]` is admissible. -/
theorem isAdmissibleSeq_example_pos : IsAdmissibleSeq ([1, 2, 1, 2, 3, 3] : List ℕ) := by
  have hshift : ([1, 2, 1, 2, 3, 3] : List ℕ) = ([0, 1, 0, 1, 2, 2] : List ℕ).map (· + 1) := rfl
  rw [hshift, isAdmissibleSeq_map_iff (fun _ _ h ↦ Nat.add_lt_add_right h 1)]
  refine IsLatticeWord.isAdmissibleSeq (List.isLatticeWord_iff.mpr fun p hp i ↦ ?_)
  obtain ⟨k, hk, rfl⟩ : ∃ k ≤ 6, p = ([0, 1, 0, 1, 2, 2] : List ℕ).take k := by
    refine ⟨p.length, ?_, List.prefix_iff_eq_take.mp hp⟩
    have := hp.length_le; simpa using this
  rcases i with _ | _ | _ | i
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · have hmem : i + 4 ∉ ([0, 1, 0, 1, 2, 2] : List ℕ).take k := by
      intro hm
      have hm' := List.mem_of_mem_take hm
      simp at hm'
    rw [List.count_eq_zero_of_not_mem hmem]
    exact Nat.zero_le _

/-- Negative benchmark from Section 3: `[1, 2, 1, 3, 3, 2]` is not admissible, because its
5-element prefix `[1, 2, 1, 3, 3]` contains two `3`s and only one `2`. -/
theorem not_isAdmissibleSeq_example_neg : ¬ IsAdmissibleSeq ([1, 2, 1, 3, 3, 2] : List ℕ) := by
  intro h
  have hpre : ([1, 2, 1, 3, 3] : List ℕ) <+: [1, 2, 1, 3, 3, 2] := ⟨[2], rfl⟩
  have hle := h 2 3 (by omega) (by decide) (by decide) [1, 2, 1, 3, 3] hpre
  revert hle; decide

end Admissible

/-! ### Barred Young diagrams and their fixed-`N` ordinary images (Section 2) -/

section BarredDiagram

/-- The fixed-`N` ordinary Young diagram associated with the barred Young diagram $\overline{\rho}$:
obtained by rotating $\rho$ by $180^\circ$ and removing its boxes from the $N \times \rho_0$
rectangle (`YoungDiagram.boxComplement N (ρ.rowLen 0) ρ`). -/
def barredDiagram (N : ℕ) (ρ : YoungDiagram) : YoungDiagram :=
  ρ.boxComplement N (ρ.rowLen 0)

theorem barredDiagram_def (N : ℕ) (ρ : YoungDiagram) :
    barredDiagram N ρ = ρ.boxComplement N (ρ.rowLen 0) := by
  rfl

@[simp]
theorem mem_barredDiagram {N : ℕ} {ρ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ barredDiagram N ρ ↔ i < N ∧ j < ρ.rowLen 0 ∧ (N - 1 - i, ρ.rowLen 0 - 1 - j) ∉ ρ :=
  YoungDiagram.mem_boxComplement

@[simp]
theorem barredDiagram_bot (N : ℕ) : barredDiagram N ⊥ = ⊥ := by
  ext ⟨i, j⟩
  simp

theorem rowLen_barredDiagram (N : ℕ) (ρ : YoungDiagram) (i : ℕ) :
    (barredDiagram N ρ).rowLen i = if i < N then ρ.rowLen 0 - ρ.rowLen (N - 1 - i) else 0 :=
  ρ.rowLen_boxComplement N (ρ.rowLen 0) i

@[simp]
theorem rowLen_barredDiagram_of_lt {N : ℕ} (ρ : YoungDiagram) {i : ℕ} (hi : i < N) :
    (barredDiagram N ρ).rowLen i = ρ.rowLen 0 - ρ.rowLen (N - 1 - i) :=
  ρ.rowLen_boxComplement_of_lt hi

@[simp]
theorem rowLen_barredDiagram_of_le {N : ℕ} (ρ : YoungDiagram) {i : ℕ} (hi : N ≤ i) :
    (barredDiagram N ρ).rowLen i = 0 :=
  ρ.rowLen_boxComplement_of_le hi

theorem colLen_barredDiagram (N : ℕ) (ρ : YoungDiagram) (j : ℕ) :
    (barredDiagram N ρ).colLen j =
      if j < ρ.rowLen 0 then N - ρ.colLen (ρ.rowLen 0 - 1 - j) else 0 :=
  ρ.colLen_boxComplement N (ρ.rowLen 0) j

@[simp]
theorem colLen_barredDiagram_of_lt {N : ℕ} (ρ : YoungDiagram) {j : ℕ} (hj : j < ρ.rowLen 0) :
    (barredDiagram N ρ).colLen j = N - ρ.colLen (ρ.rowLen 0 - 1 - j) :=
  ρ.colLen_boxComplement_of_lt hj

@[simp]
theorem colLen_barredDiagram_of_le {N : ℕ} (ρ : YoungDiagram) {j : ℕ} (hj : ρ.rowLen 0 ≤ j) :
    (barredDiagram N ρ).colLen j = 0 :=
  ρ.colLen_boxComplement_of_le hj

theorem colLen_zero_barredDiagram_le (N : ℕ) (ρ : YoungDiagram) :
    (barredDiagram N ρ).colLen 0 ≤ N :=
  (YoungDiagram.colLen_le_of_le (ρ.boxComplement_le_rectangle N (ρ.rowLen 0)) 0).trans
    (YoungDiagram.colLen_zero_rectangle_le N (ρ.rowLen 0))

theorem card_barredDiagram {N : ℕ} {ρ : YoungDiagram} (hN : ρ.colLen 0 ≤ N) :
    (barredDiagram N ρ).card + ρ.card = N * ρ.rowLen 0 :=
  ρ.card_boxComplement (YoungDiagram.le_rectangle_iff.mpr ⟨hN, le_rfl⟩)

/-- The `GL(N)` dominant weight of `barredDiagram N ρ` equals the contragredient dual weight
`(weightOfShape N ρ).dual` shifted by `ρ.rowLen 0`. -/
theorem weightOfShape_barredDiagram (N : ℕ) (ρ : YoungDiagram) :
    weightOfShape N (barredDiagram N ρ) =
      (weightOfShape N ρ).dual.shift (ρ.rowLen 0 : ℤ) := by
  ext i
  have hi : (i : ℕ) < N := i.isLt
  have hle : ρ.rowLen (N - 1 - i) ≤ ρ.rowLen 0 := ρ.rowLen_anti 0 _ (Nat.zero_le _)
  rw [weightOfShape_apply, rowLen_barredDiagram_of_lt ρ hi, DominantWeight.shift_apply,
    DominantWeight.dual_apply, weightOfShape_apply, Fin.val_rev,
    show N - ((i : ℕ) + 1) = N - 1 - (i : ℕ) by omega, Nat.cast_sub hle]
  ring

/-- **Barred-diagram conjugation for $\mathrm{SU}(N)$** (Section 2): for every `N` and Young
diagram `ρ`, the $\mathrm{SU}(N)$ Weyl character of `barredDiagram N ρ` equals the complex
conjugate of the $\mathrm{SU}(N)$ Weyl character of `ρ`. -/
theorem specialUnitaryWeylChar_barredDiagram (N : ℕ) (ρ : YoungDiagram)
    (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (weightOfShape N (barredDiagram N ρ)) V =
      starRingEnd ℂ (specialUnitaryWeylChar N (weightOfShape N ρ) V) := by
  rw [weightOfShape_barredDiagram N ρ, specialUnitaryWeylChar_shift,
    specialUnitaryWeylChar_eq_unitaryWeylChar, unitaryWeylChar_dual, ← map_inv,
    ← specialUnitaryWeylChar_eq_unitaryWeylChar, specialUnitaryWeylChar_inv]

/-- Concrete check of eq. (2.2): for $\rho = (3, 1)$ and $N = 4$,
$\overline{(3, 1)}$ has row lengths $(3, 3, 2, 0)$. -/
theorem barredDiagram_example_four :
    let ρ := YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    (barredDiagram 4 ρ).rowLen 0 = 3 ∧
      (barredDiagram 4 ρ).rowLen 1 = 3 ∧
      (barredDiagram 4 ρ).rowLen 2 = 2 ∧
      (barredDiagram 4 ρ).rowLen 3 = 0 := by
  dsimp only
  set ρ := YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have h0 : ρ.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have h1 : ρ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have h2 : ρ.rowLen 2 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  have h3 : ρ.rowLen 3 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  rw [rowLen_barredDiagram_of_lt _ (by omega), rowLen_barredDiagram_of_lt _ (by omega),
    rowLen_barredDiagram_of_lt _ (by omega), rowLen_barredDiagram_of_lt _ (by omega)]
  simp [h0, h1, h2, h3]

/-- Concrete check of eq. (2.3): for $\rho = (3, 1)$ and $N = 3$, $\overline{(3, 1)} = (3, 2)$. -/
theorem barredDiagram_example_three :
    barredDiagram 3 (YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))) =
      YoungDiagram.ofRowLensFin ![3, 2] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  set ρ := YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set τ := YoungDiagram.ofRowLensFin ![3, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hρ0 : ρ.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hρ1 : ρ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hρ2 : ρ.rowLen 2 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  have hτ0 : τ.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hτ1 : τ.rowLen 1 = 2 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hτ2 : τ.rowLen 2 = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
  apply YoungDiagram.rowLen_injective
  ext i
  by_cases hi : i < 3
  · rw [rowLen_barredDiagram_of_lt _ hi]
    interval_cases i <;> simp [hρ0, hρ1, hρ2, hτ0, hτ1, hτ2]
  · rw [rowLen_barredDiagram_of_le _ (not_lt.mp hi),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]

end BarredDiagram

/-! ### Young diagram pairs and fixed-`N` specialization (Section 4 & Appendix A) -/

/-- Decidable equality on `YoungDiagram` via equality of finite cell sets. -/
local instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun μ ν ↦ decidable_of_iff (μ.cells = ν.cells) YoungDiagram.ext_iff.symm

/-- A **Young diagram pair** $(\overline{\rho}, \sigma)$ labeling an $N$-independent irreducible
representation of $\mathrm{SU}(N)$ (and rational irreducible representation of $\mathrm{GL}(N)$):
`barred` is the barred diagram $\rho$ acting on antifundamental factors and `ordinary` is the
ordinary Young diagram $\sigma$ acting on fundamental factors. -/
@[ext]
structure YoungDiagramPair where
  /-- The barred Young diagram $\rho$ in $(\overline{\rho}, \sigma)$. -/
  barred : YoungDiagram
  /-- The ordinary Young diagram $\sigma$ in $(\overline{\rho}, \sigma)$. -/
  ordinary : YoungDiagram

/-- Decidable equality on `YoungDiagramPair`. -/
instance instDecidableEqYoungDiagramPair : DecidableEq YoungDiagramPair :=
  fun P Q ↦ decidable_of_iff (P.barred = Q.barred ∧ P.ordinary = Q.ordinary)
    ⟨fun ⟨h1, h2⟩ ↦ YoungDiagramPair.ext h1 h2, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

namespace YoungDiagramPair

/-- The empty Young diagram pair $(\overline{\emptyset}, \emptyset)$ labeling the trivial
representation. -/
def trivial : YoungDiagramPair := ⟨⊥, ⊥⟩

theorem trivial_def : trivial = ⟨⊥, ⊥⟩ := by rfl

@[simp]
theorem barred_trivial : trivial.barred = ⊥ := by rfl

@[simp]
theorem ordinary_trivial : trivial.ordinary = ⊥ := by rfl

/-- Intrinsic minimum rank $N_{\min}(\overline{\rho}, \sigma) = \ell(\rho) + \ell(\sigma)$ of a
Young diagram pair: the total number of rows when $\overline{\rho}$ is placed below and to the
left of $\sigma$. -/
def minRank (P : YoungDiagramPair) : ℕ :=
  P.barred.colLen 0 + P.ordinary.colLen 0

theorem minRank_def (P : YoungDiagramPair) :
    P.minRank = P.barred.colLen 0 + P.ordinary.colLen 0 := by rfl

@[simp]
theorem minRank_mk (ρ σ : YoungDiagram) :
    (⟨ρ, σ⟩ : YoungDiagramPair).minRank = ρ.colLen 0 + σ.colLen 0 := by rfl

@[simp]
theorem minRank_trivial : trivial.minRank = 0 := by
  simp [minRank_def]

/-- Conjugate (contragredient) Young diagram pair $\overline{(\overline{\rho}, \sigma)} =
(\overline{\sigma}, \rho)$. -/
def conj (P : YoungDiagramPair) : YoungDiagramPair :=
  ⟨P.ordinary, P.barred⟩

theorem conj_def (P : YoungDiagramPair) : P.conj = ⟨P.ordinary, P.barred⟩ := by rfl

@[simp]
theorem barred_conj (P : YoungDiagramPair) : P.conj.barred = P.ordinary := by rfl

@[simp]
theorem ordinary_conj (P : YoungDiagramPair) : P.conj.ordinary = P.barred := by rfl

@[simp]
theorem conj_conj (P : YoungDiagramPair) : P.conj.conj = P := by
  ext <;> simp

@[simp]
theorem minRank_conj (P : YoungDiagramPair) : P.conj.minRank = P.minRank := by
  simp [minRank_def, Nat.add_comm]

/-- Fixed-$N$ ordinary Young diagram image of a pair $(\overline{\rho}, \sigma)$ (Section 4):
obtained by mapping $\overline{\rho}$ to `barredDiagram N ρ` and attaching $\sigma$ on the right.
For $N \ge N_{\min}$, the top $\ell(\sigma)$ rows of `barredDiagram N ρ` have full width $\rho_0$,
so $\sigma$ attaches cleanly to the right of columns $0, \dots, \rho_0 - 1$. -/
def toYoungDiagram (N : ℕ) (P : YoungDiagramPair) : YoungDiagram where
  cells := (Finset.range N).biUnion fun i ↦
    ({i} : Finset ℕ) ×ˢ
      Finset.range ((barredDiagram N P.barred).rowLen i + P.ordinary.rowLen i)
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton] at hmem ⊢
    obtain ⟨_, hi₁, rfl, hj₁⟩ := hmem
    refine ⟨i₂, by omega, rfl, lt_of_le_of_lt hj (lt_of_lt_of_le hj₁ (Nat.add_le_add
      ((barredDiagram N P.barred).rowLen_anti i₂ i₁ hi) (P.ordinary.rowLen_anti i₂ i₁ hi)))⟩

@[simp]
theorem mem_toYoungDiagram {N : ℕ} {P : YoungDiagramPair} {i j : ℕ} :
    (i, j) ∈ P.toYoungDiagram N ↔
      i < N ∧ j < (barredDiagram N P.barred).rowLen i + P.ordinary.rowLen i := by
  simp [← YoungDiagram.mem_cells, toYoungDiagram]

theorem rowLen_toYoungDiagram (N : ℕ) (P : YoungDiagramPair) (i : ℕ) :
    (P.toYoungDiagram N).rowLen i =
      if i < N then (barredDiagram N P.barred).rowLen i + P.ordinary.rowLen i else 0 := by
  split_ifs with hi
  · refine le_antisymm ?_ (YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦
      mem_toYoungDiagram.mpr ⟨hi, hj⟩)
    by_contra hgt
    have hm : (i, (barredDiagram N P.barred).rowLen i + P.ordinary.rowLen i) ∈
        P.toYoungDiagram N := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    exact (lt_irrefl _) (mem_toYoungDiagram.mp hm).2
  · exact Nat.eq_zero_of_not_pos fun hpos ↦
      hi (mem_toYoungDiagram.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)).1

@[simp]
theorem rowLen_toYoungDiagram_of_lt {N : ℕ} (P : YoungDiagramPair) {i : ℕ} (hi : i < N) :
    (P.toYoungDiagram N).rowLen i =
      P.barred.rowLen 0 - P.barred.rowLen (N - 1 - i) + P.ordinary.rowLen i := by
  rw [rowLen_toYoungDiagram, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
    rowLen_barredDiagram_of_lt _ hi]

@[simp]
theorem rowLen_toYoungDiagram_of_le {N : ℕ} (P : YoungDiagramPair) {i : ℕ} (hi : N ≤ i) :
    (P.toYoungDiagram N).rowLen i = 0 := by
  rw [rowLen_toYoungDiagram, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hi))]

theorem colLen_zero_toYoungDiagram_le (N : ℕ) (P : YoungDiagramPair) :
    (P.toYoungDiagram N).colLen 0 ≤ N := by
  by_contra hgt
  have hm : (N, 0) ∈ P.toYoungDiagram N := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  exact (lt_irrefl N) (mem_toYoungDiagram.mp hm).1

@[simp]
theorem toYoungDiagram_trivial (N : ℕ) : trivial.toYoungDiagram N = ⊥ := by
  ext ⟨i, j⟩
  simp

/-- For $N \ge N_{\min}(\overline{\rho}, \sigma)$, the columns of `P.toYoungDiagram N` concatenate
the $N$-dependent columns of `barredDiagram N ρ` on the left ($j < \rho_0$, of length
$N - \rho'_{\rho_0 - 1 - j}$) with the $N$-independent columns of $\sigma$ on the right
($j \ge \rho_0$, of length $\sigma'_{j - \rho_0}$). -/
theorem colLen_toYoungDiagram {N : ℕ} {P : YoungDiagramPair} (hN : P.minRank ≤ N) (j : ℕ) :
    (P.toYoungDiagram N).colLen j =
      if j < P.barred.rowLen 0 then N - P.barred.colLen (P.barred.rowLen 0 - 1 - j)
      else P.ordinary.colLen (j - P.barred.rowLen 0) := by
  have hmin : P.barred.colLen 0 + P.ordinary.colLen 0 ≤ N := hN
  split_ifs with hj
  · have hpos : 0 < P.barred.colLen (P.barred.rowLen 0 - 1 - j) :=
      YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr
          (by omega : P.barred.rowLen 0 - 1 - j < P.barred.rowLen 0))
    have hcol_le : P.barred.colLen (P.barred.rowLen 0 - 1 - j) ≤ P.barred.colLen 0 :=
      P.barred.colLen_anti 0 _ (Nat.zero_le _)
    refine le_antisymm ?_ ?_
    · by_contra hgt
      set i₀ := N - P.barred.colLen (P.barred.rowLen 0 - 1 - j)
      have hi₀_lt : i₀ < N := by omega
      have hm : (i₀, j) ∈ P.toYoungDiagram N := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      rw [mem_toYoungDiagram, rowLen_barredDiagram_of_lt _ hi₀_lt] at hm
      have hord0 : P.ordinary.rowLen i₀ = 0 :=
        P.ordinary.rowLen_eq_zero_of_colLen_le (by omega)
      have hbar_in : (N - 1 - i₀, P.barred.rowLen 0 - 1 - j) ∈ P.barred :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hbar_row := YoungDiagram.mem_iff_lt_rowLen.mp hbar_in
      omega
    · by_cases hzero : N - P.barred.colLen (P.barred.rowLen 0 - 1 - j) = 0
      · omega
      · set i₁ := N - P.barred.colLen (P.barred.rowLen 0 - 1 - j) - 1
        have hi₁_lt : i₁ < N := by omega
        have hnot_in : (N - 1 - i₁, P.barred.rowLen 0 - 1 - j) ∉ P.barred := by
          rw [YoungDiagram.mem_iff_lt_colLen]; omega
        have hbar_le : P.barred.rowLen (N - 1 - i₁) ≤ P.barred.rowLen 0 - 1 - j :=
          not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot_in)
        have hm : (i₁, j) ∈ P.toYoungDiagram N := by
          rw [mem_toYoungDiagram, rowLen_barredDiagram_of_lt _ hi₁_lt]
          exact ⟨hi₁_lt, by omega⟩
        have hlt := YoungDiagram.mem_iff_lt_colLen.mp hm
        omega
  · have hj_ge : P.barred.rowLen 0 ≤ j := not_lt.mp hj
    refine le_antisymm ?_ ?_
    · by_contra hgt
      set i₀ := P.ordinary.colLen (j - P.barred.rowLen 0)
      have hm : (i₀, j) ∈ P.toYoungDiagram N := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      rw [mem_toYoungDiagram, rowLen_barredDiagram_of_lt _ hm.1] at hm
      have hnot_ord : (i₀, j - P.barred.rowLen 0) ∉ P.ordinary := by
        rw [YoungDiagram.mem_iff_lt_colLen]; omega
      have hord_le : P.ordinary.rowLen i₀ ≤ j - P.barred.rowLen 0 :=
        not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot_ord)
      omega
    · by_cases hzero : P.ordinary.colLen (j - P.barred.rowLen 0) = 0
      · omega
      · set i₁ := P.ordinary.colLen (j - P.barred.rowLen 0) - 1
        have hin_ord : (i₁, j - P.barred.rowLen 0) ∈ P.ordinary :=
          YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have hi₁_ord_col : i₁ < P.ordinary.colLen 0 :=
          YoungDiagram.lt_colLen_zero_of_mem hin_ord
        have hi₁_lt : i₁ < N := by omega
        have hbar_zero : P.barred.rowLen (N - 1 - i₁) = 0 :=
          P.barred.rowLen_eq_zero_of_colLen_le (by omega)
        have hord_gt : j - P.barred.rowLen 0 < P.ordinary.rowLen i₁ :=
          YoungDiagram.mem_iff_lt_rowLen.mp hin_ord
        have hm : (i₁, j) ∈ P.toYoungDiagram N := by
          rw [mem_toYoungDiagram, rowLen_barredDiagram_of_lt _ hi₁_lt, hbar_zero]
          exact ⟨hi₁_lt, by omega⟩
        have hlt := YoungDiagram.mem_iff_lt_colLen.mp hm
        omega

/-- The composite dominant weight $[\sigma, \rho]_N \in X^+(T_N)$ of $\mathrm{GL}(N, \mathbb{C})$
and $\mathrm{U}(N)$ labeled by the Young diagram pair $P = (\overline{\rho}, \sigma)$ for
$N \ge N_{\min}(P)$ (Appendix A). -/
def toDominantWeight (N : ℕ) (P : YoungDiagramPair) (hN : P.minRank ≤ N) : DominantWeight N :=
  DominantWeight.composite N P.ordinary P.barred 0 (by rw [minRank_def] at hN; omega)

theorem toDominantWeight_apply (N : ℕ) (P : YoungDiagramPair) (hN : P.minRank ≤ N) (i : Fin N) :
    (P.toDominantWeight N hN).1 i =
      (P.ordinary.rowLen i : ℤ) - (P.barred.rowLen (N - 1 - i) : ℤ) := by
  rw [toDominantWeight, DominantWeight.composite_apply_eq_add_sub, add_zero]

/-- Contragredient duality on `GL(N)` dominant weights matches conjugation of Young diagram
pairs: $(\overline{\rho}, \sigma)^* = (\overline{\sigma}, \rho)$. -/
@[simp]
theorem dual_toDominantWeight (N : ℕ) (P : YoungDiagramPair) (hN : P.minRank ≤ N) :
    (P.toDominantWeight N hN).dual =
      P.conj.toDominantWeight N (by rwa [minRank_conj]) := by
  simp [toDominantWeight, DominantWeight.dual_composite]

/-- Determinant shift connecting the $\mathrm{GL}(N)$ weight `P.toDominantWeight N hN` and the
ordinary Young diagram weight `weightOfShape N (P.toYoungDiagram N)` (Appendix A): replacing the
$\rho_0$ barred columns by ordinary columns multiplies by $(\det g)^{\rho_0}$. -/
theorem weightOfShape_toYoungDiagram {N : ℕ} (P : YoungDiagramPair) (hN : P.minRank ≤ N) :
    weightOfShape N (P.toYoungDiagram N) =
      (P.toDominantWeight N hN).shift (P.barred.rowLen 0 : ℤ) := by
  ext i
  have hi : (i : ℕ) < N := i.isLt
  have hle : P.barred.rowLen (N - 1 - i) ≤ P.barred.rowLen 0 :=
    P.barred.rowLen_anti 0 _ (Nat.zero_le _)
  rw [weightOfShape_apply, rowLen_toYoungDiagram_of_lt P hi, DominantWeight.shift_apply,
    toDominantWeight_apply]
  push_cast [Nat.cast_sub hle]
  ring

/-- When $\ell(\sigma) < N$ (which holds whenever $\rho \ne \emptyset$ and $N \ge N_{\min}$, or
whenever $N > N_{\min}$), `weightOfShape N (P.toYoungDiagram N)` is an $\mathrm{SU}(N)$-normalized
dominant weight (its last coordinate vanishes, so `P.toYoungDiagram N` has no columns of length
$N$). -/
theorem isSUDominantWeight_weightOfShape_toYoungDiagram {N : ℕ} {P : YoungDiagramPair}
    (hord : P.ordinary.colLen 0 < N) :
    IsSUDominantWeight N (weightOfShape N (P.toYoungDiagram N)) := by
  cases N with
  | zero => omega
  | succ m =>
    rw [isSUDominantWeight_succ_iff, weightOfShape_apply, Fin.val_last,
      rowLen_toYoungDiagram_of_lt P (Nat.lt_succ_self m),
      show m + 1 - 1 - m = 0 by omega, Nat.sub_self, zero_add,
      P.ordinary.rowLen_eq_zero_of_colLen_le (Nat.le_of_lt_succ hord), Nat.cast_zero]

/-- For every $N \ge N_{\min}(P)$, the $\mathrm{SU}(N)$ character of the fixed-$N$ ordinary Young
diagram `P.toYoungDiagram N` agrees with the $\mathrm{SU}(N)$ character of the composite rational
Weyl representation `P.toDominantWeight N hN`. -/
theorem specialUnitaryWeylChar_toYoungDiagram {N : ℕ} (P : YoungDiagramPair) (hN : P.minRank ≤ N) :
    specialUnitaryWeylChar N (weightOfShape N (P.toYoungDiagram N)) =
      specialUnitaryWeylChar N (P.toDominantWeight N hN) := by
  rw [weightOfShape_toYoungDiagram P hN, specialUnitaryWeylChar_shift]

/-- Concrete check of eqs. (4.1)–(4.2): for
$P = (\overline{(2, 1)}, (1, 1))$, $N_{\min}(P) = 4$, `P.toYoungDiagram 4` has row lengths
$(3, 3, 1, 0)$, and `P.toYoungDiagram 5` has row lengths $(3, 3, 2, 1, 0)$. -/
theorem toYoungDiagram_example_four_five :
    let ρ := YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let σ := YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let P : YoungDiagramPair := ⟨ρ, σ⟩
    P.minRank = 4 ∧
      P.toYoungDiagram 4 =
        YoungDiagram.ofRowLensFin ![3, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      P.toYoungDiagram 5 =
        YoungDiagram.ofRowLensFin ![3, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  dsimp only
  set ρ := YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set σ := YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set τ4 := YoungDiagram.ofRowLensFin ![3, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set τ5 := YoungDiagram.ofRowLensFin ![3, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hρ0 : ρ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hρ1 : ρ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hρ_ge : ∀ i ≥ 2, ρ.rowLen i = 0 := fun i hi ↦
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hσ0 : σ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hσ1 : σ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hσ_ge : ∀ i ≥ 2, σ.rowLen i = 0 := fun i hi ↦
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hτ4_0 : τ4.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hτ4_1 : τ4.rowLen 1 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hτ4_2 : τ4.rowLen 2 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 2
  have hτ4_ge : ∀ i ≥ 3, τ4.rowLen i = 0 := fun i hi ↦
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hτ5_0 : τ5.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hτ5_1 : τ5.rowLen 1 = 3 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hτ5_2 : τ5.rowLen 2 = 2 := YoungDiagram.rowLen_ofRowLensFin _ _ 2
  have hτ5_3 : τ5.rowLen 3 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 3
  have hτ5_ge : ∀ i ≥ 4, τ5.rowLen i = 0 := fun i hi ↦
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi
  have hρ_col0 : ρ.colLen 0 = 2 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
  have hσ_col0 : σ.colLen 0 = 2 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
  refine ⟨by simp [minRank_def, hρ_col0, hσ_col0], ?_, ?_⟩
  · apply YoungDiagram.rowLen_injective; ext i
    by_cases hi : i < 4
    · rw [rowLen_toYoungDiagram_of_lt _ hi]
      interval_cases i <;>
        simp [hρ0, hρ1, hρ_ge 2 le_rfl, hρ_ge 3 (by omega), hσ0, hσ1, hσ_ge 2 le_rfl,
          hσ_ge 3 (by omega), hτ4_0, hτ4_1, hτ4_2, hτ4_ge 3 le_rfl]
    · rw [rowLen_toYoungDiagram_of_le _ (not_lt.mp hi), hτ4_ge i (by omega)]
  · apply YoungDiagram.rowLen_injective; ext i
    by_cases hi : i < 5
    · rw [rowLen_toYoungDiagram_of_lt _ hi]
      interval_cases i <;>
        simp [hρ0, hρ1, hρ_ge 2 le_rfl, hρ_ge 3 (by omega), hρ_ge 4 (by omega),
          hσ0, hσ1, hσ_ge 2 le_rfl, hσ_ge 3 (by omega), hσ_ge 4 (by omega),
          hτ5_0, hτ5_1, hτ5_2, hτ5_3, hτ5_ge 4 le_rfl]
    · rw [rowLen_toYoungDiagram_of_le _ (not_lt.mp hi), hτ5_ge i (by omega)]


end YoungDiagramPair

end Papers.arxiv_2507_22981
