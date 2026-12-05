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

public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import Papers.arxiv_2507_22981.Defs
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.LittlewoodRichardson

/-!
# Column-Wise Multiplication of Young Diagrams

Formalizes Section 3 and Appendix B of *An $N$-independent tensor decomposition for
$\mathrm{SU}(N)$*
(`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl, and Bernanda Telalovic under standard
Lean axioms: Algorithms 1 and 2, Littlewood–Richardson symmetry and transposition, the Appendix B
transposition loop, and the octet benchmark.

## Main declarations

* `Papers.arxiv_2507_22981.RowMultTableau`, `rowMultTableauEquivLR`,
  `natCard_rowMultTableau_eq_lrTableau`, `specialUnitaryWeylChar_mul_eq_sum_lrTableau`:
  row-wise multiplication (Algorithm 1) and $\mathrm{SU}(N)$ character decomposition.
* `Papers.arxiv_2507_22981.natCard_lrTableau_comm`, `natCard_lrTableau_transpose`:
  Littlewood–Richardson symmetry and transposition invariance (eq. 3.5).
* `Papers.arxiv_2507_22981.ColSkewTableau`, `ColMultTableau`,
  `colMultTableauEquivTransposeLR`, `natCard_colMultTableau_eq_lrTableau`,
  `omega_mul_stableSchur_shapePartition`, `specialUnitaryWeylChar_mul_eq_sum_colMultTableau`:
  column-wise semitableaux (Algorithm 2), $\omega$-involution transposition loop (Appendix B),
  and finite-$N$ $\mathrm{SU}(N)$ decomposition.
* `Papers.arxiv_2507_22981.sec3_transpose_example`, `appendixB_transpose_example`,
  `octet_colSeq_admissibility`, `octet_colMultTableau_counts`, `octet_suThree_decomposition`:
  Section 3 / Appendix B transposition checks and the $(2, 1) \otimes (2, 1)$ octet benchmark.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 3: Algorithms 1 and 2, eqs.
    `\label{eq:transposed-LR-numbers}` and `\label{eq:octet_mult}`.
  - Appendix B: transposition diagram
    `\label{eq:transposition_loop}` and `appendixB_transpose_example`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2507_22981
open Finset MvPolynomial TauCeti
open YoungDiagram (ofPartition card_ofPartition ofRowLensFin mem_transpose rowLen_transpose
  colLen_transpose card_transpose transpose_mono transpose_le_iff mem_iff_lt_rowLen
  mem_iff_lt_colLen ofPartition_toPartition colLen_ofRowLensFin)

section RowMultiplication
private theorem exists_prefix_filter {α : Type*} (P : α → Bool) :
    ∀ {w p : List α}, p <+: w.filter P → ∃ q : List α, q <+: w ∧ p = q.filter P
  | _, [], _ => ⟨[], List.nil_prefix, rfl⟩
  | [], _ :: _, hp => by simp [List.filter] at hp
  | a :: w, b :: p, hp => by
    by_cases hPa : P a = true
    · rw [List.filter_cons_of_pos hPa, List.cons_prefix_cons] at hp
      obtain ⟨hab, hp'⟩ := hp; subst b; obtain ⟨q, hq, rfl⟩ := exists_prefix_filter P hp'
      exact ⟨a :: q, List.cons_prefix_cons.mpr ⟨rfl, hq⟩, (List.filter_cons_of_pos hPa).symm⟩
    · rw [List.filter_cons_of_neg hPa] at hp; obtain ⟨q, hq, hqp⟩ := exists_prefix_filter P hp
      exact ⟨a :: q, List.cons_prefix_cons.mpr ⟨rfl, hq⟩,
        hqp.trans (List.filter_cons_of_neg hPa).symm⟩
private theorem count_filter_lt_of_lt {w : List ℕ} {a m : ℕ} (ham : a < m) :
    (w.filter (· < m)).count a = w.count a := by
  simp only [List.count_eq_countP, List.countP_filter]
  exact List.countP_congr fun _ _ ↦ by simp; omega
theorem isAdmissibleSeq_iff_forall_take {α : Type*} [LT α] [DecidableEq α] {w : List α} :
    IsAdmissibleSeq w ↔ ∀ j ∈ w, ∀ k ∈ w, j < k →
      ∀ m ∈ List.range (w.length + 1), (w.take m).count k ≤ (w.take m).count j := by
  rw [isAdmissibleSeq_iff]
  exact ⟨fun h j hj k hk hjk m _ ↦ h j k hjk hj hk (w.take m) (List.take_prefix m w),
    fun h j k hjk hj hk p hp ↦ List.prefix_iff_eq_take.mp hp ▸
      h j hj k hk hjk p.length (List.mem_range.mpr (Nat.lt_succ_of_le hp.length_le))⟩
theorem IsAdmissibleSeq.filter_lt {w : List ℕ} (hw : IsAdmissibleSeq w) (m : ℕ) :
    IsAdmissibleSeq (w.filter (· < m)) := by
  rw [isAdmissibleSeq_iff] at hw ⊢; intro j k hjk hj hk p hp; rw [List.mem_filter] at hj hk
  obtain ⟨q, hq, rfl⟩ := exists_prefix_filter (· < m) hp
  rw [count_filter_lt_of_lt (of_decide_eq_true hk.2),
    count_filter_lt_of_lt (of_decide_eq_true hj.2)]; exact hw j k hjk hj.1 hk.1 q hq
theorem isAdmissibleSeq_iff_forall_filter_lt {w : List ℕ} {M : ℕ} (hM : ∀ x ∈ w, x < M) :
    IsAdmissibleSeq w ↔ ∀ m ≤ M, IsAdmissibleSeq (w.filter (· < m)) :=
  ⟨fun hw m _ ↦ hw.filter_lt m, fun h ↦ by
    simpa [List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hM x hx)] using h M le_rfl⟩
/-- When `⇑T.content = μ.rowLen`, admissibility of `T.readingWord` matches `IsLatticeWord`. -/
theorem isAdmissibleSeq_readingWord_iff_isLatticeWord {lam ν μ : YoungDiagram}
    (T : SkewSemistandardYoungTableau lam ν) (hcont : ⇑T.content = μ.rowLen) :
    IsAdmissibleSeq T.readingWord ↔ T.readingWord.IsLatticeWord := by
  refine isAdmissibleSeq_iff_isLatticeWord fun k hk j hjk ↦ List.count_pos_iff.mp ?_
  have hpos_k : 0 < μ.rowLen k := by
    rw [← congrFun hcont k, ← T.count_readingWord k]; exact List.count_pos_iff.mpr hk
  rw [T.count_readingWord j, congrFun hcont j]; exact hpos_k.trans_le (μ.rowLen_anti j k hjk.le)
/-- **Row-multiplication semitableau** (Algorithm 1). -/
abbrev RowMultTableau (lam ν μ : YoungDiagram) : Type :=
  {T : SkewSemistandardYoungTableau lam ν //
    ⇑T.content = μ.rowLen ∧ IsAdmissibleSeq T.readingWord}
/-- Equivalence between Algorithm 1 semitableaux and `TauCeti.LRTableau`. -/
def rowMultTableauEquivLR (lam ν μ : YoungDiagram) :
    RowMultTableau lam ν μ ≃ LRTableau lam ν μ :=
  { toFun := fun T ↦
      ⟨T.1, T.2.1, (isAdmissibleSeq_readingWord_iff_isLatticeWord T.1 T.2.1).mp T.2.2⟩
    invFun := fun T ↦
      ⟨T.1, T.2.1, (isAdmissibleSeq_readingWord_iff_isLatticeWord T.1 T.2.1).mpr T.2.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
@[simp] theorem coe_rowMultTableauEquivLR {lam ν μ : YoungDiagram} (T : RowMultTableau lam ν μ) :
    (rowMultTableauEquivLR lam ν μ T).1 = T.1 := by rfl
@[simp] theorem coe_rowMultTableauEquivLR_symm {lam ν μ : YoungDiagram} (T : LRTableau lam ν μ) :
    ((rowMultTableauEquivLR lam ν μ).symm T).1 = T.1 := by rfl
/-- Finiteness of row-multiplication semitableaux. -/
instance instFiniteRowMultTableau (lam ν μ : YoungDiagram) : Finite (RowMultTableau lam ν μ) :=
  Finite.of_equiv _ (rowMultTableauEquivLR lam ν μ).symm
/-- **Algorithm 1**: row count equals LR count. -/
theorem natCard_rowMultTableau_eq_lrTableau (lam ν μ : YoungDiagram) :
    Nat.card (RowMultTableau lam ν μ) = Nat.card (LRTableau lam ν μ) :=
  Nat.card_congr (rowMultTableauEquivLR lam ν μ)
theorem nonempty_equiv_tprod_weylRepOfShape_lr (N : ℕ) (lam μ : YoungDiagram) :
    Nonempty (Representation.Equiv ((weylRepOfShape ℂ N lam).tprod (weylRepOfShape ℂ N μ))
      (Representation.directSum fun p : Σ ν : {ν : (lam.card + μ.card).Partition //
        (ofPartition ν).colLen 0 ≤ N}, LRTableau lam (ofPartition ν.1) μ ↦
          weylRepOfShape ℂ N (ofPartition p.1.1))) :=
  nonempty_equiv_tprod_weylRepOfShape_lrTableau N lam μ
/-- **Finite-`N` `SU(N)` character product rule**. -/
theorem specialUnitaryWeylChar_mul_eq_sum_lrTableau {N : ℕ} {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ N) (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (weightOfShape N lam) V *
        specialUnitaryWeylChar N (weightOfShape N μ) V =
      ∑ ν : {ν : (lam.card + μ.card).Partition // (ofPartition ν).colLen 0 ≤ N},
        (Nat.card (LRTableau lam (ofPartition ν.1) μ) : ℂ) *
          specialUnitaryWeylChar N (weightOfShape N (ofPartition ν.1)) V := by
  simp only [specialUnitaryWeylChar_eq_unitaryWeylChar]
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom (suToUHom N V)
  have hchar : ∀ {γ : YoungDiagram}, γ.colLen 0 ≤ N → unitaryWeylChar N (weightOfShape N γ)
      (suToUHom N V) = eval (fun i ↦ ((Circle.toUnits (z i) : ℂˣ) : ℂ))
        (diagramSchurPoly N ℂ γ) := fun hγ ↦ by
    rw [(isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz, unitaryWeylChar_apply,
      toUnits_unitaryTorusHom, char_rationalWeylRep_weightOfShape_diagonal ℂ N hγ,
      char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  rw [hchar hlam, hchar hμ, ← eval_mul,
    diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    sum_nsmul_diagramSchurPoly_eq_sum_colLen_le, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_nsmul, nsmul_eq_mul, hchar ν.2]
/-- Omitting columns of length `N` preserves the `SU(N)` Weyl character (Section 3, L481–482). -/
theorem specialUnitaryWeylChar_detShiftShape_eq (N : ℕ) (ν : YoungDiagram) :
    specialUnitaryWeylChar N (weightOfShape N (weightOfShape N ν).detShiftShape) =
      specialUnitaryWeylChar N (weightOfShape N ν) := by
  rw [DominantWeight.weightOfShape_detShiftShape, specialUnitaryWeylChar_shift]
end RowMultiplication

section LRTranspose
theorem le_outer_of_lrTableau {inner outer μ : YoungDiagram} (T : LRTableau inner outer μ) :
    μ ≤ outer := by
  rintro ⟨r, c⟩ hrc; rw [mem_iff_lt_rowLen] at hrc ⊢
  have hS := (SkewSemistandardYoungTableau.content_apply T.1 r).symm.trans (congrFun T.2.1 r)
  refine hrc.trans_le (hS.symm.le.trans ((Finset.card_le_card_of_injOn Prod.snd
    (fun ⟨i, j⟩ hp ↦ ?_) (by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq; cases heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff,
        YoungDiagram.mem_cells] at h₁ h₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      exacts [absurd (T.1.col_strict hlt h₁.1.2 h₂.1.1) (by omega), rfl,
        absurd (T.1.col_strict hgt h₂.1.2 h₁.1.1) (by omega)])).trans (Finset.card_range _).le))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells] at hp
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (mem_iff_lt_rowLen.mp
    (outer.up_left_mem (hp.2 ▸ T.entry_le i j) le_rfl hp.1.1)))
theorem colLen_zero_le_add_of_lrTableau {lam ν μ : YoungDiagram} (T : LRTableau lam ν μ) :
    ν.colLen 0 ≤ lam.colLen 0 + μ.colLen 0 := by
  by_contra hgt
  have hstep : ∀ d, lam.colLen 0 + d < ν.colLen 0 → d ≤ T.1 (lam.colLen 0 + d) 0 := fun d ↦ by
    induction d with | zero => exact fun _ ↦ Nat.zero_le _ | succ d ih => ?_
    intro hlt; have := ih (by omega)
    have := T.1.col_strict (j := 0) (Nat.lt_add_one (lam.colLen 0 + d))
      (by rw [mem_iff_lt_colLen]; omega) (mem_iff_lt_colLen.mpr (by omega))
    rw [show lam.colLen 0 + (d + 1) = (lam.colLen 0 + d) + 1 by omega]; omega
  set r := ν.colLen 0 - 1
  have hlt := T.1.apply_lt_colLen_zero_of_content_le (i := r) (j := 0)
    (fun k ↦ (congrFun T.2.1 k).le)
    (by rw [← not_lt, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]; omega)
    (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega)))
  have hge := hstep (r - lam.colLen 0) (by omega)
  rw [show lam.colLen 0 + (r - lam.colLen 0) = r by omega] at hge; omega
private theorem of_stableSchur_eq {n : ℕ} (κ : n.Partition) (γ : YoungDiagram)
    (h : ofPartition κ = γ) :
    (DirectSum.of (fun m ↦ stableSymmetricSubmodule ℤ m) n (stableSchur ℤ κ) :
      SymmetricFunction ℤ) = DirectSum.of _ γ.card (stableSchur ℤ (shapePartition γ)) :=
  SymmetricFunction.ext_specialization fun d ↦ by
    rw [SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
      schurPoly_eq_rename, schurPoly_fin_shapePartition, h, rename_diagramSchurPoly]
private theorem hallInner_skewSchur_shapePartition {lam ν μ : YoungDiagram}
    (hle : lam ≤ ν) (hcard : μ.card = ν.card - lam.card) :
    SymmetricFunction.hallInner ℤ (DirectSum.of _ (ν.card - lam.card) (stableSkewSchur ℤ lam ν))
        (DirectSum.of _ μ.card (stableSchur ℤ (shapePartition μ))) =
      (Nat.card (LRTableau lam ν μ) : ℤ) := by
  rw [← of_stableSchur_eq (μ.toPartition hcard) μ (ofPartition_toPartition hcard),
    SymmetricFunction.hallInner_of_same, stableHallInner_stableSchur_right,
    stableSchurBasis_repr_stableSkewSchur hle, ofPartition_toPartition hcard]
private theorem omega_schur_int (μ : YoungDiagram) :
    SymmetricFunction.omega ℤ (DirectSum.of _ μ.card (stableSchur ℤ (shapePartition μ))) =
      DirectSum.of _ μ.transpose.card (stableSchur ℤ (shapePartition μ.transpose)) := by
  rw [SymmetricFunction.omega_of_stableSchur]
  exact of_stableSchur_eq _ _ ((YoungDiagram.ofPartition_conjugate _).trans
    (congrArg _ (ofPartition_shapePartition μ)))
private theorem lr0 {a b c : YoungDiagram} (h : IsEmpty (LRTableau a b c)) :
    Nat.card (LRTableau a b c) = 0 := @Nat.card_of_isEmpty _ h
/-- **Symmetry of Littlewood–Richardson numbers**: $c_{\lambda,\mu}^\nu = c_{\mu,\lambda}^\nu$. -/
theorem natCard_lrTableau_comm (lam ν μ : YoungDiagram) :
    Nat.card (LRTableau lam ν μ) = Nat.card (LRTableau μ ν lam) := by
  by_cases hlam : lam ≤ ν
  · by_cases hμ : μ ≤ ν
    · by_cases hcard : ν.card = lam.card + μ.card
      · refine Nat.cast_injective (R := ℤ) ?_
        rw [← hallInner_skewSchur_shapePartition hlam (by omega),
          ← hallInner_skewSchur_shapePartition hμ (by omega),
          SymmetricFunction.hallInner_of_stableSkewSchur_left hlam,
          SymmetricFunction.hallInner_of_stableSkewSchur_left hμ, mul_comm]
      · rw [lr0 (isEmpty_lrTableau_of_card_ne hcard),
          lr0 (isEmpty_lrTableau_of_card_ne (by omega))]
    · rw [lr0 ⟨fun T ↦ hμ (le_outer_of_lrTableau T)⟩, lr0 (isEmpty_lrTableau_of_not_le hμ)]
  · rw [lr0 (isEmpty_lrTableau_of_not_le hlam), lr0 ⟨fun T ↦ hlam (le_outer_of_lrTableau T)⟩]
/-- **Transposition invariance of LR numbers**. -/
theorem natCard_lrTableau_transpose (lam ν μ : YoungDiagram) :
    Nat.card (LRTableau lam.transpose ν.transpose μ.transpose) =
      Nat.card (LRTableau lam ν μ) := by
  by_cases hle : lam ≤ ν
  · by_cases hcard : ν.card = lam.card + μ.card
    · refine Nat.cast_injective (R := ℤ) ?_
      rw [← hallInner_skewSchur_shapePartition (transpose_mono hle)
          (by simp [card_transpose]; omega), ← hallInner_skewSchur_shapePartition hle (by omega),
        ← SymmetricFunction.omega_of_stableSkewSchur, ← omega_schur_int,
        SymmetricFunction.hallInner_omega]
    · rw [lr0 (isEmpty_lrTableau_of_card_ne (by simpa [card_transpose] using hcard)),
        lr0 (isEmpty_lrTableau_of_card_ne hcard)]
  · rw [lr0 (isEmpty_lrTableau_of_not_le (mt transpose_le_iff.mp hle)),
      lr0 (isEmpty_lrTableau_of_not_le hle)]
end LRTranspose

section ColumnMultiplication
private theorem range'_filter_lt {a b c : ℕ} (h₁ : a ≤ c) (h₂ : c ≤ a + b) :
    (List.range' a b).filter (· < c) = List.range' a (c - a) := by
  rw [show b = (c - a) + (a + b - c) by omega, ← List.range'_append, List.filter_append,
    List.filter_eq_self.mpr fun i hi ↦ by
      rw [List.mem_range'_1] at hi; exact decide_eq_true (by omega),
    List.filter_eq_nil_iff.mpr fun i hi ↦ by rw [List.mem_range'_1] at hi; simp; omega,
    List.append_nil]
/-- **Column-wise skew semitableau**. -/
structure ColSkewTableau (inner outer : YoungDiagram) where
  /-- Cell filling `0`-extended outside `outer \ inner`. -/
  entry : ℕ → ℕ → ℕ
  le : inner ≤ outer
  row_strict : ∀ {i j₁ j₂}, j₁ < j₂ → (i, j₁) ∉ inner → (i, j₂) ∈ outer → entry i j₁ < entry i j₂
  col_weak' : ∀ {i₁ i₂ j}, i₁ < i₂ → (i₁, j) ∉ inner → (i₂, j) ∈ outer → entry i₁ j ≤ entry i₂ j
  zeros_of_mem_inner : ∀ {i j : ℕ}, (i, j) ∈ inner → entry i j = 0
  zeros : ∀ {i j : ℕ}, (i, j) ∉ outer → entry i j = 0

namespace ColSkewTableau
variable {inner outer : YoungDiagram}
/-- Coercion of a `ColSkewTableau` to its cell-entry function. -/
instance instFunLike : FunLike (ColSkewTableau inner outer) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by cases T; cases T'; congr
@[simp] theorem entry_eq_coe (T : ColSkewTableau inner outer) : T.entry = ⇑T := by rfl
@[ext] theorem ext {T T' : ColSkewTableau inner outer} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun i ↦ funext (h i)
theorem row_weak_of_le (T : ColSkewTableau inner outer) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (h₂ : (i, j₂) ∈ outer) : T i j₁ ≤ T i j₂ :=
  hj.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ if h₁ : (i, j₁) ∈ inner then
    (T.zeros_of_mem_inner h₁).le.trans (Nat.zero_le _) else (T.row_strict hlt h₁ h₂).le
theorem col_weak_of_le (T : ColSkewTableau inner outer) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂)
    (h₂ : (i₂, j) ∈ outer) : T i₁ j ≤ T i₂ j :=
  hi.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ if h₁ : (i₁, j) ∈ inner then
    (T.zeros_of_mem_inner h₁).le.trans (Nat.zero_le _) else T.col_weak' hlt h₁ h₂
theorem entry_le_of_le (T : ColSkewTableau inner outer) {i₁ i₂ j₁ j₂ : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h₂ : (i₂, j₂) ∈ outer) : T i₁ j₁ ≤ T i₂ j₂ :=
  (T.row_weak_of_le hj (outer.up_left_mem hi le_rfl h₂)).trans (T.col_weak_of_le hi h₂)
/-- Content of `T`: `T.content k` counts skew cells labeled `k`. -/
noncomputable def content (T : ColSkewTableau inner outer) : ℕ →₀ ℕ :=
  ((outer.cells \ inner.cells).val.map fun c ↦ T c.1 c.2).toFinsupp
theorem content_def (T : ColSkewTableau inner outer) :
    T.content = ((outer.cells \ inner.cells).val.map fun c ↦ T c.1 c.2).toFinsupp := by rfl
theorem content_apply (T : ColSkewTableau inner outer) (k : ℕ) :
    T.content k = ((outer.cells \ inner.cells).filter fun c ↦ T c.1 c.2 = k).card := by
  rw [content, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]
/-- Entries of skew column `j` read bottom-to-top (Algorithm 2, step 2(c)). -/
def colReadingWordCol (T : ColSkewTableau inner outer) (j : ℕ) : List ℕ :=
  ((List.range' (inner.colLen j) (outer.colLen j - inner.colLen j)).map (fun i ↦ T i j)).reverse
theorem colReadingWordCol_def (T : ColSkewTableau inner outer) (j : ℕ) :
    T.colReadingWordCol j = ((List.range' (inner.colLen j)
      (outer.colLen j - inner.colLen j)).map (fun i ↦ T i j)).reverse := by rfl
/-- **Column-reading sequence** of `T`: bottom-to-top per column, left-to-right across columns. -/
def colReadingWord (T : ColSkewTableau inner outer) : List ℕ :=
  (List.range (outer.rowLen 0)).flatMap T.colReadingWordCol
theorem colReadingWord_def (T : ColSkewTableau inner outer) :
    T.colReadingWord = (List.range (outer.rowLen 0)).flatMap T.colReadingWordCol := by rfl
/-- **Transposition equivalence** $\mathcal{T}$ swapping `(i, j) ↔ (j, i)`. -/
def transposeEquiv (inner outer : YoungDiagram) : ColSkewTableau inner outer ≃
    SkewSemistandardYoungTableau inner.transpose outer.transpose where
  toFun T :=
    { entry := fun i j ↦ T j i, le := transpose_mono T.le
      row_weak' := fun hj h₁ h₂ ↦ T.col_weak' hj (mem_transpose.not.mp h₁) (mem_transpose.mp h₂)
      col_strict' := fun hi h₁ h₂ ↦
        T.row_strict hi (mem_transpose.not.mp h₁) (mem_transpose.mp h₂)
      zeros_inner' := fun h ↦ T.zeros_of_mem_inner (mem_transpose.mp h)
      zeros' := fun h ↦ T.zeros (mem_transpose.not.mp h) }
  invFun S :=
    { entry := fun i j ↦ S j i, le := transpose_le_iff.mp S.le
      row_strict := fun hj h₁ h₂ ↦
        S.col_strict hj (mem_transpose.not.mpr h₁) (mem_transpose.mpr h₂)
      col_weak' := fun hi _ h₂ ↦ S.row_weak hi (mem_transpose.mpr h₂)
      zeros_of_mem_inner := fun h ↦ S.zeros_of_mem_inner (mem_transpose.mpr h)
      zeros := fun h ↦ S.zeros (mem_transpose.not.mpr h) }
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := SkewSemistandardYoungTableau.ext fun _ _ ↦ rfl
@[simp] theorem transposeEquiv_apply (T : ColSkewTableau inner outer) (i j : ℕ) :
    transposeEquiv inner outer T i j = T j i := by rfl
@[simp] theorem transposeEquiv_symm_apply
    (S : SkewSemistandardYoungTableau inner.transpose outer.transpose) (i j : ℕ) :
    (transposeEquiv inner outer).symm S i j = S j i := by rfl
@[simp] theorem rowReadingWord_transposeEquiv (T : ColSkewTableau inner outer) (j : ℕ) :
    (transposeEquiv inner outer T).rowReadingWord j = T.colReadingWordCol j := by
  simp [SkewSemistandardYoungTableau.rowReadingWord_def, colReadingWordCol_def, rowLen_transpose]
@[simp] theorem readingWord_transposeEquiv (T : ColSkewTableau inner outer) :
    (transposeEquiv inner outer T).readingWord = T.colReadingWord := by
  rw [SkewSemistandardYoungTableau.readingWord_def, colReadingWord_def, colLen_transpose]
  exact List.flatMap_congr fun j _ ↦ rowReadingWord_transposeEquiv T j
@[simp] theorem content_transposeEquiv (T : ColSkewTableau inner outer) :
    (transposeEquiv inner outer T).content = T.content := by
  ext k; rw [SkewSemistandardYoungTableau.content_apply, content_apply]
  refine Finset.card_nbij Prod.swap (fun c hc ↦ ?_) Prod.swap_injective.injOn (fun c hc ↦ ?_)
  · simpa [Finset.mem_filter, Finset.mem_sdiff, mem_transpose] using hc
  · exact ⟨c.swap, by simpa [Finset.mem_filter, Finset.mem_sdiff, mem_transpose,
      Prod.swap_swap] using hc, Prod.swap_swap c⟩
@[simp] theorem count_colReadingWord (T : ColSkewTableau inner outer) (k : ℕ) :
    T.colReadingWord.count k = T.content k := by
  rw [← readingWord_transposeEquiv, SkewSemistandardYoungTableau.count_readingWord,
    content_transposeEquiv]
/-- Intermediate Young diagram after appending columns `0, …, m - 1` in `T`. -/
def stepShape (T : ColSkewTableau inner outer) (m : ℕ) : YoungDiagram where
  cells := inner.cells ∪ outer.cells.filter fun c ↦ T c.1 c.2 < m
  isLowerSet := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hc₂ ↦ by
    simp only [Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_ofPred_eq,
      YoungDiagram.mem_cells] at hc₂ ⊢
    exact hc₂.imp (inner.up_left_mem hi hj) fun ⟨hout, hlt⟩ ↦
      ⟨outer.up_left_mem hi hj hout, (T.entry_le_of_le hi hj hout).trans_lt hlt⟩
@[simp] theorem mem_stepShape {T : ColSkewTableau inner outer} {m i j : ℕ} :
    (i, j) ∈ T.stepShape m ↔ (i, j) ∈ inner ∨ ((i, j) ∈ outer ∧ T i j < m) := by
  simp [← YoungDiagram.mem_cells, stepShape]
@[simp] theorem stepShape_zero (T : ColSkewTableau inner outer) : T.stepShape 0 = inner := by
  ext ⟨i, j⟩; simp
theorem inner_le_stepShape (T : ColSkewTableau inner outer) (m : ℕ) : inner ≤ T.stepShape m :=
  fun _ hc ↦ mem_stepShape.mpr (Or.inl hc)
theorem stepShape_le_outer (T : ColSkewTableau inner outer) (m : ℕ) : T.stepShape m ≤ outer :=
  fun _ hc ↦ (mem_stepShape.mp hc).elim (fun h ↦ T.le h) And.left
theorem stepShape_mono (T : ColSkewTableau inner outer) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    T.stepShape m₁ ≤ T.stepShape m₂ :=
  fun _ hc ↦ (mem_stepShape.mp hc).elim (fun h ↦ mem_stepShape.mpr (Or.inl h))
    fun ⟨ho, hlt⟩ ↦ mem_stepShape.mpr (Or.inr ⟨ho, hlt.trans_le hm⟩)
theorem rowLen_stepShape_succ_le (T : ColSkewTableau inner outer) (m i : ℕ) :
    (T.stepShape (m + 1)).rowLen i ≤ (T.stepShape m).rowLen i + 1 := by
  by_contra hgt; set r := (T.stepShape m).rowLen i
  have hn (k) (_ : r ≤ k) : (i, k) ∉ T.stepShape m := by rw [mem_iff_lt_rowLen]; omega
  have hin₁ : (i, r) ∉ inner := fun h ↦ hn r le_rfl (T.inner_le_stepShape m h)
  rcases mem_stepShape.mp (mem_iff_lt_rowLen.mpr (by omega :
      r < (T.stepShape (m + 1)).rowLen i)) with h | ⟨_, _⟩; · exact hin₁ h
  rcases mem_stepShape.mp (mem_iff_lt_rowLen.mpr (by omega :
      r + 1 < (T.stepShape (m + 1)).rowLen i)) with h | ⟨hout₂, hlt₂⟩
  · exact hn (r + 1) (Nat.le_succ r) (T.inner_le_stepShape m h)
  have hge₁ : m ≤ T i r := not_lt.mp fun h ↦ hn r le_rfl (mem_stepShape.mpr (Or.inr
    ⟨outer.up_left_mem le_rfl (Nat.le_succ r) hout₂, h⟩))
  have hlt : T i r < T i (r + 1) := T.row_strict (by omega) hin₁ hout₂; omega
theorem card_sdiff_stepShape_succ (T : ColSkewTableau inner outer) (m : ℕ) :
    ((T.stepShape (m + 1)).cells \ (T.stepShape m).cells).card = T.content m := by
  rw [content_apply]; refine congrArg Finset.card (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  simp only [Finset.mem_sdiff, Finset.mem_filter, YoungDiagram.mem_cells, mem_stepShape]
  by_cases hi : (r, c) ∈ inner <;> by_cases ho : (r, c) ∈ outer <;> simp [hi, ho]; omega
private theorem ite_mem {P : Prop} [Decidable P] {a b : ℕ} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- Restriction of `T` to its `m`-th intermediate Young diagram `T.stepShape m`. -/
def restrictStep (T : ColSkewTableau inner outer) (m : ℕ) :
    ColSkewTableau inner (T.stepShape m) where
  entry i j := if (i, j) ∈ T.stepShape m then T i j else 0
  le := T.inner_le_stepShape m
  row_strict := fun hj h₁ h₂ ↦ by
    rw [ite_mem ((T.stepShape m).up_left_mem le_rfl hj.le h₂), ite_mem h₂]
    exact T.row_strict hj h₁ (T.stepShape_le_outer m h₂)
  col_weak' := fun hi h₁ h₂ ↦ by
    rw [ite_mem ((T.stepShape m).up_left_mem hi.le le_rfl h₂), ite_mem h₂]
    exact T.col_weak' hi h₁ (T.stepShape_le_outer m h₂)
  zeros_of_mem_inner := fun h ↦
    (ite_mem (T.inner_le_stepShape m h)).trans (T.zeros_of_mem_inner h)
  zeros := fun h ↦ ite_eq_right_iff.mpr fun hm ↦ absurd hm h
@[simp] theorem restrictStep_apply (T : ColSkewTableau inner outer) (m i j : ℕ) :
    T.restrictStep m i j = if (i, j) ∈ T.stepShape m then T i j else 0 := by rfl
theorem colReadingWord_restrictStep (T : ColSkewTableau inner outer) (m : ℕ) :
    (T.restrictStep m).colReadingWord = T.colReadingWord.filter (· < m) := by
  rw [← readingWord_transposeEquiv, ← SkewSemistandardYoungTableau.flatMap_range_rowReadingWord _
    ((colLen_transpose _ 0).le.trans (YoungDiagram.rowLen_le_of_le (T.stepShape_le_outer m) 0)),
    colReadingWord_def, List.filter_flatMap]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [rowReadingWord_transposeEquiv, colReadingWordCol_def, colReadingWordCol_def,
    List.filter_reverse, List.filter_map]
  have h₁ := YoungDiagram.colLen_le_of_le (T.inner_le_stepShape m) j
  have h₂ := YoungDiagram.colLen_le_of_le (T.stepShape_le_outer m) j
  have hf : (List.range' (inner.colLen j) (outer.colLen j - inner.colLen j)).filter
      ((· < m) ∘ fun i ↦ T i j) =
      List.range' (inner.colLen j) ((T.stepShape m).colLen j - inner.colLen j) := by
    refine (List.filter_congr fun i hi ↦ ?_).trans (range'_filter_lt h₁ (by omega))
    rw [List.mem_range'_1] at hi; simp only [Function.comp_apply]
    have hni : (i, j) ∉ inner := by rw [mem_iff_lt_colLen]; omega
    have ho : (i, j) ∈ outer := mem_iff_lt_colLen.mpr (by omega)
    exact decide_eq_decide.mpr
      ⟨fun hlt ↦ mem_iff_lt_colLen.mp (mem_stepShape.mpr (Or.inr ⟨ho, hlt⟩)),
       fun hc ↦ ((mem_stepShape.mp (mem_iff_lt_colLen.mpr hc)).resolve_left hni).2⟩
  rw [hf]; refine congrArg List.reverse (List.map_congr_left fun i hi ↦ ?_)
  rw [List.mem_range'_1] at hi; exact ite_mem (mem_iff_lt_colLen.mpr (by omega))
end ColSkewTableau

/-- **Column-multiplication semitableau** (Algorithm 2). -/
abbrev ColMultTableau (lam ν μ : YoungDiagram) : Type :=
  {T : ColSkewTableau lam ν // ⇑T.content = μ.colLen ∧ IsAdmissibleSeq T.colReadingWord}
/-- **Appendix B bijection** onto `LRTableau lam.transpose ν.transpose μ.transpose`. -/
def colMultTableauEquivTransposeLR (lam ν μ : YoungDiagram) :
    ColMultTableau lam ν μ ≃ LRTableau lam.transpose ν.transpose μ.transpose :=
  let e := ColSkewTableau.transposeEquiv lam ν
  { toFun := fun T ↦
      have hc : ⇑(e T.1).content = μ.transpose.rowLen := by
        rw [ColSkewTableau.content_transposeEquiv, T.2.1]
        exact funext fun k ↦ (rowLen_transpose μ k).symm
      ⟨e T.1, hc, by
        rw [← isAdmissibleSeq_readingWord_iff_isLatticeWord _ hc,
          ColSkewTableau.readingWord_transposeEquiv]; exact T.2.2⟩
    invFun := fun S ↦
      have hc : ⇑(e.symm S.1).content = μ.colLen := by
        rw [← ColSkewTableau.content_transposeEquiv, e.apply_symm_apply, S.2.1]
        exact funext μ.rowLen_transpose
      ⟨e.symm S.1, hc, by
        rw [← ColSkewTableau.readingWord_transposeEquiv, e.apply_symm_apply,
          isAdmissibleSeq_readingWord_iff_isLatticeWord S.1 S.2.1]; exact S.2.2⟩
    left_inv := fun T ↦ Subtype.ext (e.symm_apply_apply T.1)
    right_inv := fun S ↦ Subtype.ext (e.apply_symm_apply S.1) }
@[simp] theorem coe_colMultTableauEquivTransposeLR {lam ν μ : YoungDiagram}
    (T : ColMultTableau lam ν μ) : (colMultTableauEquivTransposeLR lam ν μ T).1 =
      ColSkewTableau.transposeEquiv lam ν T.1 := by rfl
/-- Finiteness of column-multiplication semitableaux. -/
instance instFiniteColMultTableau (lam ν μ : YoungDiagram) : Finite (ColMultTableau lam ν μ) :=
  Finite.of_equiv _ (colMultTableauEquivTransposeLR lam ν μ).symm
theorem ColMultTableau.card_eq {lam ν μ : YoungDiagram} (T : ColMultTableau lam ν μ) :
    ν.card = lam.card + μ.card := by
  simpa only [card_transpose] using (colMultTableauEquivTransposeLR lam ν μ T).card_eq
theorem natCard_colMultTableau_eq_transpose_lrTableau (lam ν μ : YoungDiagram) :
    Nat.card (ColMultTableau lam ν μ) =
      Nat.card (LRTableau lam.transpose ν.transpose μ.transpose) :=
  Nat.card_congr (colMultTableauEquivTransposeLR lam ν μ)
/-- **Algorithm 2**: column count equals LR count. -/
theorem natCard_colMultTableau_eq_lrTableau (lam ν μ : YoungDiagram) :
    Nat.card (ColMultTableau lam ν μ) = Nat.card (LRTableau lam ν μ) :=
  (natCard_colMultTableau_eq_transpose_lrTableau lam ν μ).trans
    (natCard_lrTableau_transpose lam ν μ)
theorem ColMultTableau.colLen_zero_le_add {lam ν μ : YoungDiagram} (T : ColMultTableau lam ν μ) :
    ν.colLen 0 ≤ lam.colLen 0 + μ.colLen 0 := by
  have hpos : 0 < Nat.card (LRTableau lam ν μ) := by
    rw [← natCard_colMultTableau_eq_lrTableau]; exact @Nat.card_pos _ ⟨T⟩ _
  exact colLen_zero_le_add_of_lrTableau (Nat.card_pos_iff.mp hpos).1.some
theorem natCard_colMultTableau_comm (lam ν μ : YoungDiagram) :
    Nat.card (ColMultTableau lam ν μ) = Nat.card (ColMultTableau μ ν lam) := by
  rw [natCard_colMultTableau_eq_lrTableau, natCard_colMultTableau_eq_lrTableau,
    natCard_lrTableau_comm]
/-- **Appendix B product transposition and loop**. -/
theorem omega_mul_stableSchur_shapePartition (lam μ : YoungDiagram) :
    let s := fun γ : YoungDiagram ↦ DirectSum.of (fun m ↦ stableSymmetricSubmodule ℤ m)
      γ.card (stableSchur ℤ (shapePartition γ))
    SymmetricFunction.omega ℤ (s lam * s μ) = s lam.transpose * s μ.transpose ∧
      SymmetricFunction.omega ℤ (s lam.transpose * s μ.transpose) = s lam * s μ :=
  ⟨by dsimp only; rw [map_mul, omega_schur_int, omega_schur_int],
   by dsimp only; rw [← omega_schur_int, ← omega_schur_int, ← map_mul,
     SymmetricFunction.omega_omega]⟩
/-- **Finite-`N` `SU(N)` character decomposition via column multiplication** (Section 3). -/
theorem specialUnitaryWeylChar_mul_eq_sum_colMultTableau {N : ℕ} {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ N) (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (weightOfShape N lam) V *
        specialUnitaryWeylChar N (weightOfShape N μ) V =
      ∑ ν : {ν : (lam.card + μ.card).Partition // (ofPartition ν).colLen 0 ≤ N},
        (Nat.card (ColMultTableau lam (ofPartition ν.1) μ) : ℂ) *
          specialUnitaryWeylChar N (weightOfShape N (ofPartition ν.1)) V := by
  rw [specialUnitaryWeylChar_mul_eq_sum_lrTableau hlam hμ V]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [natCard_colMultTableau_eq_lrTableau]
theorem mul_weylDimension_eq_sum_colMultTableau {N : ℕ} {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ N) :
    weylDimension (weightOfShape N lam) * weylDimension (weightOfShape N μ) =
      ∑ ν : {ν : (lam.card + μ.card).Partition // (ofPartition ν).colLen 0 ≤ N},
        Nat.card (ColMultTableau lam (ofPartition ν.1) μ) *
          weylDimension (weightOfShape N (ofPartition ν.1)) := by
  have hchar : ∀ κ : DominantWeight N, specialUnitaryWeylChar N κ 1 = (weylDimension κ : ℂ) :=
    fun κ ↦ by rw [specialUnitaryWeylChar_eq_unitaryWeylChar, map_one, unitaryWeylChar_apply,
      map_one, Representation.char_one, finrank_rationalWeylFDRep]
  have h := specialUnitaryWeylChar_mul_eq_sum_colMultTableau hlam hμ 1
  simp only [hchar] at h; exact_mod_cast h
/-- Admissibility of the final column word iff admissible at every step `m ≤ μ.rowLen 0`. -/
theorem isAdmissibleSeq_colReadingWord_iff_forall_restrictStep {lam ν μ : YoungDiagram}
    (T : ColSkewTableau lam ν) (hcont : ⇑T.content = μ.colLen) :
    IsAdmissibleSeq T.colReadingWord ↔
      ∀ m ≤ μ.rowLen 0, IsAdmissibleSeq (T.restrictStep m).colReadingWord := by
  have hM : ∀ x ∈ T.colReadingWord, x < μ.rowLen 0 := fun x hx ↦ by
    have hp : 0 < μ.colLen x := by
      rw [← congrFun hcont x, ← T.count_colReadingWord x]; exact List.count_pos_iff.mpr hx
    exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hp)
  rw [isAdmissibleSeq_iff_forall_filter_lt hM]
  exact forall₂_congr fun m _ ↦ by rw [T.colReadingWord_restrictStep m]
theorem forall_stepShape_colLen_zero_le_iff {lam ν μ : YoungDiagram}
    (T : ColSkewTableau lam ν) (hcont : ⇑T.content = μ.colLen) (N : ℕ) :
    (∀ m ≤ μ.rowLen 0, (T.stepShape m).colLen 0 ≤ N) ↔ ν.colLen 0 ≤ N := by
  have htop : T.stepShape (μ.rowLen 0) = ν := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, ColSkewTableau.mem_stepShape]
    refine ⟨fun h ↦ h.elim (fun hi ↦ T.le hi) And.left, fun ho ↦ ?_⟩
    by_cases hi : (i, j) ∈ lam; · exact Or.inl hi
    refine Or.inr ⟨ho, μ.colLen_transpose 0 ▸
      (ColSkewTableau.transposeEquiv lam ν T).apply_lt_colLen_zero_of_content_le
        (ν := μ.transpose) (i := j) (j := i)
        (fun k ↦ by rw [ColSkewTableau.content_transposeEquiv, hcont, rowLen_transpose])
        (by rw [rowLen_transpose]; exact not_lt.mp (mt mem_iff_lt_colLen.mpr hi))
        (by rw [rowLen_transpose]; exact mem_iff_lt_colLen.mp ho)⟩
  exact ⟨fun h ↦ htop ▸ h (μ.rowLen 0) le_rfl, fun hN m _ ↦
    (YoungDiagram.colLen_le_of_le (T.stepShape_le_outer m) 0).trans hN⟩
end ColumnMultiplication

section Benchmarks
private def pad {n : ℕ} (f : Fin n → ℕ) (i : ℕ) : ℕ := if hi : i < n then f ⟨i, hi⟩ else 0
private theorem rowLen_ofRowLensFin_apply {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (i : ℕ) :
    (ofRowLensFin f hf).rowLen i = pad f i := by
  dsimp [pad]; split_ifs with hi; exacts [YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hi⟩,
    YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (not_lt.mp hi)]
private theorem mem_ofRowLensFin_pad {n : ℕ} {f : Fin n → ℕ} {hf : Antitone f} {i j : ℕ} :
    (i, j) ∈ ofRowLensFin f hf ↔ j < pad f i := by
  rw [mem_iff_lt_rowLen, rowLen_ofRowLensFin_apply]
private theorem not_pad {n : ℕ} {f : Fin n → ℕ} {hf : Antitone f} {i j : ℕ}
    (h : (i, j) ∉ ofRowLensFin f hf) : pad f i ≤ j := not_lt.mp (mt mem_ofRowLensFin_pad.mpr h)
private theorem colLen0_le {n k : ℕ} (f : Fin n → ℕ) (hf : Antitone f := by decide)
    (h : n ≤ k := by decide) : (ofRowLensFin f hf).colLen 0 ≤ k :=
  (YoungDiagram.colLen_ofRowLensFin_le f hf 0).trans h
private def col {n : ℕ} (f : Fin n → ℕ) (j : ℕ) : ℕ := (univ.filter fun r : Fin n ↦ j < f r).card
private def get2 (M : List (List ℕ)) (i j : ℕ) : ℕ :=
  if i < 4 ∧ j < 4 then (M.getD i []).getD j 0 else 0
private theorem mr {k : ℕ} (h : k < 4) : k ∈ List.range 4 := List.mem_range.mpr h
private theorem lt4_of_pad {n : ℕ} {f : Fin n → ℕ} (hn : n ≤ 4) {i j : ℕ} (h : j < pad f i) :
    i < 4 := by dsimp [pad] at h; split_ifs at h with hi <;> omega
private abbrev validGrid (inF outF : ℕ → ℕ) (M : List (List ℕ)) : Prop :=
  (∀ i ∈ List.range 4, inF i ≤ outF i ∧ outF i ≤ 4) ∧
  (∀ i ∈ List.range 4, ∀ j₁ ∈ List.range 4, ∀ j₂ ∈ List.range 4,
    j₁ < j₂ → inF i ≤ j₁ → j₂ < outF i → get2 M i j₁ < get2 M i j₂) ∧
  (∀ i₁ ∈ List.range 4, ∀ i₂ ∈ List.range 4, ∀ j ∈ List.range 4,
    i₁ < i₂ → inF i₁ ≤ j → j < outF i₂ → get2 M i₁ j ≤ get2 M i₂ j) ∧
  (∀ i ∈ List.range 4, ∀ j ∈ List.range 4, (j < inF i ∨ outF i ≤ j) → get2 M i j = 0)
private def mkColSkew4 {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (M : List (List ℕ))
    (hf : Antitone f := by decide) (hg : Antitone g := by decide) (hn : n ≤ 4 := by decide)
    (hm : m ≤ 4 := by decide) (hv : validGrid (pad f) (pad g) M := by decide) :
    ColSkewTableau (ofRowLensFin f hf) (ofRowLensFin g hg) where
  entry := get2 M
  le := fun ⟨i, j⟩ h ↦ mem_ofRowLensFin_pad.mpr ((mem_ofRowLensFin_pad.mp h).trans_le
    (hv.1 i (mr (lt4_of_pad hn (mem_ofRowLensFin_pad.mp h)))).1)
  row_strict := fun {i j₁ j₂} hj h₁ h₂ ↦ by
    have hj₂ := mem_ofRowLensFin_pad.mp h₂; have hi := lt4_of_pad hm hj₂
    have hj₂4 : j₂ < 4 := hj₂.trans_le (hv.1 i (mr hi)).2
    exact hv.2.1 i (mr hi) j₁ (mr (hj.trans hj₂4)) j₂ (mr hj₂4) hj (not_pad h₁) hj₂
  col_weak' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
    have hj₂ := mem_ofRowLensFin_pad.mp h₂; have hi₂ := lt4_of_pad hm hj₂
    exact hv.2.2.1 i₁ (mr (hi.trans hi₂)) i₂ (mr hi₂) j (mr (hj₂.trans_le (hv.1 i₂ (mr hi₂)).2))
      hi (not_pad h₁) hj₂
  zeros_of_mem_inner := fun {i j} h ↦ by
    have hj := mem_ofRowLensFin_pad.mp h; have hi := lt4_of_pad hn hj; have hb := hv.1 i (mr hi)
    exact hv.2.2.2 i (mr hi) j (mr (hj.trans_le (hb.1.trans hb.2))) (Or.inl hj)
  zeros := fun {i j} h ↦ if hij : i < 4 ∧ j < 4 then
    hv.2.2.2 i (mr hij.1) j (mr hij.2) (Or.inr (not_pad h)) else by simp [get2, hij]
private def gridWord {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (M : List (List ℕ)) : List ℕ :=
  (List.range (pad g 0)).flatMap fun j ↦
    ((List.range' (col f j) (col g j - col f j)).map fun i ↦ get2 M i j).reverse
private theorem colReadingWord_mkColSkew4 {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ)
    (M : List (List ℕ)) {hf : Antitone f} {hg : Antitone g} {hn : n ≤ 4} {hm : m ≤ 4}
    {hv : validGrid (pad f) (pad g) M} :
    (mkColSkew4 f g M hf hg hn hm hv).colReadingWord = gridWord f g M := by
  rw [ColSkewTableau.colReadingWord_def, rowLen_ofRowLensFin_apply, gridWord]
  exact List.flatMap_congr fun j _ ↦ by
    simp only [ColSkewTableau.colReadingWordCol_def, colLen_ofRowLensFin]; rfl
private abbrev validMult4 {n m l : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (p : Fin l → ℕ)
    (M : List (List ℕ)) : Prop :=
  n ≤ 4 ∧ m ≤ 4 ∧ validGrid (pad f) (pad g) M ∧
  (∀ k ∈ List.range 4, (gridWord f g M).count k = col p k) ∧
  (∀ x ∈ gridWord f g M, x < 4) ∧ (∀ r : Fin l, p r ≤ 4) ∧
  ∀ j ∈ gridWord f g M, ∀ k ∈ gridWord f g M, j < k →
    ∀ s ∈ List.range ((gridWord f g M).length + 1),
      ((gridWord f g M).take s).count k ≤ ((gridWord f g M).take s).count j
private def mkColMult4 {n m l : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ) (p : Fin l → ℕ)
    (M : List (List ℕ)) (hf : Antitone f := by decide) (hg : Antitone g := by decide)
    (hp : Antitone p := by decide) (hv : validMult4 f g p M := by decide) :
    ColMultTableau (ofRowLensFin f hf) (ofRowLensFin g hg) (ofRowLensFin p hp) :=
  let T₀ := mkColSkew4 f g M hf hg hv.1 hv.2.1 hv.2.2.1
  have hw := colReadingWord_mkColSkew4 f g M
    (hf := hf) (hg := hg) (hn := hv.1) (hm := hv.2.1) (hv := hv.2.2.1)
  ⟨T₀, funext fun k ↦ by
    rw [← ColSkewTableau.count_colReadingWord T₀ k, hw, colLen_ofRowLensFin]
    exact if hk : k < 4 then hv.2.2.2.1 k (mr hk) else by
      rw [List.count_eq_zero_of_not_mem fun hx ↦ hk (hv.2.2.2.2.1 k hx)]
      exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ hlt ↦
        hk (hlt.trans_le (hv.2.2.2.2.2.1 r)))).symm,
    by rw [hw, isAdmissibleSeq_iff_forall_take]; exact hv.2.2.2.2.2.2⟩
private theorem weylDimN {N n : ℕ} (f : Fin n → ℕ) (hf : Antitone f := by decide) {d : ℕ}
    (hd : (d : ℤ) * (N - 1).superFactorial = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      ((pad f i : ℤ) - pad f j + ((j : ℕ) - (i : ℕ))) := by decide) :
    weylDimension (weightOfShape N (ofRowLensFin f hf)) = d := by
  have h := (weylDimension_mul_superFactorial (weightOfShape N (ofRowLensFin f hf))).trans
    (weylDimensionNumerator_eq_prod_prod _)
  simp only [weightOfShape_apply, rowLen_ofRowLensFin_apply] at h
  exact Int.ofNat.inj (mul_right_cancel₀
    (Nat.cast_ne_zero.mpr (Nat.superFactorial_pos _).ne') (h.trans hd.symm))
private theorem sum_partition_colLen_le_split {M : Type*} [AddCommMonoid M] {n N : ℕ}
    (g : YoungDiagram → M) (L : List YoungDiagram) (hc : ∀ D ∈ L, D.card = n)
    (hl : ∀ D ∈ L, D.colLen 0 ≤ N)
    (hnodup : (L.map fun D ↦ (D.rowLen 0, D.rowLen 1, D.rowLen 2)).Nodup) :
    ∃ R : Finset {κ : n.Partition // (ofPartition κ).colLen 0 ≤ N},
      (∀ κ, κ ∈ R ↔ ofPartition κ.1 ∉ L) ∧
      (∑ κ : {κ : n.Partition // (ofPartition κ).colLen 0 ≤ N}, g (ofPartition κ.1)) =
        (L.map g).sum + ∑ κ ∈ R, g (ofPartition κ.1) := by
  classical
  let f : {D // D ∈ L} → {κ : n.Partition // (ofPartition κ).colLen 0 ≤ N} := fun x ↦
    ⟨x.1.toPartition (hc x.1 x.2), by rw [ofPartition_toPartition]; exact hl x.1 x.2⟩
  let L' := L.attach.map f
  have hm : L'.map (fun x ↦ ofPartition x.1) = L := by
    simp [L', f, Function.comp_def, ofPartition_toPartition]
  have hnd : L'.Nodup := List.Nodup.of_map (fun x ↦ ofPartition x.1)
    (List.Nodup.of_map (fun D ↦ (D.rowLen 0, D.rowLen 1, D.rowLen 2)) (hm.symm ▸ hnodup))
  have hiff : ∀ κ, κ ∈ L'.toFinset ↔ ofPartition κ.1 ∈ L := fun κ ↦
    ⟨fun hS ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
                 simpa [f, ofPartition_toPartition] using x.2, fun hmem ↦ by
      have hκ : κ = f ⟨ofPartition κ.1, hmem⟩ := Subtype.ext (YoungDiagram.ofPartition_injective
        (ofPartition_toPartition (hc _ hmem)).symm)
      rw [List.mem_toFinset, hκ]; exact List.mem_map_of_mem (List.mem_attach L ⟨_, hmem⟩)⟩
  refine ⟨univ \ L'.toFinset, fun κ ↦ by simp [hiff], ?_⟩
  rw [← Finset.sum_sdiff (subset_univ L'.toFinset), add_comm,
    (List.sum_toFinset (fun κ ↦ g (ofPartition κ.1)) hnd).trans
      (congrArg List.sum (List.map_map.symm.trans (congrArg (List.map g) hm)))]
/-- Concrete check of Section 3 transposition (eq. 3.4, L488–491). -/
theorem sec3_transpose_example :
    let b1 := ofRowLensFin ![1] (by decide); let d32 := ofRowLensFin ![3, 2] (by decide)
    (ofRowLensFin ![3, 1] (by decide)).transpose = ofRowLensFin ![2, 1, 1] (by decide) ∧
      ∃ T : ColSkewTableau b1 d32, T 0 1 = 1 ∧ T 0 2 = 2 ∧ T 1 0 = 3 ∧ T 1 1 = 4 ∧
        let S := ColSkewTableau.transposeEquiv b1 d32 T
        S 0 1 = 3 ∧ S 1 0 = 1 ∧ S 1 1 = 4 ∧ S 2 0 = 2 := by
  dsimp only; refine ⟨?_, ⟨mkColSkew4 ![1] ![3, 2] [[0, 1, 2], [3, 4]],
    by simp only [ColSkewTableau.transposeEquiv_apply]; decide⟩⟩
  apply YoungDiagram.rowLen_injective; ext i
  rw [rowLen_transpose, colLen_ofRowLensFin, rowLen_ofRowLensFin_apply, pad]
  by_cases hi : i < 3; · interval_cases i <;> decide
  simp only [hi, ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _; fin_cases r <;> simp <;> omega
/-- Concrete check of Appendix B semitableau transposition (eq. B.4, L1894–1908). -/
theorem appendixB_transpose_example :
    let b1 := ofRowLensFin ![1] (by decide); let d3221 := ofRowLensFin ![3, 2, 2, 1] (by decide)
    let d3211 := ofRowLensFin ![3, 2, 1, 1] (by decide)
    ∃ T : ColMultTableau b1 d3221 d3211, T.1 0 1 = 0 ∧ T.1 0 2 = 2 ∧ T.1 1 0 = 0 ∧
      T.1 1 1 = 1 ∧ T.1 2 0 = 0 ∧ T.1 2 1 = 1 ∧ T.1 3 0 = 0 ∧
      T.1.colReadingWord = [0, 0, 0, 1, 1, 0, 2] ∧
      (colMultTableauEquivTransposeLR b1 d3221 d3211 T).1.readingWord =
        [0, 0, 0, 1, 1, 0, 2] := by
  let T := mkColMult4 ![1] ![3, 2, 2, 1] ![3, 2, 1, 1] [[0, 0, 2], [0, 1], [0, 1], [0]]
  have hw : T.1.colReadingWord = [0, 0, 0, 1, 1, 0, 2] := (colReadingWord_mkColSkew4 _ _ _
    (hf := by decide) (hg := by decide) (hn := by decide) (hm := by decide)
    (hv := by decide)).trans (by decide)
  dsimp only; refine ⟨T, ?_⟩
  rw [coe_colMultTableauEquivTransposeLR, ColSkewTableau.readingWord_transposeEquiv, hw]; decide
/-- Admissibility and inadmissibility of the 3-letter column sequences in eq. (3.6). -/
theorem octet_colSeq_admissibility :
    IsAdmissibleSeq [0, 0, 1] ∧ IsAdmissibleSeq [0, 1, 0] ∧ ¬ IsAdmissibleSeq [1, 0, 0] ∧
      IsAdmissibleSeq [1, 1, 2] ∧ IsAdmissibleSeq [1, 2, 1] ∧ ¬ IsAdmissibleSeq [2, 1, 1] := by
  simp only [isAdmissibleSeq_iff_forall_take]; decide
private abbrev h21 : YoungDiagram := ofRowLensFin ![2, 1] (by decide)
private abbrev yd42 : YoungDiagram := ofRowLensFin ![4, 2] (by decide)
private abbrev yd33 : YoungDiagram := ofRowLensFin ![3, 3] (by decide)
private abbrev yd411 : YoungDiagram := ofRowLensFin ![4, 1, 1] (by decide)
private abbrev yd321 : YoungDiagram := ofRowLensFin ![3, 2, 1] (by decide)
private abbrev yd222 : YoungDiagram := ofRowLensFin ![2, 2, 2] (by decide)
private abbrev yd3111 : YoungDiagram := ofRowLensFin ![3, 1, 1, 1] (by decide)
private abbrev yd2211 : YoungDiagram := ofRowLensFin ![2, 2, 1, 1] (by decide)
private def L5 : List YoungDiagram := [yd42, yd33, yd411, yd321, yd222]
private def L7 : List YoungDiagram := L5 ++ [yd3111, yd2211]
private theorem octet_core :
    (L7.map fun D ↦ Nat.card (ColMultTableau h21 D h21)) = [1, 1, 1, 2, 1, 1, 1] ∧
      (∀ D ∈ L5, D.card = h21.card + h21.card) ∧
      (L5.map fun D ↦ (D.rowLen 0, D.rowLen 1, D.rowLen 2)).Nodup ∧
      ∀ ν, ν ∉ L7 → Nat.card (ColMultTableau h21 ν h21) = 0 := by
  have cpos : ∀ D : YoungDiagram, ColMultTableau h21 D h21 →
      0 < Nat.card (ColMultTableau h21 D h21) ∧ D.card = h21.card + h21.card :=
    fun D T ↦ ⟨@Nat.card_pos _ ⟨T⟩ _, T.card_eq⟩
  obtain ⟨hc42, hd42⟩ := cpos yd42 (mkColMult4 ![2, 1] ![4, 2] ![2, 1] [[0, 0, 0, 1]])
  obtain ⟨hc33, hd33⟩ := cpos yd33 (mkColMult4 ![2, 1] ![3, 3] ![2, 1] [[], [0, 0, 1]])
  obtain ⟨hc411, hd411⟩ := cpos yd411 (mkColMult4 ![2, 1] ![4, 1, 1] ![2, 1] [[0, 0, 0, 1]])
  obtain ⟨hc222, hd222⟩ := cpos yd222 (mkColMult4 ![2, 1] ![2, 2, 2] ![2, 1] [[], [], [0, 1]])
  obtain ⟨hc3111, hd3111⟩ := cpos yd3111 (mkColMult4 ![2, 1] ![3, 1, 1, 1] ![2, 1] [[0, 0, 1]])
  obtain ⟨hc2211, hd2211⟩ := cpos yd2211 (mkColMult4 ![2, 1] ![2, 2, 1, 1] ![2, 1] [[], [0, 1]])
  let w321a : ColMultTableau h21 yd321 h21 := mkColMult4 ![2, 1] ![3, 2, 1] ![2, 1] [[0, 0, 1]]
  let w321b : ColMultTableau h21 yd321 h21 := mkColMult4 ![2, 1] ![3, 2, 1] ![2, 1] [[], [0, 1]]
  have hc2_321 : 2 ≤ Nat.card (ColMultTableau h21 yd321 h21) := by
    have hne : w321a ≠ w321b := fun h ↦
      absurd (congrArg (fun T : ColMultTableau h21 yd321 h21 ↦ T.1 0 2) h) (by decide)
    simpa using Nat.card_le_card_of_injective (fun b : Bool ↦ if b then w321a else w321b)
      fun b₁ b₂ hb ↦ by cases b₁ <;> cases b₂ <;> simp_all [hne.symm]
  have hcard : ∀ D ∈ L7, D.card = h21.card + h21.card := by
    simp [L7, L5, hd42, hd33, hd411, w321a.card_eq, hd222, hd3111, hd2211]
  have hlen : ∀ D ∈ L7, D.colLen 0 ≤ 4 := by simp [L7, L5, colLen0_le]
  have hnd : (L7.map fun D ↦ (D.rowLen 0, D.rowLen 1, D.rowLen 2)).Nodup := by
    simp only [L7, L5, List.cons_append, List.nil_append, List.map, rowLen_ofRowLensFin_apply,
      pad]; decide
  obtain ⟨R, hR, hR_sum⟩ := sum_partition_colLen_le_split
    (fun D ↦ Nat.card (ColMultTableau h21 D h21) * weylDimension (weightOfShape 4 D))
    L7 hcard hlen hnd
  have hsum := (mul_weylDimension_eq_sum_colMultTableau (N := 4) (lam := h21) (μ := h21)
    (colLen0_le ![2, 1]) (colLen0_le ![2, 1])).trans hR_sum
  simp only [L7, L5, List.cons_append, List.nil_append, List.map, List.sum_cons, List.sum_nil,
    add_zero, weylDimN (N := 4) ![2, 1] (d := 20), weylDimN (N := 4) ![4, 2] (d := 126),
    weylDimN (N := 4) ![3, 3] (d := 50), weylDimN (N := 4) ![4, 1, 1] (d := 70),
    weylDimN (N := 4) ![3, 2, 1] (d := 64), weylDimN (N := 4) ![2, 2, 2] (d := 10),
    weylDimN (N := 4) ![3, 1, 1, 1] (d := 10), weylDimN (N := 4) ![2, 2, 1, 1] (d := 6)] at hsum
  refine ⟨by simp only [L7, L5, List.cons_append, List.nil_append, List.map, List.cons.injEq,
      and_true]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    fun D hD ↦ hcard D (List.mem_append_left _ hD),
    (List.map_append ▸ hnd : _).of_append_left, fun ν hnot ↦ ?_⟩
  by_cases hne : Nonempty (ColMultTableau h21 ν h21)
  · obtain ⟨T⟩ := hne; have hc2 : h21.colLen 0 ≤ 2 := colLen0_le ![2, 1]
    let κ₀ : {κ : (h21.card + h21.card).Partition // (ofPartition κ).colLen 0 ≤ 4} :=
      ⟨ν.toPartition T.card_eq, by
        rw [ofPartition_toPartition]; exact T.colLen_zero_le_add.trans (by omega)⟩
    have hrest0 : ∑ κ ∈ R, Nat.card (ColMultTableau h21 (ofPartition κ.1) h21) *
        weylDimension (weightOfShape 4 (ofPartition κ.1)) = 0 := by omega
    have hterm0 := Finset.sum_eq_zero_iff.mp hrest0 κ₀
      ((hR κ₀).mpr fun hm ↦ hnot (by simpa [κ₀, ofPartition_toPartition] using hm))
    dsimp only [κ₀] at hterm0; rw [ofPartition_toPartition, mul_eq_zero] at hterm0
    exact hterm0.resolve_right (weylDimension_pos _).ne'
  · exact @Nat.card_of_isEmpty _ (not_nonempty_iff.mp hne)
/-- **Octet column-multiplication multiplicities** (Section 3, eq. `\label{eq:octet_mult}`). -/
theorem octet_colMultTableau_counts :
    let h := ofRowLensFin ![2, 1] (by decide)
    Nat.card (ColMultTableau h (ofRowLensFin ![4, 2] (by decide)) h) = 1 ∧
      Nat.card (ColMultTableau h (ofRowLensFin ![3, 3] (by decide)) h) = 1 ∧
      Nat.card (ColMultTableau h (ofRowLensFin ![4, 1, 1] (by decide)) h) = 1 ∧
      Nat.card (ColMultTableau h (ofRowLensFin ![3, 2, 1] (by decide)) h) = 2 ∧
      Nat.card (ColMultTableau h (ofRowLensFin ![2, 2, 2] (by decide)) h) = 1 ∧
      Nat.card (ColMultTableau h (ofRowLensFin ![3, 1, 1, 1] (by decide)) h) = 1 ∧
      Nat.card (ColMultTableau h (ofRowLensFin ![2, 2, 1, 1] (by decide)) h) = 1 := by
  simpa only [L7, L5, List.cons_append, List.nil_append, List.map, List.cons.injEq, and_true]
    using octet_core.1
/-- **Completeness of eq. `\label{eq:octet_mult}`** outside the seven shapes of eq. (3.6). -/
theorem octet_colMultTableau_eq_zero_of_not_mem (ν : YoungDiagram) :
    let h := ofRowLensFin ![2, 1] (by decide)
    ν ∉ ({ofRowLensFin ![4, 2] (by decide), ofRowLensFin ![3, 3] (by decide),
      ofRowLensFin ![4, 1, 1] (by decide), ofRowLensFin ![3, 2, 1] (by decide),
      ofRowLensFin ![2, 2, 2] (by decide), ofRowLensFin ![3, 1, 1, 1] (by decide),
      ofRowLensFin ![2, 2, 1, 1] (by decide)} : Set YoungDiagram) →
      Nat.card (ColMultTableau h ν h) = 0 := fun hn ↦
  octet_core.2.2.2 ν (by simpa [L7, L5] using hn)
/-- **$N = 3$ octet decomposition** (L328, L571):
$8 \otimes 8 = 27 \oplus \overline{10} \oplus 10 \oplus 8 \oplus 8 \oplus 1$. -/
theorem octet_suThree_decomposition (V : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    let h := ofRowLensFin ![2, 1] (by decide)
    let d42 := ofRowLensFin ![4, 2] (by decide); let d3 := ofRowLensFin ![3] (by decide)
    weylDimension (weightOfShape 3 h) = 8 ∧ weylDimension (weightOfShape 3 d42) = 27 ∧
      weylDimension (weightOfShape 3 (barredDiagram 3 d3)) = 10 ∧
      weylDimension (weightOfShape 3 d3) = 10 ∧ weylDimension (weightOfShape 3 ⊥) = 1 ∧
      specialUnitaryWeylChar 3 (weightOfShape 3 h) V *
          specialUnitaryWeylChar 3 (weightOfShape 3 h) V =
        specialUnitaryWeylChar 3 (weightOfShape 3 d42) V +
          specialUnitaryWeylChar 3 (weightOfShape 3 (barredDiagram 3 d3)) V +
          specialUnitaryWeylChar 3 (weightOfShape 3 d3) V +
          2 * specialUnitaryWeylChar 3 (weightOfShape 3 h) V + 1 := by
  dsimp only; set d3 := ofRowLensFin ![3] (by decide)
  have hbar : barredDiagram 3 d3 = yd33 := YoungDiagram.rowLen_injective <| funext fun i ↦
    if hi : i < 3 then by
      rw [rowLen_barredDiagram_of_lt _ hi]
      simp only [d3, yd33, rowLen_ofRowLensFin_apply, pad]; interval_cases i <;> decide
    else by simp [rowLen_barredDiagram_of_le _ (not_lt.mp hi), rowLen_ofRowLensFin_apply, pad,
      show ¬ i < 2 by omega]
  have hbot : (⊥ : YoungDiagram) = ofRowLensFin ![] (by decide) :=
    YoungDiagram.rowLen_injective <| funext fun i ↦ by rw [rowLen_ofRowLensFin_apply, pad]; simp
  refine ⟨weylDimN ![2, 1], weylDimN ![4, 2], hbar ▸ weylDimN ![3, 3], weylDimN ![3],
    hbot ▸ weylDimN ![], ?_⟩
  obtain ⟨c42, c33, c411, c321, c222, _, _⟩ := octet_colMultTableau_counts
  obtain ⟨_, hcard, hnd, hzero⟩ := octet_core
  have hlen : ∀ D ∈ L5, D.colLen 0 ≤ 3 := by simp [L5, colLen0_le]
  obtain ⟨R, hR, hR_sum⟩ := sum_partition_colLen_le_split
    (fun D ↦ (Nat.card (ColMultTableau h21 D h21) : ℂ) *
      specialUnitaryWeylChar 3 (weightOfShape 3 D) V) L5 hcard hlen hnd
  rw [specialUnitaryWeylChar_mul_eq_sum_colMultTableau (lam := h21) (μ := h21)
    (colLen0_le ![2, 1]) (colLen0_le ![2, 1]) V, hR_sum, Finset.sum_eq_zero fun κ hκ ↦ by
      have h0 : Nat.card (ColMultTableau h21 (ofPartition κ.1) h21) = 0 := hzero _ fun h7 ↦ by
        simp only [L7, L5, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at h7
        rcases h7 with h | h | h | h | h | h | h <;>
          first | (refine (hR κ).mp hκ ?_; simp [L5, h]; done) |
            exact absurd (h ▸ κ.2) (by rw [colLen_ofRowLensFin]; decide)
      simp [h0]]
  simp only [L5, List.map, List.sum_cons, List.sum_nil, add_zero, c42, c33, c411, c321, c222]
  have sh {n m} (f : Fin n → ℕ) (g : Fin m → ℕ) (c : ℕ) (hf : Antitone f := by decide)
      (hg : Antitone g := by decide) (hc : ∀ i : Fin 3, pad f i = pad g i + c := by decide) :
      weightOfShape 3 (ofRowLensFin f hf) = (weightOfShape 3 (ofRowLensFin g hg)).shift c := by
    ext i; simp [weightOfShape_apply, DominantWeight.shift_apply, rowLen_ofRowLensFin_apply, hc i]
  have hbot1 : specialUnitaryWeylChar 3 (weightOfShape 3 ⊥) V = 1 :=
    (specialUnitaryWeylChar_eq_unitaryWeylChar 3 _ V).trans
      (unitaryWeylChar_eq_one_of_zero (funext fun i ↦ by simp [weightOfShape_apply]) _)
  rw [hbar, sh ![4, 1, 1] ![3] 1, sh ![3, 2, 1] ![2, 1] 1, sh ![2, 2, 2] ![] 2, ← hbot,
    specialUnitaryWeylChar_shift, specialUnitaryWeylChar_shift, specialUnitaryWeylChar_shift,
    hbot1]; push_cast; ring
end Benchmarks
end Papers.arxiv_2507_22981
