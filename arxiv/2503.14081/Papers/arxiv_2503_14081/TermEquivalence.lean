module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, Wenjuan Chen, "The
   logic of quasi MV star algebras", arXiv:2503.14081, https://arxiv.org/abs/2503.14081v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, and Wenjuan Chen,
"The logic of quasi-MV* algebras", arXiv:2503.14081 (v1), https://arxiv.org/abs/2503.14081v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2503_14081/README.md.
-/

public import PaperLib.Algebra.MVStarAlgebra.QuasiTermEquiv
public import Papers.arxiv_2503_14081.CartesianModels
public import Papers.arxiv_2503_14081.QuasiWajsbergStar

import Mathlib.Tactic.Linarith

/-!
# Sign Cones, Term Equivalence, and Natural Quasi-Ordering of Quasi-Wajsberg* Algebras

This module formalizes the second half of Section 3 (`\label{Sec-qw}`, `main.tex` lines 865–1160)
of Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\* algebras"*
(`arXiv:2503.14081v1`), under standard Lean axioms, on the canonical shared carriers
`MVStarAlgebra`, `QuasiMVStarAlgebra`, `WajsbergStarAlgebra`, and `QuasiWajsbergStarAlgebra`.

## Main declarations

- **Sign predicates, cones, and Cartesian-square witness**: `IsQWSNonneg`, `IsQWSNonpos`,
  `IsQWSPos`, `IsQWSNeg` (with `_def`/`@[simp]` `_iff`), `qwsNonposSet`, `qwsNonnegSet`,
  `qwsPosRange`, `qwsNegPartRange` (with `_def`/`@[simp]` `mem_*_iff`),
  `qwsNegPart_qwsLe_qwsZero`, `qwsZero_qwsLe_qwsPos`, `qwsPosRange_subset_qwsNonnegSet`,
  `qwsNegPartRange_subset_qwsNonposSet`, `cartesianSquareQWS_sign_witness`.
- **Mutual term equivalence (`QMV*` ↔ `QW*`)**: `toQuasiWajsbergStar_qwsSup_eq_qmvSup`,
  `eq_toQuasiWajsbergStarAlgebra_iff`, `existsUnique_quasiWajsbergStar_of_quasiMVStar`,
  `toQuasiWajsbergStarAlgebra_cartesianSquareQMV_ne`,
  `isEmpty_quasiWajsbergStarEquiv_cartesianSquare`, `toQuasiMVStar_qmvSup_eq_qwsSup`,
  `eq_toQuasiMVStarAlgebra_iff`, `existsUnique_quasiMVStar_of_quasiWajsbergStar`,
  `toQuasiMVStarAlgebra_cartesianSquareQWS_ne`, `isEmpty_quasiMVStarEquiv_cartesianSquare`,
  `quasiMVStar_quasiWajsbergStar_roundTrip`.
- **Regular term equivalence (`MV*` ↔ `W*`)**: `eq_toWajsbergStarAlgebra_iff`,
  `existsUnique_wajsbergStar_of_mvStar`, `eq_toMVStarAlgebra_iff`,
  `existsUnique_mvStar_of_wajsbergStar`, `mvStar_wajsbergStar_roundTrip`.
- **Natural quasi-ordering and non-flatness counterexamples**:
  `qwsZero_imp_eq_of_qwsLe_antisymm`, `qwsNeg_one_qwsLe`, `qwsLe_qwsOne`, `qwsLe_qwsZero_imp`,
  `qwsZero_imp_qwsLe`, `qwsSup_mono`, `qwsNeg_qwsLe_qwsNeg_iff`, `qwsNeg_anti`, `qwsInf_mono`,
  `forall_qwsInf_swap_le_iff_isFlat`, `not_forall_qwsInf_swap_le_cartesianSquareQWS`,
  `not_forall_qwsInf_swap_le_standardWajsbergStar`, `qwsLe_iff_qwsInf_eq`, `qwsImp_mono`,
  `qwsPos_mono`, `qwsNegPart_mono`, `qwsNegPart_qwsLe`, `qwsLe_qwsPos`.

## Source correspondence

Corresponds to Section 3 (`\label{Sec-qw}`, `main.tex` lines 865–1160) of `arXiv:2503.14081v1`:
- Sign predicates and cones (`main.tex` lines 865–868): `IsQWSNonneg`, `IsQWSNonpos`, `IsQWSPos`,
  `IsQWSNeg`, `qwsNonposSet`, `qwsNonnegSet`, `qwsPosRange`, `qwsNegPartRange`,
  `qwsNegPart_qwsLe_qwsZero`, `qwsZero_qwsLe_qwsPos`, `qwsPosRange_subset_qwsNonnegSet`,
  `qwsNegPartRange_subset_qwsNonposSet`, `cartesianSquareQWS_sign_witness`.
- Proposition 3.12 (`\label{p3.2}`, `main.tex` lines 870–964):
  `QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra`, `toQuasiWajsbergStar_qwsSup_eq_qmvSup`,
  `eq_toQuasiWajsbergStarAlgebra_iff`, `existsUnique_quasiWajsbergStar_of_quasiMVStar`.
- Example 3.13 (`main.tex` lines 968–971): `toQuasiWajsbergStarAlgebra_cartesianSquareQMV_ne`,
  `isEmpty_quasiWajsbergStarEquiv_cartesianSquare`.
- Proposition 3.14 (`\label{p3.3}`, `main.tex` lines 974–1072):
  `QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra`, `toQuasiMVStar_qmvSup_eq_qwsSup`,
  `eq_toQuasiMVStarAlgebra_iff`, `existsUnique_quasiMVStar_of_quasiWajsbergStar`.
- Example 3.15 (`main.tex` lines 1076–1079): `toQuasiMVStarAlgebra_cartesianSquareQWS_ne`,
  `isEmpty_quasiMVStarEquiv_cartesianSquare`.
- Theorem 3.16 (`\label{th2}`, `main.tex` lines 1082–1092):
  `quasiMVStar_quasiWajsbergStar_roundTrip`.
- Definition 3.17 (`\label{d1.3}`, `main.tex` lines 1097–1123): canonical `WajsbergStarAlgebra`.
- Corollary 3.18 (`\label{cor}`, `main.tex` lines 1125–1133):
  `(1)` `eq_toWajsbergStarAlgebra_iff`, `existsUnique_wajsbergStar_of_mvStar`;
  `(2)` `eq_toMVStarAlgebra_iff`, `existsUnique_mvStar_of_wajsbergStar`;
  `(3)` `mvStar_wajsbergStar_roundTrip`.
- Corollary 3.19 (`\label{l0.4}`, `main.tex` lines 1138–1160):
  `(1)` `qwsZero_imp_eq_of_qwsLe_antisymm`; `(2)` `qwsNeg_one_qwsLe`, `qwsLe_qwsOne`;
  `(3)` `qwsLe_qwsZero_imp`, `qwsZero_imp_qwsLe`; `(4)` `qwsSup_mono`; `(5)` `qwsInf_mono`,
  `forall_qwsInf_swap_le_iff_isFlat`, `not_forall_qwsInf_swap_le_cartesianSquareQWS`,
  `not_forall_qwsInf_swap_le_standardWajsbergStar`; `(6)` `qwsLe_iff_qwsInf_eq`;
  `(7)` `qwsNeg_anti`, `qwsNeg_qwsLe_qwsNeg_iff`; `(8)` `qwsImp_mono`; `(9)` `qwsPos_mono`,
  `qwsNegPart_mono`; `(10)` `qwsNegPart_qwsLe`, `qwsLe_qwsPos`.

## Formalization Notes

- **Corollary 3.19(5) (`\label{l0.4}`, `main.tex` line 1149, `arXiv:2503.14081v1`)**:
  Whereas Lemma 2.7(7) (`\label{l0.3}`, `main.tex` line 350) states that `x ≤ y` and `u ≤ v` imply
  `x ∧ u ≤ y ∧ v`, Corollary 3.19(5) (`main.tex` line 1149) exchanges `x` and `y` in the
  conclusion, reading `y ∧ u ≤ x ∧ v`. Because `∧` is monotone in both arguments, the transposed
  inequality holds universally in a quasi-Wajsberg\* algebra `W` if and only if `W` is flat
  (`0 = 1`) (`forall_qwsInf_swap_le_iff_isFlat`), failing at `x = 0`, `y = 1`, `u = v = 1` in both
  `cartesianSquareQWS` (`not_forall_qwsInf_swap_le_cartesianSquareQWS`) and
  `StandardWajsbergStar` (`not_forall_qwsInf_swap_le_standardWajsbergStar`). The order-preserving
  meet monotonicity law `x ≤ y → u ≤ v → x ∧ u ≤ y ∧ v` is proved as `qwsInf_mono`.
-/

public section

namespace Papers.arxiv_2503_14081

open MVStarAlgebra QuasiMVStarAlgebra WajsbergStarAlgebra QuasiWajsbergStarAlgebra

/-! ### Order Sign Predicates and Sign Cones -/

section SignCones
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

/-- An element `x` of a quasi-Wajsberg* algebra is *non-negative* if `0 ≤ x`. -/
def IsQWSNonneg (x : W) : Prop := qwsLe qwsZero x
/-- Unfolding characterization of `IsQWSNonneg`. -/
theorem isQWSNonneg_def (x : W) : IsQWSNonneg x ↔ qwsLe qwsZero x := by rfl
/-- Simp characterization of `IsQWSNonneg`. -/
@[simp] theorem isQWSNonneg_iff (x : W) : IsQWSNonneg x ↔ qwsLe qwsZero x := by rfl

/-- An element `x` of a quasi-Wajsberg* algebra is *non-positive* if `x ≤ 0`. -/
def IsQWSNonpos (x : W) : Prop := qwsLe x qwsZero
/-- Unfolding characterization of `IsQWSNonpos`. -/
theorem isQWSNonpos_def (x : W) : IsQWSNonpos x ↔ qwsLe x qwsZero := by rfl
/-- Simp characterization of `IsQWSNonpos`. -/
@[simp] theorem isQWSNonpos_iff (x : W) : IsQWSNonpos x ↔ qwsLe x qwsZero := by rfl

/-- An element `x` of a quasi-Wajsberg* algebra is *positive* (`0 < x`) if `0 ≤ x` and
`0 ≠ 0 → x`. -/
def IsQWSPos (x : W) : Prop := qwsLe qwsZero x ∧ qwsZero ≠ qwsImp qwsZero x
/-- Unfolding characterization of `IsQWSPos`. -/
theorem isQWSPos_def (x : W) : IsQWSPos x ↔ qwsLe qwsZero x ∧ qwsZero ≠ qwsImp qwsZero x := by rfl
/-- Simp characterization of `IsQWSPos`. -/
@[simp] theorem isQWSPos_iff (x : W) :
    IsQWSPos x ↔ qwsLe qwsZero x ∧ qwsZero ≠ qwsImp qwsZero x := by rfl

/-- An element `x` of a quasi-Wajsberg* algebra is *negative* (`x < 0`) if `x ≤ 0` and
`0 ≠ 0 → x`. -/
def IsQWSNeg (x : W) : Prop := qwsLe x qwsZero ∧ qwsZero ≠ qwsImp qwsZero x
/-- Unfolding characterization of `IsQWSNeg`. -/
theorem isQWSNeg_def (x : W) : IsQWSNeg x ↔ qwsLe x qwsZero ∧ qwsZero ≠ qwsImp qwsZero x := by rfl
/-- Simp characterization of `IsQWSNeg`. -/
@[simp] theorem isQWSNeg_iff (x : W) :
    IsQWSNeg x ↔ qwsLe x qwsZero ∧ qwsZero ≠ qwsImp qwsZero x := by rfl

section ConeDefs
variable (W)
/-- The non-positive cone `W^{≤ 0} = {x ∈ W | x ≤ 0}` of a quasi-Wajsberg* algebra. -/
def qwsNonposSet : Set W := {x | qwsLe x qwsZero}
/-- The non-negative cone `W^{≥ 0} = {x ∈ W | 0 ≤ x}` of a quasi-Wajsberg* algebra. -/
def qwsNonnegSet : Set W := {x | qwsLe qwsZero x}
/-- The image `W⁺ = {x⁺ | x ∈ W}` of the positive-part operation on `W`. -/
def qwsPosRange : Set W := Set.range (qwsPos : W → W)
/-- The image `W⁻ = {x⁻ | x ∈ W}` of the negative-part operation on `W`. -/
def qwsNegPartRange : Set W := Set.range (qwsNegPart : W → W)
/-- Unfolding equation for `qwsNonposSet`. -/
theorem qwsNonposSet_def : qwsNonposSet W = {x | qwsLe x qwsZero} := by rfl
/-- Unfolding equation for `qwsNonnegSet`. -/
theorem qwsNonnegSet_def : qwsNonnegSet W = {x | qwsLe qwsZero x} := by rfl
/-- Unfolding equation for `qwsPosRange`. -/
theorem qwsPosRange_def : qwsPosRange W = Set.range (qwsPos : W → W) := by rfl
/-- Unfolding equation for `qwsNegPartRange`. -/
theorem qwsNegPartRange_def : qwsNegPartRange W = Set.range (qwsNegPart : W → W) := by rfl
end ConeDefs

/-- Membership characterization for `qwsNonposSet`. -/
@[simp] theorem mem_qwsNonposSet_iff (x : W) : x ∈ qwsNonposSet W ↔ qwsLe x qwsZero := by rfl
/-- Membership characterization for `qwsNonnegSet`. -/
@[simp] theorem mem_qwsNonnegSet_iff (x : W) : x ∈ qwsNonnegSet W ↔ qwsLe qwsZero x := by rfl
/-- Membership characterization for `qwsPosRange`. -/
@[simp] theorem mem_qwsPosRange_iff (y : W) :
    y ∈ qwsPosRange W ↔ ∃ x : W, qwsPos x = y := by rfl
/-- Membership characterization for `qwsNegPartRange`. -/
@[simp] theorem mem_qwsNegPartRange_iff (z : W) :
    z ∈ qwsNegPartRange W ↔ ∃ x : W, qwsNegPart x = z := by rfl

/-- Every negative part is non-positive: `x⁻ ≤ 0`. -/
theorem qwsNegPart_qwsLe_qwsZero (x : W) : qwsLe (qwsNegPart x) qwsZero := by
  rw [qwsLe_def, qwsNegPart_qwsSup_zero, qwsZero_qwsImp_qwsZero]

/-- Every positive part is non-negative: `0 ≤ x⁺`. -/
theorem qwsZero_qwsLe_qwsPos (x : W) : qwsLe qwsZero (qwsPos x) := by
  rw [qwsLe_def, qwsSup_comm, qwsPos_qwsSup_zero]

variable (W) in
/-- Inclusion `W⁺ ⊆ W^{≥ 0}`: every element in the range of `qwsPos` is non-negative. -/
theorem qwsPosRange_subset_qwsNonnegSet : qwsPosRange W ⊆ qwsNonnegSet W := fun y hy ↦ by
  obtain ⟨x, rfl⟩ := (mem_qwsPosRange_iff y).mp hy
  exact (mem_qwsNonnegSet_iff _).mpr (qwsZero_qwsLe_qwsPos x)

variable (W) in
/-- Inclusion `W⁻ ⊆ W^{≤ 0}`: every element in the range of `qwsNegPart` is non-positive. -/
theorem qwsNegPartRange_subset_qwsNonposSet : qwsNegPartRange W ⊆ qwsNonposSet W := fun z hz ↦ by
  obtain ⟨x, rfl⟩ := (mem_qwsNegPartRange_iff z).mp hz
  exact (mem_qwsNonposSet_iff _).mpr (qwsNegPart_qwsLe_qwsZero x)

end SignCones

/-- Sign benchmark on `cartesianSquareQWS`: `1 = ⟨1, 0⟩` is strictly positive, `¬1 = ⟨-1, 0⟩` is
strictly negative, while the non-regular element `⟨0, 1⟩` is both non-negative and non-positive
yet neither strictly positive nor strictly negative (`0 → ⟨0, 1⟩ = 0`). -/
theorem cartesianSquareQWS_sign_witness :
    @IsQWSPos _ cartesianSquareQWS (@qwsOne _ cartesianSquareQWS) ∧
    @IsQWSNeg _ cartesianSquareQWS (@qwsNeg _ cartesianSquareQWS (@qwsOne _ cartesianSquareQWS)) ∧
    @IsQWSNonneg _ cartesianSquareQWS (wsZero, wsOne) ∧
    @IsQWSNonpos _ cartesianSquareQWS (wsZero, wsOne) ∧
    ¬ @IsQWSPos _ cartesianSquareQWS (wsZero, wsOne) ∧
    ¬ @IsQWSNeg _ cartesianSquareQWS (wsZero, wsOne) := by
  let _ := cartesianSquareQWS
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [cartesianSquareQWS_qwsLe_iff, cartesianSquareQWS_qwsZero, cartesianSquareQWS_qwsOne,
      ← Subtype.coe_le_coe, StandardWajsbergStar.val_wsZero, StandardWajsbergStar.val_wsOne]
    exact zero_le_one
  · rw [qwsZero_qwsImp_qwsOne]; exact not_isFlat_cartesianSquareQWS
  · rw [cartesianSquareQWS_qwsLe_iff, cartesianSquareQWS_qwsNeg, cartesianSquareQWS_qwsOne,
      cartesianSquareQWS_qwsZero, ← Subtype.coe_le_coe, StandardWajsbergStar.val_wsNeg,
      StandardWajsbergStar.val_wsOne, StandardWajsbergStar.val_wsZero]
    linarith
  · rw [qwsZero_qwsImp_neg_one]; intro h
    have hv := congrArg (fun p : StandardWajsbergStar × StandardWajsbergStar ↦ (p.1 : ℝ)) h
    rw [cartesianSquareQWS_qwsZero, cartesianSquareQWS_qwsNeg, cartesianSquareQWS_qwsOne,
      StandardWajsbergStar.val_wsZero, StandardWajsbergStar.val_wsNeg,
      StandardWajsbergStar.val_wsOne] at hv
    linarith
  · rw [isQWSNonneg_iff, cartesianSquareQWS_qwsLe_iff, cartesianSquareQWS_qwsZero]
  · rw [isQWSNonpos_iff, cartesianSquareQWS_qwsLe_iff, cartesianSquareQWS_qwsZero]
  · rw [isQWSPos_iff, cartesianSquareQWS_qwsZero, cartesianSquareQWS_qwsImp, wsZero_wsImp]
    exact fun ⟨_, hne⟩ ↦ hne rfl
  · rw [isQWSNeg_iff, cartesianSquareQWS_qwsZero, cartesianSquareQWS_qwsImp, wsZero_wsImp]
    exact fun ⟨_, hne⟩ ↦ hne rfl

/-! ### Mutual Term Equivalence Between Quasi-MV* and Quasi-Wajsberg* Algebras -/

/-- Under the forward translation `toQuasiWajsbergStarAlgebra A` of a quasi-MV* algebra `A`, the
derived quasi-Wajsberg* join `((x⁺ → y⁺)⁺ → (¬x)⁻) → ((y⁻ → x⁻)⁻ → x⁻)` coincides with the
quasi-MV* join `qmvSup x y`. -/
theorem toQuasiWajsbergStar_qwsSup_eq_qmvSup (A : Type*) [QuasiMVStarAlgebra A] (x y : A) :
    @qwsSup A (QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra A) x y = qmvSup x y := by
  let _ := QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra A
  rw [qwsSup_def]
  simp only [toQuasiWajsbergStarAlgebra_qwsImp, toQuasiWajsbergStarAlgebra_qwsNeg,
    toQuasiWajsbergStarAlgebra_qwsPos, toQuasiWajsbergStarAlgebra_qwsNegPart]
  have hnp (z : A) :
      qmvNeg (qmvNegPart (qmvNeg (qmvAdd z qmvZero))) = qmvPos (qmvAdd z qmvZero) := by
    rw [qmvNegPart_of_isRegular (isRegular_neg (isRegular_qmvAdd _ _)), qmvPos_add_zero_eq,
      qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvNeg_qmvNeg, qmvAdd_zero_right]
  have hL : qmvNeg (qmvAdd (qmvNeg (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))))
      (qmvNegPart (qmvNeg x))) =
      qmvAdd (qmvPos x) (qmvPos (qmvAdd (qmvNeg (qmvPos x)) (qmvPos y))) := by
    rw [← qmvAdd_zero_right _ (qmvNegPart (qmvNeg x)), qmvNegPart_add_zero, qmvNeg_qmvAdd_qmvZero,
      qmvNeg_qmvAdd, qmvNeg_qmvNeg, hnp, ← qmvPos_add_zero, qmvAdd_zero_right, qmvAdd_comm]
  have hswap : qmvAdd (qmvNeg (qmvNegPart y)) (qmvNegPart x) =
      qmvNeg (qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y)) := by
    rw [qmvNeg_qmvAdd, qmvNeg_qmvNeg, qmvAdd_comm]
  have hR : qmvAdd (qmvNeg (qmvNegPart (qmvAdd (qmvNeg (qmvNegPart y)) (qmvNegPart x))))
      (qmvNegPart x) =
      qmvAdd (qmvNegPart x) (qmvPos (qmvAdd (qmvNeg (qmvNegPart x)) (qmvNegPart y))) := by
    rw [hswap, qmvNegPart_of_isRegular (isRegular_neg (isRegular_qmvAdd _ _)),
      qmvPos_of_isRegular (isRegular_qmvAdd _ _), qmvNeg_qmvAdd, qmvNeg_qmvAdd, qmvNeg_qmvNeg,
      qmvNeg_qmvNeg, qmvAdd_comm]
  rw [hL, hR, qmvSup_def]

/-- Extensional characterization of `toQuasiWajsbergStarAlgebra A` by its defining operations
`x → y = (-x) ⊕ y`, `¬x = -x`, `x⁺`, `x⁻`, and `1`. -/
theorem eq_toQuasiWajsbergStarAlgebra_iff (A : Type*) [QuasiMVStarAlgebra A]
    (instW : QuasiWajsbergStarAlgebra A) :
    instW = QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra A ↔
      (∀ x y : A, @qwsImp A instW x y = qmvAdd (qmvNeg x) y) ∧
      (∀ x : A, @qwsNeg A instW x = qmvNeg x) ∧ (∀ x : A, @qwsPos A instW x = qmvPos x) ∧
      (∀ x : A, @qwsNegPart A instW x = qmvNegPart x) ∧ @qwsOne A instW = qmvOne :=
  ⟨fun h ↦ h ▸ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩,
    fun ⟨hImp, hNeg, hPos, hNegPart, hOne⟩ ↦
      QuasiWajsbergStarAlgebra.ext_inst hImp hNeg hPos hNegPart hOne⟩

/-- Existence and uniqueness of the quasi-Wajsberg* algebra `f(A)` induced on a quasi-MV* algebra
`A` by `x → y = (-x) ⊕ y` and `¬x = -x`, retaining `⁺`, `⁻`, and `1`. -/
theorem existsUnique_quasiWajsbergStar_of_quasiMVStar (A : Type*) [QuasiMVStarAlgebra A] :
    ∃! instW : QuasiWajsbergStarAlgebra A,
      (∀ x y : A, @qwsImp A instW x y = qmvAdd (qmvNeg x) y) ∧
      (∀ x : A, @qwsNeg A instW x = qmvNeg x) ∧ (∀ x : A, @qwsPos A instW x = qmvPos x) ∧
      (∀ x : A, @qwsNegPart A instW x = qmvNegPart x) ∧ @qwsOne A instW = qmvOne :=
  ⟨QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra A,
    (eq_toQuasiWajsbergStarAlgebra_iff A _).mp rfl,
    fun instW h ↦ (eq_toQuasiWajsbergStarAlgebra_iff A instW).mpr h⟩

/-- Applying `toQuasiWajsbergStarAlgebra` to `cartesianSquareQMV` yields a quasi-Wajsberg* algebra
on `[-1, 1] × [-1, 1]` distinct from `cartesianSquareQWS`: at `⟨0, -1⟩`, `⁺` evaluates to `⟨0, 0⟩`
in the former and to `⟨0, -1⟩` in the latter. -/
theorem toQuasiWajsbergStarAlgebra_cartesianSquareQMV_ne :
    @QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra _ cartesianSquareQMV ≠ cartesianSquareQWS := by
  intro h
  let x : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 := (msZero, msNeg msOne)
  have hpos := congrArg (fun inst ↦ ((@qwsPos _ inst x).2 : ℝ)) h
  dsimp only [x] at hpos
  rw [@toQuasiWajsbergStarAlgebra_qwsPos _ cartesianSquareQMV,
    cartesianSquareQMV_qmvPos_snd_val, cartesianSquareQWS_qwsPos, StandardMVStar.val_msNeg,
    StandardMVStar.val_msOne] at hpos
  norm_num at hpos

/-- The translated Cartesian-square quasi-Wajsberg* algebra `f(cartesianSquareQMV)` and the direct
Cartesian-square quasi-Wajsberg* algebra `cartesianSquareQWS` are not even isomorphic: in
`cartesianSquareQWS`, `⟨0, -1⟩` is nonzero and fixed by both `⁺` and `⁻`, whereas in
`f(cartesianSquareQMV)` only `⟨0, 0⟩` is fixed by both `⁺` and `⁻`. -/
theorem isEmpty_quasiWajsbergStarEquiv_cartesianSquare :
    IsEmpty (@QuasiWajsbergStarEquiv _ _
      (@QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra _ cartesianSquareQMV)
      cartesianSquareQWS) := by
  let inst₁ := @QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra _ cartesianSquareQMV
  let inst₂ := cartesianSquareQWS
  refine ⟨fun e ↦ ?_⟩
  let v : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 := (wsZero, wsNeg wsOne)
  have hv_pos : @qwsPos _ inst₂ v = v := by
    rw [cartesianSquareQWS_qwsPos]; exact Prod.ext WajsbergStarAlgebra.posPart_zero rfl
  have hv_neg : @qwsNegPart _ inst₂ v = v := by
    rw [cartesianSquareQWS_qwsNegPart]; exact Prod.ext WajsbergStarAlgebra.negPart_zero rfl
  let eSymm := @QuasiWajsbergStarEquiv.symm _ _ inst₁ inst₂ e
  let u := eSymm v
  have hu_pos : @qwsPos _ inst₁ u = u := by
    have hp := @QuasiWajsbergStarEquiv.map_qwsPos _ _ inst₂ inst₁ eSymm v
    rwa [hv_pos, eq_comm] at hp
  have hu_neg : @qwsNegPart _ inst₁ u = u := by
    have hn := @QuasiWajsbergStarEquiv.map_qwsNegPart _ _ inst₂ inst₁ eSymm v
    rwa [hv_neg, eq_comm] at hn
  have h1p := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ (p.1 : ℝ)) hu_pos
  have h1n := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ (p.1 : ℝ)) hu_neg
  have h2p := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ (p.2 : ℝ)) hu_pos
  have h2n := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ (p.2 : ℝ)) hu_neg
  rw [@toQuasiWajsbergStarAlgebra_qwsPos _ cartesianSquareQMV,
    cartesianSquareQMV_qmvPos_fst_val] at h1p
  rw [@toQuasiWajsbergStarAlgebra_qwsNegPart _ cartesianSquareQMV,
    cartesianSquareQMV_qmvNegPart_fst_val] at h1n
  rw [@toQuasiWajsbergStarAlgebra_qwsPos _ cartesianSquareQMV,
    cartesianSquareQMV_qmvPos_snd_val] at h2p
  rw [@toQuasiWajsbergStarAlgebra_qwsNegPart _ cartesianSquareQMV,
    cartesianSquareQMV_qmvNegPart_snd_val] at h2n
  have hu_zero : u = @qwsZero _ inst₁ := by
    rw [@toQuasiWajsbergStarAlgebra_qwsZero _ cartesianSquareQMV, cartesianSquareQMV_qmvZero]
    exact Prod.ext
      (Subtype.ext ((le_antisymm (h1n ▸ min_le_left 0 _) (h1p ▸ le_max_left 0 _)).trans
        StandardMVStar.val_msZero.symm))
      (Subtype.ext ((le_antisymm (h2n ▸ min_le_left 0 _) (h2p ▸ le_max_left 0 _)).trans
        StandardMVStar.val_msZero.symm))
  have hev : e u = v := @QuasiWajsbergStarEquiv.apply_symm_apply _ _ inst₁ inst₂ e v
  rw [hu_zero, @QuasiWajsbergStarEquiv.map_qwsZero _ _ inst₁ inst₂ e] at hev
  have hv_val := congrArg (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 ↦ (p.2 : ℝ)) hev.symm
  dsimp only [v, inst₂] at hv_val
  rw [cartesianSquareQWS_qwsZero, StandardWajsbergStar.val_wsNeg,
    StandardWajsbergStar.val_wsOne, StandardWajsbergStar.val_wsZero] at hv_val
  norm_num at hv_val

/-- Under the backward translation `toQuasiMVStarAlgebra W` of a quasi-Wajsberg* algebra `W`, the
derived quasi-MV* join `(x⁺ ⊕ (-x⁺ ⊕ y⁺)⁺) ⊕ (x⁻ ⊕ (-x⁻ ⊕ y⁻)⁺)` coincides with the
quasi-Wajsberg* join `qwsSup x y`. -/
theorem toQuasiMVStar_qmvSup_eq_qwsSup (W : Type*) [QuasiWajsbergStarAlgebra W] (x y : W) :
    @qmvSup W (QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra W) x y = qwsSup x y := by
  let _ := QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra W
  rw [QuasiMVStarAlgebra.qmvSup_def]
  simp only [toQuasiMVStarAlgebra_qmvAdd, toQuasiMVStarAlgebra_qmvNeg,
    toQuasiMVStarAlgebra_qmvPos, toQuasiMVStarAlgebra_qmvNegPart, qwsNeg_qwsNeg]
  have hL : qwsNeg (qwsImp (qwsNeg (qwsPos x)) (qwsPos (qwsImp (qwsPos x) (qwsPos y)))) =
      qwsImp (qwsPos (qwsImp (qwsPos x) (qwsPos y))) (qwsNegPart (qwsNeg x)) := by
    rw [qwsNeg_qwsImp, qwsImp_qwsNegPart_neg]
  have hR : qwsImp (qwsNeg (qwsNegPart x)) (qwsPos (qwsImp (qwsNegPart x) (qwsNegPart y))) =
      qwsImp (qwsNegPart (qwsImp (qwsNegPart y) (qwsNegPart x))) (qwsNegPart x) := by
    rw [qwsNeg_imp_swap, ← qwsNegPart_neg_qwsImp, qwsNeg_qwsImp]
  rw [hL, hR, ← qwsSup_def]

/-- Extensional characterization of `toQuasiMVStarAlgebra W` by its defining operations
`0 = x → x`, `x ⊕ y = (¬x) → y`, `-x = ¬x`, `x⁺`, `x⁻`, and `1`. -/
theorem eq_toQuasiMVStarAlgebra_iff (W : Type*) [QuasiWajsbergStarAlgebra W]
    (instA : QuasiMVStarAlgebra W) :
    instA = QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra W ↔
      (∀ x : W, @qmvZero W instA = qwsImp x x) ∧
      (∀ x y : W, @qmvAdd W instA x y = qwsImp (qwsNeg x) y) ∧
      (∀ x : W, @qmvNeg W instA x = qwsNeg x) ∧ (∀ x : W, @qmvPos W instA x = qwsPos x) ∧
      (∀ x : W, @qmvNegPart W instA x = qwsNegPart x) ∧ @qmvOne W instA = qwsOne :=
  ⟨fun h ↦ h ▸ ⟨fun x ↦ qwsZero_eq_qwsImp_self x, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ rfl, rfl⟩,
    fun ⟨hZero, hAdd, hNeg, hPos, hNegPart, hOne⟩ ↦
      QuasiMVStarAlgebra.ext_inst hAdd hNeg hPos hNegPart
        ((hZero qwsOne).trans qwsZero_def.symm) hOne⟩

/-- Existence and uniqueness of the quasi-MV* algebra `g(W)` induced on a quasi-Wajsberg* algebra
`W` by `0 = x → x`, `x ⊕ y = (¬x) → y`, and `-x = ¬x`, retaining `⁺`, `⁻`, and `1`. -/
theorem existsUnique_quasiMVStar_of_quasiWajsbergStar (W : Type*) [QuasiWajsbergStarAlgebra W] :
    ∃! instA : QuasiMVStarAlgebra W,
      (∀ x : W, @qmvZero W instA = qwsImp x x) ∧
      (∀ x y : W, @qmvAdd W instA x y = qwsImp (qwsNeg x) y) ∧
      (∀ x : W, @qmvNeg W instA x = qwsNeg x) ∧ (∀ x : W, @qmvPos W instA x = qwsPos x) ∧
      (∀ x : W, @qmvNegPart W instA x = qwsNegPart x) ∧ @qmvOne W instA = qwsOne :=
  ⟨QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra W,
    (eq_toQuasiMVStarAlgebra_iff W _).mp rfl,
    fun instA h ↦ (eq_toQuasiMVStarAlgebra_iff W instA).mpr h⟩

/-- Applying `toQuasiMVStarAlgebra` to `cartesianSquareQWS` yields a quasi-MV* algebra structure
on `[-1, 1] × [-1, 1]` distinct from `cartesianSquareQMV`. -/
theorem toQuasiMVStarAlgebra_cartesianSquareQWS_ne :
    @QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra _ cartesianSquareQWS ≠ cartesianSquareQMV := by
  intro h
  have h' := congrArg (fun inst ↦ @QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra _ inst) h
  rw [@toQuasiWajsbergStarAlgebra_toQuasiMVStarAlgebra _ cartesianSquareQWS] at h'
  exact toQuasiWajsbergStarAlgebra_cartesianSquareQMV_ne h'.symm

/-- The translated Cartesian-square quasi-MV* algebra `g(cartesianSquareQWS)` and the direct
Cartesian-square quasi-MV* algebra `cartesianSquareQMV` are not isomorphic. -/
theorem isEmpty_quasiMVStarEquiv_cartesianSquare :
    IsEmpty (@QuasiMVStarEquiv _ _
      (@QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra _ cartesianSquareQWS)
      cartesianSquareQMV) := by
  refine ⟨fun e ↦ isEmpty_quasiWajsbergStarEquiv_cartesianSquare.false ?_⟩
  let eW := @QuasiMVStarEquiv.equivQuasiWajsbergStarEquiv _ _
    (@QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra _ cartesianSquareQWS) cartesianSquareQMV e
  rw [@toQuasiWajsbergStarAlgebra_toQuasiMVStarAlgebra _ cartesianSquareQWS] at eW
  exact @QuasiWajsbergStarEquiv.symm _ _ cartesianSquareQWS
    (@QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra _ cartesianSquareQMV) eW

/-- Mutually inverse correspondence between `QuasiMVStarAlgebra` and `QuasiWajsbergStarAlgebra`
structures on `A`: `g(f(A)) = A`, `f(g(W)) = W`, and `LeftInverse`/`RightInverse` for
`quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A`. -/
theorem quasiMVStar_quasiWajsbergStar_roundTrip (A : Type*) :
    (∀ instA : QuasiMVStarAlgebra A,
      @QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra A
        (@QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra A instA) = instA) ∧
    (∀ instW : QuasiWajsbergStarAlgebra A,
      @QuasiMVStarAlgebra.toQuasiWajsbergStarAlgebra A
        (@QuasiWajsbergStarAlgebra.toQuasiMVStarAlgebra A instW) = instW) ∧
    Function.LeftInverse (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A).symm
      (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A) ∧
    Function.RightInverse (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A).symm
      (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A) :=
  ⟨fun instA ↦ @QuasiMVStarAlgebra.ext_inst A _ instA
      (fun x y ↦ congrArg (@qmvAdd A instA · y) (@qmvNeg_qmvNeg A instA x))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (@qmvNeg_qmvAdd_self A instA qmvOne) rfl,
    fun instW ↦ @QuasiWajsbergStarAlgebra.ext_inst A _ instW
      (fun x y ↦ congrArg (@qwsImp A instW · y) (@qwsNeg_qwsNeg A instW x))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl,
    (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A).left_inv,
    (quasiMVStarAlgebraEquivQuasiWajsbergStarAlgebra A).right_inv⟩

/-! ### Wajsberg*-Algebras and Regular Term Equivalence -/

/-- Extensional characterization of `MVStarAlgebra.toWajsbergStarAlgebra A` by `x → y = (-x) ⊕ y`,
`¬x = -x`, and `1 = 1`. -/
theorem eq_toWajsbergStarAlgebra_iff (A : Type*) [MVStarAlgebra A]
    (instM : WajsbergStarAlgebra A) :
    instM = MVStarAlgebra.toWajsbergStarAlgebra A ↔
      (∀ x y : A, @wsImp A instM x y = msAdd (msNeg x) y) ∧
      (∀ x : A, @wsNeg A instM x = msNeg x) ∧ @wsOne A instM = msOne :=
  ⟨fun h ↦ h ▸ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩,
    fun ⟨hImp, hNeg, hOne⟩ ↦ WajsbergStarAlgebra.ext_inst hImp hNeg hOne⟩

/-- Existence and uniqueness of the Wajsberg*-algebra `f(A)` induced on an MV*-algebra `A` by
`x → y = (-x) ⊕ y`, `¬x = -x`, and `1 = 1`. -/
theorem existsUnique_wajsbergStar_of_mvStar (A : Type*) [MVStarAlgebra A] :
    ∃! instM : WajsbergStarAlgebra A,
      (∀ x y : A, @wsImp A instM x y = msAdd (msNeg x) y) ∧
      (∀ x : A, @wsNeg A instM x = msNeg x) ∧ @wsOne A instM = msOne :=
  ⟨MVStarAlgebra.toWajsbergStarAlgebra A,
    (eq_toWajsbergStarAlgebra_iff A _).mp rfl,
    fun instM h ↦ (eq_toWajsbergStarAlgebra_iff A instM).mpr h⟩

/-- Extensional characterization of `WajsbergStarAlgebra.toMVStarAlgebra M` by `0 = x → x`,
`x ⊕ y = (¬x) → y`, `-x = ¬x`, and `1 = 1`. -/
theorem eq_toMVStarAlgebra_iff (M : Type*) [WajsbergStarAlgebra M] (instA : MVStarAlgebra M) :
    instA = WajsbergStarAlgebra.toMVStarAlgebra M ↔
      (∀ x : M, @msZero M instA = wsImp x x) ∧
      (∀ x y : M, @msAdd M instA x y = wsImp (wsNeg x) y) ∧
      (∀ x : M, @msNeg M instA x = wsNeg x) ∧ @msOne M instA = wsOne :=
  ⟨fun h ↦ h ▸ ⟨fun x ↦ (wsImp_self x).symm, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩,
    fun ⟨hZero, hAdd, hNeg, hOne⟩ ↦
      MVStarAlgebra.ext_inst hAdd hNeg ((hZero wsOne).trans wsZero_def.symm) hOne⟩

/-- Existence and uniqueness of the MV*-algebra `g(M)` induced on a Wajsberg*-algebra `M` by
`0 = x → x`, `x ⊕ y = (¬x) → y`, `-x = ¬x`, and `1 = 1`. -/
theorem existsUnique_mvStar_of_wajsbergStar (M : Type*) [WajsbergStarAlgebra M] :
    ∃! instA : MVStarAlgebra M,
      (∀ x : M, @msZero M instA = wsImp x x) ∧
      (∀ x y : M, @msAdd M instA x y = wsImp (wsNeg x) y) ∧
      (∀ x : M, @msNeg M instA x = wsNeg x) ∧ @msOne M instA = wsOne :=
  ⟨WajsbergStarAlgebra.toMVStarAlgebra M,
    (eq_toMVStarAlgebra_iff M _).mp rfl,
    fun instA h ↦ (eq_toMVStarAlgebra_iff M instA).mpr h⟩

/-- Mutually inverse correspondence between `MVStarAlgebra` and `WajsbergStarAlgebra` structures
on `A`: `g(f(A)) = A`, `f(g(M)) = M`, and `LeftInverse`/`RightInverse` for
`mvStarAlgebraEquivWajsbergStarAlgebra A`. -/
theorem mvStar_wajsbergStar_roundTrip (A : Type*) :
    (∀ instA : MVStarAlgebra A,
      @WajsbergStarAlgebra.toMVStarAlgebra A
        (@MVStarAlgebra.toWajsbergStarAlgebra A instA) = instA) ∧
    (∀ instM : WajsbergStarAlgebra A,
      @MVStarAlgebra.toWajsbergStarAlgebra A
        (@WajsbergStarAlgebra.toMVStarAlgebra A instM) = instM) ∧
    Function.LeftInverse (mvStarAlgebraEquivWajsbergStarAlgebra A).symm
      (mvStarAlgebraEquivWajsbergStarAlgebra A) ∧
    Function.RightInverse (mvStarAlgebraEquivWajsbergStarAlgebra A).symm
      (mvStarAlgebraEquivWajsbergStarAlgebra A) :=
  ⟨fun instA ↦ @MVStarAlgebra.toMVStarAlgebra_toWajsbergStarAlgebra A instA,
    fun instM ↦ @WajsbergStarAlgebra.toWajsbergStarAlgebra_toMVStarAlgebra A instM,
    (mvStarAlgebraEquivWajsbergStarAlgebra A).left_inv,
    (mvStarAlgebraEquivWajsbergStarAlgebra A).right_inv⟩

/-! ### Natural Quasi-Ordering Properties and Errata Counterexamples -/

section NaturalQuasiOrder
variable {W : Type*} [QuasiWajsbergStarAlgebra W]

private lemma qwsLe_iff_regProjHom_wsLe (x y : W) :
    qwsLe x y ↔ wsLe (QuasiWajsbergStarAlgebra.regProjHom W x)
      (QuasiWajsbergStarAlgebra.regProjHom W y) := by
  rw [QuasiWajsbergStarAlgebra.RegularSubalgebra.wsLe_iff,
    QuasiWajsbergStarAlgebra.coe_regProjHom, QuasiWajsbergStarAlgebra.coe_regProjHom, qwsLe_def,
    qwsLe_def, ← qwsSup_eq_qwsSup_zero, qwsZero_qwsImp_idem]

private lemma qwsLe_iff_regProjHom_msLe (x y : W) :
    qwsLe x y ↔ @msLe (QuasiWajsbergStarAlgebra.RegularSubalgebra W)
      (WajsbergStarAlgebra.toMVStarAlgebra (QuasiWajsbergStarAlgebra.RegularSubalgebra W))
      (QuasiWajsbergStarAlgebra.regProjHom W x) (QuasiWajsbergStarAlgebra.regProjHom W y) := by
  rw [qwsLe_iff_regProjHom_wsLe, WajsbergStarAlgebra.toMVStarAlgebra_msLe_iff]

/-- Antisymmetry modulo regularization: if `x ≤ y` and `y ≤ x`, then `0 → x = 0 → y`. -/
theorem qwsZero_imp_eq_of_qwsLe_antisymm {x y : W} (hxy : qwsLe x y) (hyx : qwsLe y x) :
    qwsImp qwsZero x = qwsImp qwsZero y := by
  rw [qwsLe_def] at hxy hyx; rw [← hyx, qwsSup_comm, hxy]

/-- Bottom bound of the natural quasi-order: `¬1 ≤ x` for all `x`. -/
theorem qwsNeg_one_qwsLe (x : W) : qwsLe (qwsNeg (qwsOne : W)) x := by
  let _ := WajsbergStarAlgebra.toMVStarAlgebra (QuasiWajsbergStarAlgebra.RegularSubalgebra W)
  rw [qwsLe_iff_regProjHom_msLe, (QuasiWajsbergStarAlgebra.regProjHom W).map_qwsNeg,
    (QuasiWajsbergStarAlgebra.regProjHom W).map_qwsOne]
  exact MVStarAlgebra.neg_one_msLe (QuasiWajsbergStarAlgebra.regProjHom W x)
/-- Top bound of the natural quasi-order: `x ≤ 1` for all `x`. -/
theorem qwsLe_qwsOne (x : W) : qwsLe x qwsOne := by
  let _ := WajsbergStarAlgebra.toMVStarAlgebra (QuasiWajsbergStarAlgebra.RegularSubalgebra W)
  rw [qwsLe_iff_regProjHom_msLe, (QuasiWajsbergStarAlgebra.regProjHom W).map_qwsOne]
  exact MVStarAlgebra.msLe_one (QuasiWajsbergStarAlgebra.regProjHom W x)

/-- Every element is quasi-below its regularization: `x ≤ 0 → x`. -/
theorem qwsLe_qwsZero_imp (x : W) : qwsLe x (qwsImp qwsZero x) := by
  rw [qwsLe_def, qwsSup_zero_right, qwsSup_self, qwsZero_qwsImp_idem]
/-- Every regularization is quasi-below the original element: `0 → x ≤ x`. -/
theorem qwsZero_imp_qwsLe (x : W) : qwsLe (qwsImp qwsZero x) x := by
  rw [qwsLe_def, qwsSup_zero_left, qwsSup_self]

/-- Monotonicity of join in both arguments: `x ≤ y` and `u ≤ v` imply `x ∨ u ≤ y ∨ v`. -/
theorem qwsSup_mono {x y u v : W} (hxy : qwsLe x y) (huv : qwsLe u v) :
    qwsLe (qwsSup x u) (qwsSup y v) := by
  rw [qwsLe_def] at hxy huv ⊢
  calc qwsSup (qwsSup x u) (qwsSup y v)
      = qwsSup (qwsSup x y) (qwsSup u v) := by
          rw [← qwsSup_assoc, qwsSup_assoc u y v, qwsSup_comm u y, ← qwsSup_assoc, qwsSup_assoc]
    _ = qwsSup y v := by rw [hxy, huv, ← qwsSup_eq_qwsSup_zero]
    _ = qwsImp qwsZero (qwsSup y v) := (isRegular_qwsSup y v).symm

/-- Negation reverses the natural quasi-order: `¬x ≤ ¬y ↔ y ≤ x`. -/
theorem qwsNeg_qwsLe_qwsNeg_iff {x y : W} : qwsLe (qwsNeg x) (qwsNeg y) ↔ qwsLe y x := by
  let _ := WajsbergStarAlgebra.toMVStarAlgebra (QuasiWajsbergStarAlgebra.RegularSubalgebra W)
  rw [qwsLe_iff_regProjHom_msLe (qwsNeg x) (qwsNeg y), qwsLe_iff_regProjHom_msLe y x,
    (QuasiWajsbergStarAlgebra.regProjHom W).map_qwsNeg,
    (QuasiWajsbergStarAlgebra.regProjHom W).map_qwsNeg]
  exact MVStarAlgebra.msNeg_msLe_msNeg_iff
/-- Antitonicity of negation: if `x ≤ y`, then `¬y ≤ ¬x`. -/
theorem qwsNeg_anti {x y : W} (h : qwsLe x y) : qwsLe (qwsNeg y) (qwsNeg x) :=
  qwsNeg_qwsLe_qwsNeg_iff.mpr h

/-- Monotonicity of meet in both arguments: `x ≤ y` and `u ≤ v` imply `x ∧ u ≤ y ∧ v`. -/
theorem qwsInf_mono {x y u v : W} (hxy : qwsLe x y) (huv : qwsLe u v) :
    qwsLe (qwsInf x u) (qwsInf y v) := by
  rw [qwsInf_def, qwsInf_def]
  exact qwsNeg_anti (qwsSup_mono (qwsNeg_anti hxy) (qwsNeg_anti huv))

/-- Characterization of the natural quasi-order via meet: `x ≤ y ↔ x ∧ y = 0 → x`. -/
theorem qwsLe_iff_qwsInf_eq {x y : W} : qwsLe x y ↔ qwsInf x y = qwsImp qwsZero x := by
  rw [← qwsNeg_qwsLe_qwsNeg_iff, qwsLe_def, qwsSup_comm, qwsZero_qwsImp_qwsNeg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [qwsInf_def, h, qwsNeg_qwsNeg]
  · have h' := congrArg qwsNeg h
    rwa [qwsInf_def, qwsNeg_qwsNeg] at h'

/-- Implication is antitone in its first argument and monotone in its second argument:
`x ≤ y` and `u ≤ v` imply `y → u ≤ x → v`. -/
theorem qwsImp_mono {x y u v : W} (hxy : qwsLe x y) (huv : qwsLe u v) :
    qwsLe (qwsImp y u) (qwsImp x v) := by
  rw [qwsLe_iff_regProjHom_wsLe] at hxy huv ⊢
  rw [(QuasiWajsbergStarAlgebra.regProjHom W).map_qwsImp,
    (QuasiWajsbergStarAlgebra.regProjHom W).map_qwsImp]
  exact WajsbergStarAlgebra.wsImp_mono hxy huv

/-- Monotonicity of the positive-part operation: `x ≤ y` implies `x⁺ ≤ y⁺`. -/
theorem qwsPos_mono {x y : W} (h : qwsLe x y) : qwsLe (qwsPos x) (qwsPos y) := by
  rw [qwsLe_def, ← qwsPos_qwsSup, (qwsLe_def x y).mp h, qwsZero_qwsImp_qwsPos']
/-- Monotonicity of the negative-part operation: `x ≤ y` implies `x⁻ ≤ y⁻`. -/
theorem qwsNegPart_mono {x y : W} (h : qwsLe x y) : qwsLe (qwsNegPart x) (qwsNegPart y) := by
  rw [qwsLe_def, ← qwsNegPart_qwsSup, (qwsLe_def x y).mp h, qwsZero_qwsImp_qwsNegPart']

/-- Every element is quasi-above its negative part: `x⁻ ≤ x`. -/
theorem qwsNegPart_qwsLe (x : W) : qwsLe (qwsNegPart x) x := by
  have h1 : qwsSup (qwsPos (qwsNegPart x)) (qwsPos x) = qwsImp qwsZero (qwsPos x) := by
    rw [qwsSup_eq_qwsSup_zero, qwsZero_imp_qwsPos_qwsNegPart, qwsSup_zero_right, qwsSup_comm,
      qwsPos_qwsSup_zero]
  have h2 : qwsSup (qwsNegPart (qwsNegPart x)) (qwsNegPart x) =
      qwsImp qwsZero (qwsNegPart x) := by
    rw [qwsSup_eq_qwsSup_zero, qwsZero_imp_qwsNegPart_idem, qwsSup_self, qwsZero_qwsImp_idem]
  rw [qwsLe_def, qwsSup_eq_imp_pos_neg, h1, h2, ← qwsZero_qwsImp_qwsNeg, qwsImp_zero_both,
    ← qwsZero_qwsImp_eq_neg_pos_imp_negPart]
/-- Every element is quasi-below its positive part: `x ≤ x⁺`. -/
theorem qwsLe_qwsPos (x : W) : qwsLe x (qwsPos x) := by
  have h1 : qwsSup (qwsPos x) (qwsPos (qwsPos x)) = qwsImp qwsZero (qwsPos x) := by
    rw [qwsSup_eq_qwsSup_zero, qwsZero_imp_qwsPos_idem, qwsSup_self, qwsZero_qwsImp_idem]
  have h2 : qwsSup (qwsNegPart x) (qwsNegPart (qwsPos x)) = qwsZero := by
    rw [qwsSup_eq_qwsSup_zero, qwsZero_imp_qwsNegPart_qwsPos, qwsSup_zero_left,
      qwsNegPart_qwsSup_zero]
  rw [qwsLe_def, qwsSup_eq_imp_pos_neg, h1, h2, qwsNeg_imp_qwsZero]

variable (W) in
/-- The transposed meet inequality `x ≤ y → u ≤ v → y ∧ u ≤ x ∧ v` holds universally in a
quasi-Wajsberg* algebra `W` if and only if `W` is flat (`0 = 1`). -/
theorem forall_qwsInf_swap_le_iff_isFlat :
    (∀ x y u v : W, qwsLe x y → qwsLe u v → qwsLe (qwsInf y u) (qwsInf x v)) ↔
      QuasiWajsbergStarAlgebra.IsFlat W := by
  refine ⟨fun h ↦ ?_, fun hf _ _ _ _ _ _ ↦ ?_⟩
  · have h01 : qwsLe (qwsZero : W) qwsOne := qwsLe_qwsOne qwsZero
    have hswap := h qwsZero qwsOne qwsOne qwsOne h01 (qwsLe_refl qwsOne)
    rw [qwsInf_self, qwsZero_qwsImp_qwsOne, qwsLe_iff_qwsInf_eq.mp h01,
      qwsZero_qwsImp_qwsZero] at hswap
    have heq := qwsZero_qwsImp_eq_iff.mp ⟨h01, hswap⟩
    rw [qwsZero_qwsImp_qwsZero, qwsZero_qwsImp_qwsOne] at heq
    exact heq
  · rw [qwsLe_def, isFlat_iff_regular_eq_zero.mp hf _ (isRegular_qwsSup _ _),
      isFlat_iff_qwsZero_qwsImp_eq_zero.mp hf]

end NaturalQuasiOrder

/-- Counterexample on `cartesianSquareQWS` (`[-1, 1] × [-1, 1]`) refuting the transposed meet
inequality `x ≤ y → u ≤ v → y ∧ u ≤ x ∧ v`. -/
theorem not_forall_qwsInf_swap_le_cartesianSquareQWS :
    ¬ ∀ x y u v : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1,
      @qwsLe _ cartesianSquareQWS x y → @qwsLe _ cartesianSquareQWS u v →
        @qwsLe _ cartesianSquareQWS
          (@qwsInf _ cartesianSquareQWS y u) (@qwsInf _ cartesianSquareQWS x v) := by
  rw [@forall_qwsInf_swap_le_iff_isFlat _ cartesianSquareQWS]
  exact not_isFlat_cartesianSquareQWS

/-- Counterexample on the standard real Wajsberg* algebra `[-1, 1]` refuting the transposed meet
inequality `x ≤ y → u ≤ v → y ∧ u ≤ x ∧ v`. -/
theorem not_forall_qwsInf_swap_le_standardWajsbergStar :
    ¬ ∀ x y u v : Set.Icc (-1 : ℝ) 1,
      qwsLe x y → qwsLe u v → qwsLe (qwsInf y u) (qwsInf x v) := by
  rw [forall_qwsInf_swap_le_iff_isFlat]
  exact StandardWajsbergStar.not_isFlat

end Papers.arxiv_2503_14081
