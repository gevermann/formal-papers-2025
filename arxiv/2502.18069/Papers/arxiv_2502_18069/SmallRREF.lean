module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.Classification
import Mathlib.Tactic.DeriveFintype

/-!
# Reduced Row Echelon Normal Form for $[4, 2]$ Linear Codes

This module provides a canonical reduced row echelon form (RREF) parametrization `RREF2x4 F` of
all $2$-dimensional linear subspaces of $F^4$ over any field $F$, together with decidable
membership and permutation-action comparison criteria. It is used to verify exhaustively the
explicit length-$4$ quasi self-dual code classifications over $H_{23}$ (Section 6.1, $30$ classes
from the $130$ ternary $[4, 2]$ codes) and $H_{32}$ (Section 6.2, $13$ classes from the $35$ binary
$[4, 2]$ codes) of Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez,
*Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`).

## Main declarations

* `Papers.arxiv_2502_18069.RREF2x4`: canonical $2 \times 4$ RREF matrices of rank $2$ over `F`
  (6 pivot patterns: $(0, 1)$, $(0, 2)$, $(0, 3)$, $(1, 2)$, $(1, 3)$, $(2, 3)$).
* `Papers.arxiv_2502_18069.RREF2x4.toSubmodule`: the $[4, 2]$ linear code spanned by the two
  RREF rows, with `finrank_toSubmodule` and decidable membership criterion `mem_toSubmodule_iff`.
* `Papers.arxiv_2502_18069.exists_rref2x4_eq`: every $2$-dimensional subspace of $F^4$ equals
  `M.toSubmodule` for some `M : RREF2x4 F`.
* `Papers.arxiv_2502_18069.RREF2x4.permActLinear_toSubmodule_eq_iff`: decidable characterization
  of `permActLinear σ M₁.toSubmodule = M₂.toSubmodule` for prime-field $[4, 2]$ codes.

## Source correspondence

* Sections 6.1 and 6.2 (explicit length-$4$ QSD code classifications over $H_{23}$ and $H_{32}$):
  auxiliary RREF normal form supporting `SmallClassificationsH23` and `SmallClassificationsH32`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18069

/-- Canonical reduced row echelon form (RREF) of a $2 \times 4$ matrix of rank $2$ over `F`,
indexed by its two pivot columns $(p_1, p_2)$ with $0 \le p_1 < p_2 \le 3$. -/
inductive RREF2x4 (F : Type*)
  /-- Pivot columns $(0, 1)$: rows $(1, 0, a, b)$ and $(0, 1, c, d)$. -/
  | p01 (a b c d : F) : RREF2x4 F
  /-- Pivot columns $(0, 2)$: rows $(1, a, 0, b)$ and $(0, 0, 1, c)$. -/
  | p02 (a b c : F) : RREF2x4 F
  /-- Pivot columns $(0, 3)$: rows $(1, a, b, 0)$ and $(0, 0, 0, 1)$. -/
  | p03 (a b : F) : RREF2x4 F
  /-- Pivot columns $(1, 2)$: rows $(0, 1, 0, a)$ and $(0, 0, 1, b)$. -/
  | p12 (a b : F) : RREF2x4 F
  /-- Pivot columns $(1, 3)$: rows $(0, 1, a, 0)$ and $(0, 0, 0, 1)$. -/
  | p13 (a : F) : RREF2x4 F
  /-- Pivot columns $(2, 3)$: rows $(0, 0, 1, 0)$ and $(0, 0, 0, 1)$. -/
  | p23 : RREF2x4 F
  deriving DecidableEq, Fintype

namespace RREF2x4

/-- First pivot column of an `RREF2x4` matrix. -/
def piv1 {F : Type*} : RREF2x4 F → Fin 4
  | p01 _ _ _ _ => 0
  | p02 _ _ _ => 0
  | p03 _ _ => 0
  | p12 _ _ => 1
  | p13 _ => 1
  | p23 => 2

/-- Second pivot column of an `RREF2x4` matrix. -/
def piv2 {F : Type*} : RREF2x4 F → Fin 4
  | p01 _ _ _ _ => 1
  | p02 _ _ _ => 2
  | p03 _ _ => 3
  | p12 _ _ => 2
  | p13 _ => 3
  | p23 => 3

/-- First row of an `RREF2x4` matrix. -/
def row1 {F : Type*} [Zero F] [One F] : RREF2x4 F → Fin 4 → F
  | p01 a b _ _ => ![1, 0, a, b]
  | p02 a b _ => ![1, a, 0, b]
  | p03 a b => ![1, a, b, 0]
  | p12 a _ => ![0, 1, 0, a]
  | p13 a => ![0, 1, a, 0]
  | p23 => ![0, 0, 1, 0]

/-- Second row of an `RREF2x4` matrix. -/
def row2 {F : Type*} [Zero F] [One F] : RREF2x4 F → Fin 4 → F
  | p01 _ _ c d => ![0, 1, c, d]
  | p02 _ _ c => ![0, 0, 1, c]
  | p03 _ _ => ![0, 0, 0, 1]
  | p12 _ b => ![0, 0, 1, b]
  | p13 _ => ![0, 0, 0, 1]
  | p23 => ![0, 0, 0, 1]

/-- First row evaluated at the first pivot equals `1`. -/
@[simp] theorem row1_piv1 {F : Type*} [Zero F] [One F] (M : RREF2x4 F) :
    M.row1 M.piv1 = 1 := by cases M <;> rfl

/-- First row evaluated at the second pivot equals `0`. -/
@[simp] theorem row1_piv2 {F : Type*} [Zero F] [One F] (M : RREF2x4 F) :
    M.row1 M.piv2 = 0 := by cases M <;> rfl

/-- Second row evaluated at the first pivot equals `0`. -/
@[simp] theorem row2_piv1 {F : Type*} [Zero F] [One F] (M : RREF2x4 F) :
    M.row2 M.piv1 = 0 := by cases M <;> rfl

/-- Second row evaluated at the second pivot equals `1`. -/
@[simp] theorem row2_piv2 {F : Type*} [Zero F] [One F] (M : RREF2x4 F) :
    M.row2 M.piv2 = 1 := by cases M <;> rfl

/-- The $[4, 2]$ linear code spanned by the two rows of `M : RREF2x4 F`. -/
def toSubmodule {F : Type*} [Semiring F] (M : RREF2x4 F) : Submodule F (Fin 4 → F) :=
  Submodule.span F {M.row1, M.row2}

/-- Unfolding lemma for `RREF2x4.toSubmodule`. -/
theorem toSubmodule_def {F : Type*} [Semiring F] (M : RREF2x4 F) :
    M.toSubmodule = Submodule.span F {M.row1, M.row2} := rfl

/-- The two rows of an `RREF2x4` matrix are linearly independent over any field `F`. -/
theorem linearIndependent_rows {F : Type*} [Field F] (M : RREF2x4 F) :
    LinearIndependent F ![M.row1, M.row2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrFun hg M.piv1
  have h2 := congrFun hg M.piv2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, row1_piv1, row1_piv2, row2_piv1, row2_piv2, mul_one, mul_zero,
    add_zero, zero_add, Pi.zero_apply] at h1 h2
  fin_cases i
  · exact h1
  · exact h2

/-- Every `M : RREF2x4 F` spans a $2$-dimensional subspace of $F^4$. -/
theorem finrank_toSubmodule {F : Type*} [Field F] (M : RREF2x4 F) :
    Module.finrank F M.toSubmodule = 2 := by
  have hrange : Set.range ![M.row1, M.row2] = {M.row1, M.row2} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [toSubmodule_def, ← hrange, finrank_span_eq_card M.linearIndependent_rows, Fintype.card_fin]

/-- Decidable coordinatewise membership check for `M.toSubmodule`: `v` equals the linear
combination of `M.row1` and `M.row2` weighted by its pivot entries `v M.piv1` and `v M.piv2`. -/
def memCheck {F : Type*} [Semiring F] (M : RREF2x4 F) (v : Fin 4 → F) : Prop :=
  ∀ i : Fin 4, v i = v M.piv1 * M.row1 i + v M.piv2 * M.row2 i

/-- Decidability of `RREF2x4.memCheck`. -/
instance instDecidableMemCheck {F : Type*} [Semiring F] [DecidableEq F] (M : RREF2x4 F)
    (v : Fin 4 → F) : Decidable (M.memCheck v) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, v i = v M.piv1 * M.row1 i + v M.piv2 * M.row2 i))

/-- Membership in `M.toSubmodule` is equivalent to `M.memCheck v`. -/
theorem mem_toSubmodule_iff {F : Type*} [Field F] (M : RREF2x4 F) (v : Fin 4 → F) :
    v ∈ M.toSubmodule ↔ M.memCheck v := by
  rw [toSubmodule_def, Submodule.mem_span_pair, memCheck]
  constructor
  · rintro ⟨a, b, rfl⟩ i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · intro h
    refine ⟨v M.piv1, v M.piv2, ?_⟩
    ext i
    exact (h i).symm

/-- Decidable equality check for `permActLinear σ M₁.toSubmodule = M₂.toSubmodule` over
$\mathbb{F}_p$. -/
theorem permActLinear_toSubmodule_eq_iff {p : ℕ} [Fact (Nat.Prime p)] (σ : Equiv.Perm (Fin 4))
    (M₁ M₂ : RREF2x4 (ZMod p)) :
    permActLinear σ M₁.toSubmodule = M₂.toSubmodule ↔
      M₂.memCheck (M₁.row1 ∘ σ.symm) ∧ M₂.memCheck (M₁.row2 ∘ σ.symm) := by
  constructor
  · intro h
    have h1 : M₁.row1 ∘ σ.symm ∈ permActLinear σ M₁.toSubmodule := by
      rw [mem_permActLinear]
      have : (M₁.row1 ∘ σ.symm) ∘ σ = M₁.row1 := by ext i; simp
      rw [this]
      exact Submodule.subset_span (Set.mem_insert _ _)
    have h2 : M₁.row2 ∘ σ.symm ∈ permActLinear σ M₁.toSubmodule := by
      rw [mem_permActLinear]
      have : (M₁.row2 ∘ σ.symm) ∘ σ = M₁.row2 := by ext i; simp
      rw [this]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨(M₂.mem_toSubmodule_iff _).mp (h ▸ h1), (M₂.mem_toSubmodule_iff _).mp (h ▸ h2)⟩
  · rintro ⟨h1, h2⟩
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (by rw [finrank_permActLinear, M₁.finrank_toSubmodule, M₂.finrank_toSubmodule])
    intro y hy
    rw [mem_permActLinear, M₁.toSubmodule_def, Submodule.mem_span_pair] at hy
    obtain ⟨a, b, hab⟩ := hy
    have hy_eq : y = a • (M₁.row1 ∘ σ.symm) + b • (M₁.row2 ∘ σ.symm) := by
      ext i
      have hi := congrFun hab (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply] at hi ⊢
      exact hi.symm
    rw [hy_eq]
    exact M₂.toSubmodule.add_mem
      (M₂.toSubmodule.smul_mem a ((M₂.mem_toSubmodule_iff _).mpr h1))
      (M₂.toSubmodule.smul_mem b ((M₂.mem_toSubmodule_iff _).mpr h2))

end RREF2x4

private theorem eq_toSubmodule_of_rows_mem {F : Type*} [Field F] {C : Submodule F (Fin 4 → F)}
    (hC : Module.finrank F C = 2) (M : RREF2x4 F) (h1 : M.row1 ∈ C) (h2 : M.row2 ∈ C) :
    C = M.toSubmodule := by
  have hle : M.toSubmodule ≤ C := by
    rw [RREF2x4.toSubmodule_def, Submodule.span_le]
    rintro x (rfl | rfl) <;> assumption
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [M.finrank_toSubmodule, hC])).symm

private theorem exists_mem_not_mem_span_singleton {F : Type*} [Field F]
    {C : Submodule F (Fin 4 → F)} (hC : Module.finrank F C = 2) {u : Fin 4 → F} (hu0 : u ≠ 0) :
    ∃ w ∈ C, w ∉ Submodule.span F {u} := by
  have hnot : ¬ C ≤ Submodule.span F {u} := fun hle ↦ by
    have hmono := Submodule.finrank_mono hle
    rw [hC, finrank_span_singleton hu0] at hmono
    omega
  exact IsConcreteLE.not_le_iff_exists.mp hnot

/-- Every $2$-dimensional linear subspace of $F^4$ over any field $F$ equals `M.toSubmodule` for
some canonical reduced row echelon form `M : RREF2x4 F`. -/
theorem exists_rref2x4_eq {F : Type*} [Field F] (C : Submodule F (Fin 4 → F))
    (hC : Module.finrank F C = 2) : ∃ M : RREF2x4 F, C = M.toSubmodule := by
  by_cases h0 : ∃ v ∈ C, v 0 ≠ 0
  · obtain ⟨v₀, hv₀C, hv₀0⟩ := h0
    let u₀ : Fin 4 → F := (v₀ 0)⁻¹ • v₀
    have hu₀C : u₀ ∈ C := C.smul_mem _ hv₀C
    have hu₀0 : u₀ 0 = 1 := inv_mul_cancel₀ hv₀0
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ one_ne_zero (hu₀0 ▸ congrFun h 0)
    obtain ⟨w, hwC, hw_not⟩ := exists_mem_not_mem_span_singleton hC hu₀_ne
    let w' : Fin 4 → F := w - w 0 • u₀
    have hw'C : w' ∈ C := C.sub_mem hwC (C.smul_mem _ hu₀C)
    have hw'0 : w' 0 = 0 := by simp [w', hu₀0]
    have hw'_ne : w' ≠ 0 := fun h ↦ hw_not <|
      (sub_eq_zero.mp h) ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    by_cases h1 : w' 1 ≠ 0
    · let r₂ : Fin 4 → F := (w' 1)⁻¹ • w'
      have hr₂C : r₂ ∈ C := C.smul_mem _ hw'C
      have hr₂0 : r₂ 0 = 0 := by simp [r₂, hw'0]
      have hr₂1 : r₂ 1 = 1 := inv_mul_cancel₀ h1
      let r₁ : Fin 4 → F := u₀ - u₀ 1 • r₂
      have hr₁C : r₁ ∈ C := C.sub_mem hu₀C (C.smul_mem _ hr₂C)
      refine ⟨RREF2x4.p01 (r₁ 2) (r₁ 3) (r₂ 2) (r₂ 3), eq_toSubmodule_of_rows_mem hC _ ?_ ?_⟩
      · convert hr₁C using 1; ext i; fin_cases i <;> simp [RREF2x4.row1, r₁, hu₀0, hr₂0, hr₂1]
      · convert hr₂C using 1; ext i; fin_cases i <;> simp [RREF2x4.row2, hr₂0, hr₂1]
    · push Not at h1
      by_cases h2 : w' 2 ≠ 0
      · let r₂ : Fin 4 → F := (w' 2)⁻¹ • w'
        have hr₂C : r₂ ∈ C := C.smul_mem _ hw'C
        have hr₂0 : r₂ 0 = 0 := by simp [r₂, hw'0]
        have hr₂1 : r₂ 1 = 0 := by simp [r₂, h1]
        have hr₂2 : r₂ 2 = 1 := inv_mul_cancel₀ h2
        let r₁ : Fin 4 → F := u₀ - u₀ 2 • r₂
        have hr₁C : r₁ ∈ C := C.sub_mem hu₀C (C.smul_mem _ hr₂C)
        refine ⟨RREF2x4.p02 (r₁ 1) (r₁ 3) (r₂ 3), eq_toSubmodule_of_rows_mem hC _ ?_ ?_⟩
        · convert hr₁C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row1, r₁, hu₀0, hr₂0, hr₂1, hr₂2]
        · convert hr₂C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row2, hr₂0, hr₂1, hr₂2]
      · push Not at h2
        have h3 : w' 3 ≠ 0 := fun h3 ↦ hw'_ne (by ext i; fin_cases i <;> assumption)
        let r₂ : Fin 4 → F := (w' 3)⁻¹ • w'
        have hr₂C : r₂ ∈ C := C.smul_mem _ hw'C
        have hr₂0 : r₂ 0 = 0 := by simp [r₂, hw'0]
        have hr₂1 : r₂ 1 = 0 := by simp [r₂, h1]
        have hr₂2 : r₂ 2 = 0 := by simp [r₂, h2]
        have hr₂3 : r₂ 3 = 1 := inv_mul_cancel₀ h3
        let r₁ : Fin 4 → F := u₀ - u₀ 3 • r₂
        have hr₁C : r₁ ∈ C := C.sub_mem hu₀C (C.smul_mem _ hr₂C)
        refine ⟨RREF2x4.p03 (r₁ 1) (r₁ 2), eq_toSubmodule_of_rows_mem hC _ ?_ ?_⟩
        · convert hr₁C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row1, r₁, hu₀0, hr₂0, hr₂1, hr₂2, hr₂3]
        · convert hr₂C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row2, hr₂0, hr₂1, hr₂2, hr₂3]
  · push Not at h0
    by_cases h1 : ∃ v ∈ C, v 1 ≠ 0
    · obtain ⟨v₁, hv₁C, hv₁1⟩ := h1
      let u₁ : Fin 4 → F := (v₁ 1)⁻¹ • v₁
      have hu₁C : u₁ ∈ C := C.smul_mem _ hv₁C
      have hu₁0 : u₁ 0 = 0 := h0 u₁ hu₁C
      have hu₁1 : u₁ 1 = 1 := inv_mul_cancel₀ hv₁1
      have hu₁_ne : u₁ ≠ 0 := fun h ↦ one_ne_zero (hu₁1 ▸ congrFun h 1)
      obtain ⟨w, hwC, hw_not⟩ := exists_mem_not_mem_span_singleton hC hu₁_ne
      let w' : Fin 4 → F := w - w 1 • u₁
      have hw'C : w' ∈ C := C.sub_mem hwC (C.smul_mem _ hu₁C)
      have hw'0 : w' 0 = 0 := h0 w' hw'C
      have hw'1 : w' 1 = 0 := by simp [w', hu₁1]
      have hw'_ne : w' ≠ 0 := fun h ↦ hw_not <|
        (sub_eq_zero.mp h) ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      by_cases h2 : w' 2 ≠ 0
      · let r₂ : Fin 4 → F := (w' 2)⁻¹ • w'
        have hr₂C : r₂ ∈ C := C.smul_mem _ hw'C
        have hr₂0 : r₂ 0 = 0 := by simp [r₂, hw'0]
        have hr₂1 : r₂ 1 = 0 := by simp [r₂, hw'1]
        have hr₂2 : r₂ 2 = 1 := inv_mul_cancel₀ h2
        let r₁ : Fin 4 → F := u₁ - u₁ 2 • r₂
        have hr₁C : r₁ ∈ C := C.sub_mem hu₁C (C.smul_mem _ hr₂C)
        refine ⟨RREF2x4.p12 (r₁ 3) (r₂ 3), eq_toSubmodule_of_rows_mem hC _ ?_ ?_⟩
        · convert hr₁C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row1, r₁, hu₁0, hu₁1, hr₂0, hr₂1, hr₂2]
        · convert hr₂C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row2, hr₂0, hr₂1, hr₂2]
      · push Not at h2
        have h3 : w' 3 ≠ 0 := fun h3 ↦ hw'_ne (by ext i; fin_cases i <;> assumption)
        let r₂ : Fin 4 → F := (w' 3)⁻¹ • w'
        have hr₂C : r₂ ∈ C := C.smul_mem _ hw'C
        have hr₂0 : r₂ 0 = 0 := by simp [r₂, hw'0]
        have hr₂1 : r₂ 1 = 0 := by simp [r₂, hw'1]
        have hr₂2 : r₂ 2 = 0 := by simp [r₂, h2]
        have hr₂3 : r₂ 3 = 1 := inv_mul_cancel₀ h3
        let r₁ : Fin 4 → F := u₁ - u₁ 3 • r₂
        have hr₁C : r₁ ∈ C := C.sub_mem hu₁C (C.smul_mem _ hr₂C)
        refine ⟨RREF2x4.p13 (r₁ 2), eq_toSubmodule_of_rows_mem hC _ ?_ ?_⟩
        · convert hr₁C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row1, r₁, hu₁0, hu₁1, hr₂0, hr₂1, hr₂2, hr₂3]
        · convert hr₂C using 1
          ext i; fin_cases i <;> simp [RREF2x4.row2, hr₂0, hr₂1, hr₂2, hr₂3]
    · push Not at h1
      refine ⟨RREF2x4.p23, Submodule.eq_of_le_of_finrank_eq ?_
        (by rw [hC, RREF2x4.finrank_toSubmodule])⟩
      intro v hv
      rw [RREF2x4.mem_toSubmodule_iff]
      intro i
      fin_cases i <;> simp [RREF2x4.row1, RREF2x4.row2, RREF2x4.piv1, RREF2x4.piv2, h0 v hv,
        h1 v hv]

end Papers.arxiv_2502_18069
