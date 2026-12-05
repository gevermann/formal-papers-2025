module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor H. Fernandes, Jörg Koppitz, Tiwadee
   Musunthia, "Presentations for monoids of endomorphisms of a star graph", arXiv:2501.00222,
   https://arxiv.org/abs/2501.00222v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.PartialTransformation.Generation
public import Papers.arxiv_2501_00222.Descriptions

/-!
# Generators and Submonoid Generation for Star Graph Endomorphism Monoids

Explicit definitions, evaluation lemmas, and submonoid generation theorems for the six
generators `a₀`, `b₀`, `e₀`, `c₀`, `z`, `z₀` of the endomorphism monoids of
`SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`3 ≤ n`), following V. H. Fernandes, J. Koppitz,
and T. Musunthia (`arXiv:2501.00222v1`, Section 2, lines 419–475).

## Main declarations

- **Elementary generators (`3 ≤ n`)**: `Papers.arxiv_2501_00222.starGenA`,
  `Papers.arxiv_2501_00222.starGenB`, `Papers.arxiv_2501_00222.starGenE`,
  `Papers.arxiv_2501_00222.starGenC`, `Papers.arxiv_2501_00222.starGenZ`,
  `Papers.arxiv_2501_00222.starGenZ0`.
- **Small-`n = 3` identities**: `Papers.arxiv_2501_00222.starGenB_three`,
  `Papers.arxiv_2501_00222.starGenE_three`.
- **Submonoid generation (`3 ≤ n`)**:
  `Papers.arxiv_2501_00222.closure_starTZero_gens`,
  `Papers.arxiv_2501_00222.closure_starPTZero_gens`,
  `Papers.arxiv_2501_00222.closure_starGraph_endMonoid_gens`,
  `Papers.arxiv_2501_00222.closure_starGraph_strongWeakEndMonoid_gens`,
  `Papers.arxiv_2501_00222.closure_starGraph_weakEndMonoid_gens`.

## Source correspondence

`main.tex` (`arXiv:2501.00222v1`):
- Section 2 (`\label{basics}`, lines 419–453): definitions of `a₀`, `b₀`, `e₀`, `c₀`, `z`, `z₀`
  and membership in `wEnd S_n`.
- Section 2, Theorem 2.2 (`\label{basics}`, lines 455–475): generation of `End S_n`,
  `swEnd S_n`, and `wEnd S_n`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib SimpleGraph

namespace Papers.arxiv_2501_00222

open scoped Papers.arxiv_2501_00222

/-! ### 1. Elementary Generators `a₀`, `b₀`, `e₀`, `c₀`, `z`, `z₀` (`3 ≤ n`) -/

section Generators

/-- Generator `a₀` on `Fin n` (`3 ≤ n`): fixes `0`, swaps `1` and `2`, and fixes `x ≥ 3`. -/
def starGenA (n : ℕ) (hn : 3 ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op fun x : Fin n ↦
    if x = ⟨1, by omega⟩ then ⟨2, by omega⟩
    else if x = ⟨2, by omega⟩ then ⟨1, by omega⟩
    else x

/-- Generator `b₀` on `Fin n` (`3 ≤ n`): fixes `0` and cyclically shifts `1 ↦ 2 ↦ … ↦ n-1 ↦ 1`. -/
def starGenB (n : ℕ) (hn : 3 ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op fun x : Fin n ↦
    if x = ⟨0, by omega⟩ then ⟨0, by omega⟩
    else if h : x.1 + 1 < n then ⟨x.1 + 1, h⟩
    else ⟨1, by omega⟩

/-- Generator `e₀` on `Fin n` (`3 ≤ n`): fixes `0`, maps `2 ↦ 1`, and fixes `1` and `x ≥ 3`. -/
def starGenE (n : ℕ) (hn : 3 ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op fun x : Fin n ↦
    if x = ⟨2, by omega⟩ then ⟨1, by omega⟩ else x

/-- Generator `c₀` on `Fin n` (`3 ≤ n`): fixes `0`, maps `1 ↦ 0`, and fixes `x ≥ 2`. -/
def starGenC (n : ℕ) (hn : 3 ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op fun x : Fin n ↦
    if x = ⟨1, by omega⟩ then ⟨0, by omega⟩ else x

/-- Generator `z` on `Fin n` (`3 ≤ n`): maps `0 ↦ 1` and `x ↦ 0` for all `x ≠ 0`. -/
def starGenZ (n : ℕ) (hn : 3 ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  starFlip n (by omega) ⟨1, by omega⟩

/-- Generator `z₀` on `Fin n` (`3 ≤ n`): constant map sending every vertex to `0`. -/
def starGenZ0 (n : ℕ) (hn : 3 ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  starConst n ⟨0, by omega⟩

@[simp, grind =] theorem starGenA_apply (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    (starGenA n hn).unop x =
      if x = ⟨1, by omega⟩ then ⟨2, by omega⟩
      else if x = ⟨2, by omega⟩ then ⟨1, by omega⟩
      else x := rfl

@[simp, grind =] theorem starGenB_apply (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    (starGenB n hn).unop x =
      if x = ⟨0, by omega⟩ then ⟨0, by omega⟩
      else if h : x.1 + 1 < n then ⟨x.1 + 1, h⟩
      else ⟨1, by omega⟩ := rfl

@[simp, grind =] theorem starGenE_apply (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    (starGenE n hn).unop x = if x = ⟨2, by omega⟩ then ⟨1, by omega⟩ else x := rfl

@[simp, grind =] theorem starGenC_apply (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    (starGenC n hn).unop x = if x = ⟨1, by omega⟩ then ⟨0, by omega⟩ else x := rfl

theorem starGenA_mem_starTZero {n : ℕ} (hn : 3 ≤ n) :
    starGenA n hn ∈ starTZero n (by omega) := by
  refine ⟨by rw [starGenA_apply]; simp [Fin.ext_iff], fun x hx ↦ ?_⟩
  rw [starGenA_apply]
  split_ifs with h1 h2
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · exact hx

theorem starGenB_mem_starTZero {n : ℕ} (hn : 3 ≤ n) :
    starGenB n hn ∈ starTZero n (by omega) := by
  refine ⟨by rw [starGenB_apply]; simp, fun x hx ↦ ?_⟩
  rw [starGenB_apply]
  split_ifs with h0 hlt
  · exact absurd h0 hx
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

theorem starGenE_mem_starTZero {n : ℕ} (hn : 3 ≤ n) :
    starGenE n hn ∈ starTZero n (by omega) := by
  refine ⟨by rw [starGenE_apply]; simp [Fin.ext_iff], fun x hx ↦ ?_⟩
  rw [starGenE_apply]
  split_ifs with h2
  · simp [Fin.ext_iff]
  · exact hx

theorem starGenC_mem_starPTZero {n : ℕ} (hn : 3 ≤ n) :
    starGenC n hn ∈ starPTZero n (by omega) := by
  rw [mem_starPTZero_iff, starGenC_apply]
  simp [Fin.ext_iff]

theorem starGenZ_mem_endMonoid {n : ℕ} (hn : 3 ≤ n) :
    starGenZ n hn ∈ (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid :=
  starFlip_mem_starGraph_endMonoid (by omega) (by simp [Fin.ext_iff])

theorem starGenZ0_mem_strongWeakEndMonoid {n : ℕ} (hn : 3 ≤ n) :
    starGenZ0 n hn ∈ (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid :=
  starConst_mem_starGraph_strongWeakEndMonoid (by omega) ⟨0, by omega⟩

theorem starGenA_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    (starGenA n hn).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [starGenA_apply]; simp [Fin.ext_iff]

theorem starGenA_apply_one {n : ℕ} (hn : 3 ≤ n) :
    (starGenA n hn).unop ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
  rw [starGenA_apply]; simp

theorem starGenA_apply_two {n : ℕ} (hn : 3 ≤ n) :
    (starGenA n hn).unop ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
  rw [starGenA_apply]; simp [Fin.ext_iff]

theorem starGenA_apply_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n} (hx : 3 ≤ x.1) :
    (starGenA n hn).unop x = x := by
  have h1 : x ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have h2 : x ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [starGenA_apply]; simp [h1, h2]

theorem starGenB_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    (starGenB n hn).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [starGenB_apply]; simp

theorem starGenB_apply_of_pos_of_lt {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n} (hx0 : 1 ≤ x.1) (hx1 : x.1 + 1 < n) :
    (starGenB n hn).unop x = ⟨x.1 + 1, hx1⟩ := by
  have h0 : x ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [starGenB_apply]; simp [h0, hx1]

theorem starGenB_apply_last {n : ℕ} (hn : 3 ≤ n) :
    (starGenB n hn).unop ⟨n - 1, by omega⟩ = ⟨1, by omega⟩ := by
  have h0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hlt : ¬ (n - 1 + 1 < n) := by omega
  rw [starGenB_apply]; simp [h0, hlt]

theorem starGenE_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    (starGenE n hn).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [starGenE_apply]; simp [Fin.ext_iff]

theorem starGenE_apply_one {n : ℕ} (hn : 3 ≤ n) :
    (starGenE n hn).unop ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
  rw [starGenE_apply]; simp [Fin.ext_iff]

theorem starGenE_apply_two {n : ℕ} (hn : 3 ≤ n) :
    (starGenE n hn).unop ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
  rw [starGenE_apply]; simp

theorem starGenE_apply_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n} (hx : 3 ≤ x.1) :
    (starGenE n hn).unop x = x := by
  have h2 : x ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [starGenE_apply]; simp [h2]

theorem starGenC_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    (starGenC n hn).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [starGenC_apply]; simp [Fin.ext_iff]

theorem starGenC_apply_one {n : ℕ} (hn : 3 ≤ n) :
    (starGenC n hn).unop ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  rw [starGenC_apply]; simp

theorem starGenC_apply_of_two_le {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n} (hx : 2 ≤ x.1) :
    (starGenC n hn).unop x = x := by
  have h1 : x ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [starGenC_apply]; simp [h1]

@[simp, grind =] theorem starGenZ_apply_zero {n : ℕ} (hn : 3 ≤ n) :
    (starGenZ n hn).unop ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
  starFlip_apply_zero n (by omega) ⟨1, by omega⟩

@[simp, grind =] theorem starGenZ_apply_of_ne {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n} (hx : x ≠ ⟨0, by omega⟩) :
    (starGenZ n hn).unop x = ⟨0, by omega⟩ :=
  starFlip_apply_of_ne (by omega) ⟨1, by omega⟩ hx

@[simp, grind =] theorem starGenZ0_apply {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (starGenZ0 n hn).unop x = ⟨0, by omega⟩ :=
  starConst_apply n ⟨0, by omega⟩ x

/-- At `n = 3`, `b₀ = a₀`. -/
theorem starGenB_three : starGenB 3 le_rfl = starGenA 3 le_rfl := by
  refine endOp_ext fun x ↦ ?_; fin_cases x <;> rfl

/-- At `n = 3`, `e₀ = z ^ 2`. -/
theorem starGenE_three : starGenE 3 le_rfl = starGenZ 3 le_rfl ^ 2 := by
  refine endOp_ext fun x ↦ ?_; fin_cases x <;> decide

end Generators

/-! ### 2. Submonoid Generation for `3 ≤ n` -/

section SubmonoidGeneration

private lemma starTZeroMulEquiv_starGenA {n : ℕ} (hn : 4 ≤ n) :
    starTZeroMulEquiv n (by omega) ⟨starGenA n (by omega), starGenA_mem_starTZero _⟩ =
      Function.End.transGenEval (n - 1) (by omega) 0 := by
  refine endOp_ext fun j ↦ Fin.ext ?_
  rw [starTZeroMulEquiv_apply, Function.End.transGenEval_def]
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0
    have h1 : (⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    have hval : (starGenA n (by omega)).unop ⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ =
        ⟨2, by omega⟩ := by
      rw [h1, starGenA_apply_one]
    change ((starGenA n (by omega)).unop ⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩).1 - 1 = _
    rw [hval]
    change 2 - 1 = (Equiv.swap (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ ⟨0, by omega⟩).1
    rw [Equiv.swap_apply_left]
  · by_cases hj1 : j = ⟨1, by omega⟩
    · subst hj1
      have h2 : (⟨(⟨1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
      have hval : (starGenA n (by omega)).unop ⟨(⟨1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ =
          ⟨1, by omega⟩ := by
        rw [h2, starGenA_apply_two]
      change ((starGenA n (by omega)).unop ⟨1 + 1, by omega⟩).1 - 1 = _
      rw [hval]
      change 1 - 1 = (Equiv.swap (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ ⟨1, by omega⟩).1
      rw [Equiv.swap_apply_right]
    · have hj_ge : 2 ≤ j.1 := by
        have h0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have h1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        omega
      have hval : (starGenA n (by omega)).unop ⟨j.1 + 1, by omega⟩ = ⟨j.1 + 1, by omega⟩ :=
        starGenA_apply_of_three_le (by omega) (by dsimp only; omega)
      change ((starGenA n (by omega)).unop ⟨j.1 + 1, by omega⟩).1 - 1 =
        (Equiv.swap (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ j).1
      rw [hval, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      dsimp only; omega

private lemma starTZeroMulEquiv_starGenB {n : ℕ} (hn : 4 ≤ n) :
    starTZeroMulEquiv n (by omega) ⟨starGenB n (by omega), starGenB_mem_starTZero _⟩ =
      Function.End.transGenEval (n - 1) (by omega) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine endOp_ext fun j ↦ Fin.ext ?_
  rw [starTZeroMulEquiv_apply, Function.End.transGenEval_def]
  by_cases hj_last : j.1 + 1 < m + 2 - 1
  · have hval : (starGenB (m + 2) (by omega)).unop ⟨j.1 + 1, by omega⟩ =
        ⟨j.1 + 1 + 1, by omega⟩ :=
      starGenB_apply_of_pos_of_lt (by omega) (by dsimp only; omega) (by dsimp only; omega)
    change ((starGenB (m + 2) (by omega)).unop ⟨j.1 + 1, by omega⟩).1 - 1 =
      (finRotate (m + 1) j).1
    rw [hval]
    have hne' : j ≠ Fin.last m := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_last] at hv; omega
    have hrot : (finRotate (m + 1) j).1 = j.1 + 1 := by
      simpa only [hne', ↓reduceIte] using coe_finRotate (n := m) j
    rw [hrot]; dsimp only; omega
  · have hidx : (⟨j.1 + 1, by omega⟩ : Fin (m + 2)) = ⟨m + 2 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hval : (starGenB (m + 2) (by omega)).unop ⟨j.1 + 1, by omega⟩ = ⟨1, by omega⟩ := by
      rw [hidx, starGenB_apply_last]
    change ((starGenB (m + 2) (by omega)).unop ⟨j.1 + 1, by omega⟩).1 - 1 =
      (finRotate (m + 1) j).1
    rw [hval]
    have heq' : j = Fin.last m := Fin.ext (by dsimp only [Fin.val_last]; omega)
    have hrot : (finRotate (m + 1) j).1 = 0 := by
      simpa only [heq', ↓reduceIte] using coe_finRotate (n := m) j
    rw [hrot]; rfl

private lemma starTZeroMulEquiv_starGenE {n : ℕ} (hn : 4 ≤ n) :
    starTZeroMulEquiv n (by omega) ⟨starGenE n (by omega), starGenE_mem_starTZero _⟩ =
      Function.End.transGenEval (n - 1) (by omega) 2 := by
  refine endOp_ext fun j ↦ Fin.ext ?_
  rw [starTZeroMulEquiv_apply, Function.End.transGenEval_def]
  by_cases hj1 : j = ⟨1, by omega⟩
  · subst hj1
    have h2 : (⟨(⟨1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
    have hval : (starGenE n (by omega)).unop ⟨(⟨1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ =
        ⟨1, by omega⟩ := by
      rw [h2, starGenE_apply_two]
    change ((starGenE n (by omega)).unop ⟨1 + 1, by omega⟩).1 - 1 = _
    rw [hval]
    simp [Function.End.transCollapse_apply]
  · by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0
      have h1 : (⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
      have hval : (starGenE n (by omega)).unop ⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ =
          ⟨1, by omega⟩ := by
        rw [h1, starGenE_apply_one]
      change ((starGenE n (by omega)).unop ⟨0 + 1, by omega⟩).1 - 1 = _
      rw [hval]
      simp [Function.End.transCollapse_apply]
    · have hj_ge : 2 ≤ j.1 := by
        have h0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have h1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        omega
      have hval : (starGenE n (by omega)).unop ⟨j.1 + 1, by omega⟩ = ⟨j.1 + 1, by omega⟩ :=
        starGenE_apply_of_three_le (by omega) (by dsimp only; omega)
      change ((starGenE n (by omega)).unop ⟨j.1 + 1, by omega⟩).1 - 1 = _
      rw [hval]
      simp [Function.End.transCollapse_apply, hj1]

private lemma closure_starTZero_gens_three :
    Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl, starGenE 3 le_rfl} :
      Set (Function.End (Fin 3))ᵐᵒᵖ) = starTZero 3 (by omega) := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact starGenA_mem_starTZero _
    · exact starGenB_mem_starTZero _
    · exact starGenE_mem_starTZero _
  · intro α hα
    have ha : starGenA 3 le_rfl ∈ Submonoid.closure
        ({starGenA 3 le_rfl, starGenB 3 le_rfl, starGenE 3 le_rfl} :
          Set (Function.End (Fin 3))ᵐᵒᵖ) := Submonoid.subset_closure (by simp)
    have he : starGenE 3 le_rfl ∈ Submonoid.closure
        ({starGenA 3 le_rfl, starGenB 3 le_rfl, starGenE 3 le_rfl} :
          Set (Function.End (Fin 3))ᵐᵒᵖ) := Submonoid.subset_closure (by simp)
    have h0 : α.unop 0 = 0 := hα.1
    obtain ⟨v1, hv1⟩ : ∃ v : Fin 3, α.unop 1 = v := ⟨_, rfl⟩
    obtain ⟨v2, hv2⟩ : ∃ v : Fin 3, α.unop 2 = v := ⟨_, rfl⟩
    have h1ne : v1 ≠ 0 := hv1 ▸ hα.2 1 (by decide)
    have h2ne : v2 ≠ 0 := hv2 ▸ hα.2 2 (by decide)
    fin_cases v1 <;> fin_cases v2
    · exact absurd rfl h1ne
    · exact absurd rfl h1ne
    · exact absurd rfl h1ne
    · exact absurd rfl h2ne
    · have hα_eq : α = starGenE 3 le_rfl :=
        endOp_ext fun k ↦ by fin_cases k <;> [exact h0; exact hv1; exact hv2]
      rwa [hα_eq]
    · have hα_eq : α = 1 :=
        endOp_ext fun k ↦ by fin_cases k <;> [exact h0; exact hv1; exact hv2]
      rw [hα_eq]; exact Submonoid.one_mem _
    · exact absurd rfl h2ne
    · have hα_eq : α = starGenA 3 le_rfl :=
        endOp_ext fun k ↦ by fin_cases k <;> [exact h0; exact hv1; exact hv2]
      rwa [hα_eq]
    · have hα_eq : α = starGenE 3 le_rfl * starGenA 3 le_rfl :=
        endOp_ext fun k ↦ by fin_cases k <;> [exact h0; exact hv1; exact hv2]
      rw [hα_eq]; exact Submonoid.mul_mem _ he ha

/-- For every `3 ≤ n`, `{a₀, b₀, e₀}` generates `starTZero n _`. -/
theorem closure_starTZero_gens {n : ℕ} (hn : 3 ≤ n) :
    Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn} :
      Set (Function.End (Fin n))ᵐᵒᵖ) = starTZero n (by omega) := by
  by_cases hn4 : 4 ≤ n
  · apply le_antisymm
    · rw [Submonoid.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact starGenA_mem_starTZero hn
      · exact starGenB_mem_starTZero hn
      · exact starGenE_mem_starTZero hn
    · intro α hα
      let e := starTZeroMulEquiv n (by omega)
      have hmem : e ⟨α, hα⟩ ∈ Submonoid.closure
          (Set.range (Function.End.transGenEval (n - 1) (by omega))) := by
        rw [Function.End.closure_range_transGenEval_eq_top (by omega)]; trivial
      have hmap : ∀ f ∈ Submonoid.closure
          (Set.range (Function.End.transGenEval (n - 1) (by omega))),
          ((e.symm f : starTZero n (by omega)) : (Function.End (Fin n))ᵐᵒᵖ) ∈
            Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn} :
              Set (Function.End (Fin n))ᵐᵒᵖ) := by
        intro f hf
        induction hf using Submonoid.closure_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          fin_cases i
          · dsimp only
            have h0 : e.symm (Function.End.transGenEval (n - 1) (by omega) 0) =
                ⟨starGenA n hn, starGenA_mem_starTZero hn⟩ := by
              dsimp only [e]; apply (starTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply, starTZeroMulEquiv_starGenA hn4]
            have h0_idx : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
            rw [h0_idx, h0]; exact Submonoid.subset_closure (by simp)
          · dsimp only
            have h1 : e.symm (Function.End.transGenEval (n - 1) (by omega) 1) =
                ⟨starGenB n hn, starGenB_mem_starTZero hn⟩ := by
              dsimp only [e]; apply (starTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply, starTZeroMulEquiv_starGenB hn4]
            have h1_idx : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
            rw [h1_idx, h1]; exact Submonoid.subset_closure (by simp)
          · dsimp only
            have h2 : e.symm (Function.End.transGenEval (n - 1) (by omega) 2) =
                ⟨starGenE n hn, starGenE_mem_starTZero hn⟩ := by
              dsimp only [e]; apply (starTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply, starTZeroMulEquiv_starGenE hn4]
            have h2_idx : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
            rw [h2_idx, h2]; exact Submonoid.subset_closure (by simp)
        | one => rw [map_one]; exact Submonoid.one_mem _
        | mul u v _ _ ihu ihv =>
          rw [map_mul, Submonoid.coe_mul]; exact Submonoid.mul_mem _ ihu ihv
      have heq : α = ((e.symm (e ⟨α, hα⟩) : starTZero n (by omega)) :
          (Function.End (Fin n))ᵐᵒᵖ) := by rw [MulEquiv.symm_apply_apply]
      rw [heq]; exact hmap _ hmem
  · obtain rfl : n = 3 := by omega
    exact closure_starTZero_gens_three

private lemma starPTZeroMulEquiv_starGenC {n : ℕ} (hn : 4 ≤ n) :
    starPTZeroMulEquiv n (by omega) ⟨starGenC n (by omega), starGenC_mem_starPTZero _⟩ =
      PartialTransformation.partialTransGenEval (n - 1) (by omega) 3 := by
  refine PartialTransformation.ext_apply fun j ↦ ?_
  rw [PartialTransformation.partialTransGenEval_three]
  by_cases hj0 : j = ⟨0, by omega⟩
  · subst hj0
    have hnot : (⟨0, by omega⟩ : Fin (n - 1)) ∉ ({⟨0, by omega⟩}ᶜ : Set (Fin (n - 1))) := by
      simp
    rw [PartialTransformation.partialId_apply_of_not_mem hnot]
    by_contra hne
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
    rw [starPTZeroMulEquiv_apply_eq_some_iff] at hk
    have h1 : (⟨(⟨0, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    change (starGenC n (by omega)).unop ⟨0 + 1, by omega⟩ = _ at hk
    rw [h1, starGenC_apply_one] at hk
    simp [Fin.ext_iff] at hk
  · have hmem : j ∈ ({⟨0, by omega⟩}ᶜ : Set (Fin (n - 1))) := by
      simp [hj0]
    rw [PartialTransformation.partialId_apply_of_mem hmem, starPTZeroMulEquiv_apply_eq_some_iff]
    have h0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    exact starGenC_apply_of_two_le (by omega) (by dsimp only; omega)

private lemma starPTZeroMulEquiv_of_starTZero {n : ℕ} (hn : 4 ≤ n) (α : starTZero n (by omega)) :
    starPTZeroMulEquiv n (by omega) ⟨α.1, starTZero_le_starPTZero _ α.2⟩ =
      PartialTransformation.ofEndOp (starTZeroMulEquiv n (by omega) α) := by
  refine PartialTransformation.ext_apply fun j ↦ ?_
  rw [PartialTransformation.ofEndOp_apply, starTZeroMulEquiv_apply]
  have hpos : 0 < (α.1.unop ⟨j.1 + 1, by omega⟩).1 :=
    Nat.pos_of_ne_zero fun h0 ↦ α.2.2 ⟨j.1 + 1, by omega⟩ (by simp [Fin.ext_iff]) (Fin.ext h0)
  rw [starPTZeroMulEquiv_apply_eq_some_iff]
  exact Fin.ext (by dsimp only; omega)

private lemma closure_starPTZero_gens_three :
    Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl, starGenE 3 le_rfl,
      starGenC 3 le_rfl} : Set (Function.End (Fin 3))ᵐᵒᵖ) = starPTZero 3 (by omega) := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact starTZero_le_starPTZero _ (starGenA_mem_starTZero _)
    · exact starTZero_le_starPTZero _ (starGenB_mem_starTZero _)
    · exact starTZero_le_starPTZero _ (starGenE_mem_starTZero _)
    · exact starGenC_mem_starPTZero _
  · intro α hα
    let S := ({starGenA 3 le_rfl, starGenB 3 le_rfl, starGenE 3 le_rfl,
      starGenC 3 le_rfl} : Set (Function.End (Fin 3))ᵐᵒᵖ)
    have hT_sub : Submonoid.closure ({starGenA 3 le_rfl, starGenB 3 le_rfl,
        starGenE 3 le_rfl} : Set (Function.End (Fin 3))ᵐᵒᵖ) ≤ Submonoid.closure S :=
      Submonoid.closure_mono (by intro x hx; simp [S] at hx ⊢; tauto)
    have ha : starGenA 3 le_rfl ∈ Submonoid.closure S := Submonoid.subset_closure (by simp [S])
    have hc : starGenC 3 le_rfl ∈ Submonoid.closure S := Submonoid.subset_closure (by simp [S])
    have h0 : α.unop 0 = 0 := hα
    obtain ⟨v1, hv1⟩ : ∃ v : Fin 3, α.unop 1 = v := ⟨_, rfl⟩
    obtain ⟨v2, hv2⟩ : ∃ v : Fin 3, α.unop 2 = v := ⟨_, rfl⟩
    fin_cases v1 <;> fin_cases v2
    · have hα_eq : α = starGenC 3 le_rfl * (starGenA 3 le_rfl * starGenC 3 le_rfl) :=
        endOp_ext fun k ↦ by
          fin_cases k <;>
            simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> decide
      rw [hα_eq]; exact Submonoid.mul_mem _ hc (Submonoid.mul_mem _ ha hc)
    · have hα_eq : α = starGenC 3 le_rfl * starGenA 3 le_rfl :=
        endOp_ext fun k ↦ by
          fin_cases k <;>
            simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> decide
      rw [hα_eq]; exact Submonoid.mul_mem _ hc ha
    · have hα_eq : α = starGenC 3 le_rfl :=
        endOp_ext fun k ↦ by
          fin_cases k <;>
            simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> decide
      rwa [hα_eq]
    · have hα_eq : α = starGenA 3 le_rfl * (starGenC 3 le_rfl * starGenA 3 le_rfl) :=
        endOp_ext fun k ↦ by
          fin_cases k <;>
            simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> decide
      rw [hα_eq]; exact Submonoid.mul_mem _ ha (Submonoid.mul_mem _ hc ha)
    · have hαT : α ∈ starTZero 3 (by omega) :=
        ⟨h0, fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; simp [hv1]; simp [hv2]]⟩
      rw [← closure_starTZero_gens_three] at hαT; exact hT_sub hαT
    · have hαT : α ∈ starTZero 3 (by omega) :=
        ⟨h0, fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; simp [hv1]; simp [hv2]]⟩
      rw [← closure_starTZero_gens_three] at hαT; exact hT_sub hαT
    · have hα_eq : α = starGenA 3 le_rfl * starGenC 3 le_rfl :=
        endOp_ext fun k ↦ by
          fin_cases k <;>
            simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> decide
      rw [hα_eq]; exact Submonoid.mul_mem _ ha hc
    · have hαT : α ∈ starTZero 3 (by omega) :=
        ⟨h0, fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; simp [hv1]; simp [hv2]]⟩
      rw [← closure_starTZero_gens_three] at hαT; exact hT_sub hαT
    · have hαT : α ∈ starTZero 3 (by omega) :=
        ⟨h0, fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; simp [hv1]; simp [hv2]]⟩
      rw [← closure_starTZero_gens_three] at hαT; exact hT_sub hαT

/-- For every `3 ≤ n`, `{a₀, b₀, e₀, c₀}` generates `starPTZero n _`. -/
theorem closure_starPTZero_gens {n : ℕ} (hn : 3 ≤ n) :
    Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenC n hn} :
      Set (Function.End (Fin n))ᵐᵒᵖ) = starPTZero n (by omega) := by
  by_cases hn4 : 4 ≤ n
  · apply le_antisymm
    · rw [Submonoid.closure_le]
      rintro x (rfl | rfl | rfl | rfl)
      · exact starTZero_le_starPTZero (by omega) (starGenA_mem_starTZero hn)
      · exact starTZero_le_starPTZero (by omega) (starGenB_mem_starTZero hn)
      · exact starTZero_le_starPTZero (by omega) (starGenE_mem_starTZero hn)
      · exact starGenC_mem_starPTZero hn
    · intro α hα
      let e := starPTZeroMulEquiv n (by omega)
      have hmem : e ⟨α, hα⟩ ∈ Submonoid.closure
          (Set.range (PartialTransformation.partialTransGenEval (n - 1) (by omega))) := by
        rw [PartialTransformation.closure_range_partialTransGenEval_eq_top (by omega)]
        trivial
      have hmap : ∀ p ∈ Submonoid.closure
          (Set.range (PartialTransformation.partialTransGenEval (n - 1) (by omega))),
          ((e.symm p : starPTZero n (by omega)) : (Function.End (Fin n))ᵐᵒᵖ) ∈
            Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenC n hn} :
              Set (Function.End (Fin n))ᵐᵒᵖ) := by
        intro p hp
        induction hp using Submonoid.closure_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          fin_cases i
          · dsimp only
            have h0 : e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) 0) =
                ⟨starGenA n hn, starTZero_le_starPTZero _ (starGenA_mem_starTZero hn)⟩ := by
              dsimp only [e]; apply (starPTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply,
                starPTZeroMulEquiv_of_starTZero hn4 ⟨starGenA n hn, starGenA_mem_starTZero hn⟩,
                starTZeroMulEquiv_starGenA hn4,
                PartialTransformation.partialTransGenEval_def]
            have h0_idx : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
            change ((e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) (⟨0, by omega⟩ : Fin 4)) : starPTZero n (by omega)) :
                (Function.End (Fin n))ᵐᵒᵖ) ∈ _
            rw [h0_idx, h0]; exact Submonoid.subset_closure (by simp)
          · dsimp only
            have h1 : e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) 1) =
                ⟨starGenB n hn, starTZero_le_starPTZero _ (starGenB_mem_starTZero hn)⟩ := by
              dsimp only [e]; apply (starPTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply,
                starPTZeroMulEquiv_of_starTZero hn4 ⟨starGenB n hn, starGenB_mem_starTZero hn⟩,
                starTZeroMulEquiv_starGenB hn4,
                PartialTransformation.partialTransGenEval_def]
            have h1_idx : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
            change ((e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) (⟨1, by omega⟩ : Fin 4)) : starPTZero n (by omega)) :
                (Function.End (Fin n))ᵐᵒᵖ) ∈ _
            rw [h1_idx, h1]; exact Submonoid.subset_closure (by simp)
          · dsimp only
            have h2 : e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) 2) =
                ⟨starGenE n hn, starTZero_le_starPTZero _ (starGenE_mem_starTZero hn)⟩ := by
              dsimp only [e]; apply (starPTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply,
                starPTZeroMulEquiv_of_starTZero hn4 ⟨starGenE n hn, starGenE_mem_starTZero hn⟩,
                starTZeroMulEquiv_starGenE hn4,
                PartialTransformation.partialTransGenEval_def]
            have h2_idx : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
            change ((e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) (⟨2, by omega⟩ : Fin 4)) : starPTZero n (by omega)) :
                (Function.End (Fin n))ᵐᵒᵖ) ∈ _
            rw [h2_idx, h2]; exact Submonoid.subset_closure (by simp)
          · dsimp only
            have h3 : e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) 3) =
                ⟨starGenC n hn, starGenC_mem_starPTZero hn⟩ := by
              dsimp only [e]; apply (starPTZeroMulEquiv n (by omega)).injective
              rw [MulEquiv.apply_symm_apply, starPTZeroMulEquiv_starGenC hn4]
            have h3_idx : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
            change ((e.symm (PartialTransformation.partialTransGenEval
                (n - 1) (by omega) (⟨3, by omega⟩ : Fin 4)) : starPTZero n (by omega)) :
                (Function.End (Fin n))ᵐᵒᵖ) ∈ _
            rw [h3_idx, h3]; exact Submonoid.subset_closure (by simp)
        | one => rw [map_one]; exact Submonoid.one_mem _
        | mul u v _ _ ihu ihv =>
          rw [map_mul, Submonoid.coe_mul]; exact Submonoid.mul_mem _ ihu ihv
      have heq : α = ((e.symm (e ⟨α, hα⟩) : starPTZero n (by omega)) :
          (Function.End (Fin n))ᵐᵒᵖ) := by rw [MulEquiv.symm_apply_apply]
      rw [heq]; exact hmap _ hmem
  · obtain rfl : n = 3 := by omega
    exact closure_starPTZero_gens_three

private lemma starFlip_eq_starGenZ_mul {n : ℕ} (hn : 3 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    ∃ β ∈ starTZero n (by omega), starFlip n (by omega) i = starGenZ n hn * β := by
  let βf : Function.End (Fin n) := fun x ↦ if x = ⟨0, by omega⟩ then ⟨0, by omega⟩ else i
  refine ⟨MulOpposite.op βf, ⟨rfl, fun x hx ↦ ?_⟩, ?_⟩
  · change βf x ≠ ⟨0, by omega⟩
    simp [βf, hx, hi]
  · refine endOp_ext fun x ↦ ?_
    rw [endOp_mul_apply]
    change (if x = ⟨0, by omega⟩ then i else ⟨0, by omega⟩) =
      βf ((starGenZ n hn).unop x)
    by_cases hx : x = ⟨0, by omega⟩
    · subst hx
      simp [βf, Fin.ext_iff]
    · simp [βf, hx]

/-- For every `3 ≤ n`, `{a₀, b₀, e₀, z}` generates `(starGraph ⟨0, _⟩).endMonoid`. -/
theorem closure_starGraph_endMonoid_gens {n : ℕ} (hn : 3 ≤ n) :
    Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenZ n hn} :
      Set (Function.End (Fin n))ᵐᵒᵖ) = (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl)
    · exact starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero hn)
    · exact starTZero_le_starGraph_endMonoid (by omega) (starGenB_mem_starTZero hn)
    · exact starTZero_le_starGraph_endMonoid (by omega) (starGenE_mem_starTZero hn)
    · exact starGenZ_mem_endMonoid hn
  · intro α hα
    have hsub : Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn} :
        Set (Function.End (Fin n))ᵐᵒᵖ) ≤
        Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenZ n hn} :
          Set (Function.End (Fin n))ᵐᵒᵖ) :=
      Submonoid.closure_mono (by intro x hx; simp at hx ⊢; tauto)
    rcases (mem_starGraph_endMonoid_iff (by omega)).mp hα with hT | ⟨i, hi, rfl⟩
    · rw [← closure_starTZero_gens hn] at hT; exact hsub hT
    · obtain ⟨β, hβT, hfac⟩ := starFlip_eq_starGenZ_mul hn hi
      rw [hfac]; rw [← closure_starTZero_gens hn] at hβT
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp)) (hsub hβT)

/-- For every `3 ≤ n`, `{a₀, b₀, e₀, z, z₀}` generates
`(starGraph ⟨0, _⟩).strongWeakEndMonoid`. -/
theorem closure_starGraph_strongWeakEndMonoid_gens {n : ℕ} (hn : 3 ≤ n) :
    Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenZ n hn,
      starGenZ0 n hn} : Set (Function.End (Fin n))ᵐᵒᵖ) =
      (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero hn))
    · exact starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starTZero_le_starGraph_endMonoid (by omega) (starGenB_mem_starTZero hn))
    · exact starGraph_endMonoid_le_strongWeakEndMonoid (by omega)
        (starTZero_le_starGraph_endMonoid (by omega) (starGenE_mem_starTZero hn))
    · exact starGraph_endMonoid_le_strongWeakEndMonoid (by omega) (starGenZ_mem_endMonoid hn)
    · exact starGenZ0_mem_strongWeakEndMonoid hn
  · intro α hα
    have hsub : Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenZ n hn} :
        Set (Function.End (Fin n))ᵐᵒᵖ) ≤
        Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenZ n hn,
          starGenZ0 n hn} : Set (Function.End (Fin n))ᵐᵒᵖ) :=
      Submonoid.closure_mono (by intro x hx; simp at hx ⊢; tauto)
    rcases (mem_starGraph_strongWeakEndMonoid_iff (by omega)).mp hα with hE | ⟨i, rfl⟩
    · rw [← closure_starGraph_endMonoid_gens hn] at hE; exact hsub hE
    · by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; exact Submonoid.subset_closure (by simp [starGenZ0])
      · have hflip_mem : starFlip n (by omega) i ∈
            (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid :=
          starFlip_mem_starGraph_endMonoid (by omega) hi0
        rw [← closure_starGraph_endMonoid_gens hn] at hflip_mem
        have heq : starConst n i = starGenZ0 n hn * starFlip n (by omega) i :=
          endOp_ext fun x ↦ by
            rw [endOp_mul_apply, starConst_apply, starGenZ0_apply, starFlip_apply_zero]
        rw [heq]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp)) (hsub hflip_mem)

/-- For every `3 ≤ n`, `{a₀, b₀, e₀, c₀, z}` generates `(starGraph ⟨0, _⟩).weakEndMonoid`. -/
theorem closure_starGraph_weakEndMonoid_gens {n : ℕ} (hn : 3 ≤ n) :
    Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenC n hn,
      starGenZ n hn} : Set (Function.End (Fin n))ᵐᵒᵖ) =
      (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid (by omega) (starGenA_mem_starTZero hn))
    · exact endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid (by omega) (starGenB_mem_starTZero hn))
    · exact endMonoid_le_weakEndMonoid _
        (starTZero_le_starGraph_endMonoid (by omega) (starGenE_mem_starTZero hn))
    · exact starPTZero_le_starGraph_weakEndMonoid (by omega) (starGenC_mem_starPTZero hn)
    · exact endMonoid_le_weakEndMonoid _ (starGenZ_mem_endMonoid hn)
  · intro α hα
    have hsub : Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenC n hn} :
        Set (Function.End (Fin n))ᵐᵒᵖ) ≤
        Submonoid.closure ({starGenA n hn, starGenB n hn, starGenE n hn, starGenC n hn,
          starGenZ n hn} : Set (Function.End (Fin n))ᵐᵒᵖ) :=
      Submonoid.closure_mono (by intro x hx; simp at hx ⊢; tauto)
    by_cases h0 : α.unop ⟨0, by omega⟩ = ⟨0, by omega⟩
    · have hPT : α ∈ starPTZero n (by omega) := h0
      rw [← closure_starPTZero_gens hn] at hPT; exact hsub hPT
    · have hrange := (mem_starGraph_weakEndMonoid_iff (by omega)).mp hα h0
      let α₀f : Function.End (Fin n) := fun x ↦
        if x = ⟨0, by omega⟩ then ⟨0, by omega⟩
        else if α.unop x = ⟨0, by omega⟩ then ⟨1, by omega⟩
        else ⟨0, by omega⟩
      let βf : Function.End (Fin n) := fun x ↦
        if x = ⟨0, by omega⟩ then ⟨0, by omega⟩ else α.unop ⟨0, by omega⟩
      have hα₀_mem : MulOpposite.op α₀f ∈ starPTZero n (by omega) := by
        rw [mem_starPTZero_iff]; change α₀f ⟨0, by omega⟩ = ⟨0, by omega⟩; simp [α₀f]
      have hβ_mem : MulOpposite.op βf ∈ starTZero n (by omega) :=
        ⟨by change βf ⟨0, by omega⟩ = ⟨0, by omega⟩; simp [βf],
         fun x hx ↦ by change βf x ≠ ⟨0, by omega⟩; simp [βf, hx, h0]⟩
      have hfac : α = MulOpposite.op α₀f * starGenZ n hn * MulOpposite.op βf := by
        refine endOp_ext fun x ↦ ?_
        rw [endOp_mul_apply, endOp_mul_apply]
        change α.unop x = βf ((starGenZ n hn).unop (α₀f x))
        by_cases hx0 : x = ⟨0, by omega⟩
        · subst hx0
          simp [α₀f, βf, Fin.ext_iff]
        · have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          have h0' : (α.unop ⟨0, by omega⟩).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          rcases Set.mem_insert_iff.mp (hrange ⟨x, rfl⟩) with hx_zero | hx_c
          · simp [α₀f, βf, hx0', hx_zero, Fin.ext_iff]
          · have hx_val : α.unop x = α.unop ⟨0, by omega⟩ := Set.mem_singleton_iff.mp hx_c
            simp [α₀f, βf, hx0', hx_val, h0', Fin.ext_iff]
      rw [hfac]; rw [← closure_starPTZero_gens hn] at hα₀_mem
      have hβ_pt := starTZero_le_starPTZero (by omega) hβ_mem
      rw [← closure_starPTZero_gens hn] at hβ_pt
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (hsub hα₀_mem) (Submonoid.subset_closure (by simp)))
        (hsub hβ_pt)

end SubmonoidGeneration

end Papers.arxiv_2501_00222
