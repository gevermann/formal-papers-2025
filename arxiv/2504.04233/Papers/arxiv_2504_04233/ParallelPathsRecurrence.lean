module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04233.ParallelPathsCore

/-!
# Recurrence for $B_n(x)$, Jacobsthal Evaluations, and $P_{3, 8}$ Counterexample

Formalizes the second half of Section 4.1.2 of `arXiv:2504.04233`: the base values and linear
recurrence for $B_n(x)$, evaluations at $x = 1$ connecting $A_n(1)$ and $\frac{1}{2} B_n(1)$ to
the Jacobsthal sequence, and the $3 \times 8$ non-flooding grid counterexample.

## Main declarations

- **Recurrence for $B_n(x)$**:
  `Papers.«arxiv-2504.04233».parallelPathPolyB_one`, `parallelPathPolyB_two`,
  `parallelPathPolyB_add_two`, `parallelPathPolyB_rec`.
- **Evaluations at $1$**:
  `eval_one_parallelPathPolyA_add_two`, `eval_one_parallelPathPolyB_add_two`,
  `three_mul_eval_one_parallelPathPolyB`.
- **$3 \times 8$ counterexample**:
  `rectGridThreeEightCounterexample`, `rectGridGraph_three_eight_counterexample`.

## Source correspondence

Formalizes `\label{B formula}`, the $x = 1$ Jacobsthal evaluation, and the final $P_{3, 8}$
example from Section 4.1.2 of `arXiv:2504.04233` (`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open Combinatorics.Grid SimpleGraph

section RecurrenceB

/-- Base value $B_1(x) = 2x$ of `parallelPathPolyB`. -/
@[simp] theorem parallelPathPolyB_one :
    parallelPathPolyB 1 = 2 * Polynomial.X := by
  calc parallelPathPolyB 1
      = parallelPathPolyA 1 - floodPolynomial (rectGridGraph 2 1) := by
          rw [floodPolynomial_rectGridGraph_two]; ring
    _ = (Polynomial.X ^ 2 + 2 * Polynomial.X) - Polynomial.X ^ 2 := by
          rw [parallelPathPolyA_one, iso_floodPolynomial_eq (rectGridSwapIso 2 1),
            iso_floodPolynomial_eq (rectGridOneIsoPathGraph 2), floodPolynomial_pathGraph_two]
    _ = 2 * Polynomial.X := by ring

private def rectGridTwoTwoIsoCycleFour : rectGridGraph 2 2 ≃g cycleGraph 4 := by
  let f : Fin 2 × Fin 2 → Fin 4 | (0, 0) => 0 | (0, 1) => 1 | (1, 1) => 2 | (1, 0) => 3
  let g : Fin 4 → Fin 2 × Fin 2 | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (1, 0)
  have hleft : ∀ u : Fin 2 × Fin 2, g (f u) = u := by decide
  have hright : ∀ i : Fin 4, f (g i) = i := by decide
  have hrel : ∀ u v : Fin 2 × Fin 2,
      (cycleGraph 4).Adj (f u) (f v) ↔ (rectGridGraph 2 2).Adj u v := by decide
  exact { toEquiv := { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }
          map_rel_iff' := fun {u v} ↦ hrel u v }

/-- Base value $B_2(x) = 2x^2$ of `parallelPathPolyB`. -/
@[simp] theorem parallelPathPolyB_two :
    parallelPathPolyB 2 = 2 * Polynomial.X ^ 2 := by
  calc parallelPathPolyB 2
      = parallelPathPolyA 2 - floodPolynomial (rectGridGraph 2 2) := by
          rw [floodPolynomial_rectGridGraph_two]; ring
    _ = (Polynomial.X ^ 2 + 2 * Polynomial.X) ^ 2 -
          (Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) := by
          rw [parallelPathPolyA_two, iso_floodPolynomial_eq rectGridTwoTwoIsoCycleFour,
            floodPolynomial_cycleGraph_four]
    _ = 2 * Polynomial.X ^ 2 := by ring

private lemma mem_nonFloodingParallelPathFinsets_iff_rowSeparated {m : ℕ} (hm : 1 ≤ m)
    {C : Finset (Fin 2 × Fin m)} :
    C ∈ nonFloodingParallelPathFinsets m ↔
      C ∈ parallelPathFinsets m ∧ RowSeparated (C : Set (Fin 2 × Fin m)) := by
  rw [mem_nonFloodingParallelPathFinsets, mem_parallelPathFinsets]
  refine and_congr_right fun hP ↦ ?_
  rw [isFloodingCascadeSet_rectGridGraph_two_iff_of_hasParallelPathProperty hm hP, rowSeparated_def]
  exact ⟨fun hnot j j' hj0 hj1 ↦ by by_contra hlt; exact hnot ⟨j, hj0, j', by omega, hj1⟩,
    fun hsep ⟨j, hj0, j', hle, hj1⟩ ↦ by have := hsep j j' hj0 hj1; omega⟩

private lemma colSlice_eq_singleton_of_rowSeparated {m : ℕ} {C : Finset (Fin 2 × Fin m)}
    (hsep : RowSeparated (C : Set (Fin 2 × Fin m))) {l : ℕ} (hl : l < m)
    (hne : (colSlice C l).Nonempty) :
    colSlice C l = {if (0, ⟨l, hl⟩) ∈ C then (0 : Fin 2) else 1} := by
  have hr01 : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnb : ¬ ((0, ⟨l, hl⟩) ∈ C ∧ (1, ⟨l, hl⟩) ∈ C) := fun ⟨h0, h1⟩ ↦ by
    have := hsep ⟨l, hl⟩ ⟨l, hl⟩ h0 h1; dsimp at this; omega
  ext r; rw [mem_colSlice_of_lt hl, Finset.mem_singleton]
  by_cases h0 : (0, ⟨l, hl⟩) ∈ C <;> simp only [h0, ↓reduceIte] <;> rcases hr01 r with rfl | rfl
  · exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩
  · exact ⟨fun h1 ↦ (hnb ⟨h0, h1⟩).elim, fun h ↦ (h10 h).elim⟩
  · exact ⟨fun hs0 ↦ (h0 hs0).elim, fun h ↦ (h10 h.symm).elim⟩
  · obtain ⟨s, hs⟩ := hne
    exact ⟨fun _ ↦ rfl, fun _ ↦ (hr01 s).elim
      (fun hs0 ↦ (h0 (hs0 ▸ (mem_colSlice_of_lt hl).mp hs)).elim)
      (fun hs1 ↦ hs1 ▸ (mem_colSlice_of_lt hl).mp hs)⟩

private lemma rowSeparated_slicePrefix {k m : ℕ} (hkm : k ≤ m) {C : Finset (Fin 2 × Fin m)}
    (hCsep : RowSeparated (C : Set (Fin 2 × Fin m))) :
    RowSeparated (slicePrefix k hkm C : Set (Fin 2 × Fin k)) :=
  fun j j' hj0 hj1 ↦ hCsep ⟨j, by have := j.isLt; omega⟩ ⟨j', by have := j'.isLt; omega⟩
    (mem_slicePrefix.mp hj0) (mem_slicePrefix.mp hj1)

private lemma rowSeparated_glueLastCol_singleton {k m : ℕ} (hkm : k < m) {r : Fin 2}
    {D : Finset (Fin 2 × Fin k)} (hDsep : RowSeparated (D : Set (Fin 2 × Fin k)))
    (hbd : ∀ j : Fin k, (if r = 0 then 1 else 0, j) ∈ D → (j : ℕ) + 2 ≤ m - 1) :
    RowSeparated (glueLastCol hkm {r} D : Set (Fin 2 × Fin m)) := by
  intro j j' hj0 hj1
  rw [Finset.mem_coe, mem_glueLastCol] at hj0 hj1
  rcases hj0 with ⟨hjlast, hr0⟩ | ⟨hjlt, hj0D⟩
  · have hr_eq : r = 0 := (Finset.mem_singleton.mp hr0).symm
    rcases hj1 with ⟨_, hr1⟩ | ⟨hj'lt, hj1D⟩
    · have hv : (1 : ℕ) = 0 := congrArg Fin.val ((Finset.mem_singleton.mp hr1).trans hr_eq); omega
    · have hb := hbd ⟨j', hj'lt⟩ (by simpa [hr_eq] using hj1D); dsimp at hb hjlast ⊢; omega
  · rcases hj1 with ⟨hj'last, hr1⟩ | ⟨hj'lt, hj1D⟩
    · have hr_eq : r = 1 := (Finset.mem_singleton.mp hr1).symm
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hb := hbd ⟨j, hjlt⟩ (by simpa [hr_eq, h10] using hj0D); dsimp at hb hj'last ⊢; omega
    · exact hDsep ⟨j, hjlt⟩ ⟨j', hj'lt⟩ hj0D hj1D

/-- Recurrence $B_{n + 2}(x) = x(B_{n + 1}(x) + 2 B_n(x))$ for `1 ≤ n`. -/
theorem parallelPathPolyB_add_two {n : ℕ} (hn : 1 ≤ n) :
    parallelPathPolyB (n + 2) =
      Polynomial.X * (parallelPathPolyB (n + 1) + 2 * parallelPathPolyB n) := by
  classical
  let Q := nonFloodingParallelPathFinsets (n + 2)
  let Q₁ := Q.filter fun C ↦ (colSlice C n).Nonempty
  let Q₂ := Q.filter fun C ↦ ¬ (colSlice C n).Nonempty
  have hlt1 : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
  have hlt2 : n < n + 2 := by omega
  let rOf (D : Finset (Fin 2 × Fin (n + 1))) : Fin 2 :=
    if (0, ⟨n, Nat.lt_succ_self n⟩) ∈ D then 0 else 1
  have himg1 : Q₁ = (nonFloodingParallelPathFinsets (n + 1)).image
      (fun D ↦ glueLastCol hlt1 {rOf D} D) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_image,
      mem_nonFloodingParallelPathFinsets_iff_rowSeparated (by omega)]
    constructor
    · rintro ⟨⟨hCP, hCsep⟩, hCn⟩
      have hglue := glueLastCol_slice hlt1 C fun v _ ↦ by have := v.2.isLt; omega
      have hC_pair : C ∈ parallelPathFinsets (n + 2) ∧ (colSlice C n).Nonempty := ⟨hCP, hCn⟩
      rw [← hglue] at hC_pair
      have hDP := ((mem_parallelPathFinsets_glueLastCol_succ hn).mp hC_pair).2
      have hne_last := ((mem_parallelPathFinsets_iff_colSlice.mp hCP).1 (by omega)).2
      have hsl_prev := colSlice_eq_singleton_of_rowSeparated hCsep hlt2 hCn
      have hsl_last := colSlice_eq_singleton_of_rowSeparated hCsep hlt1 hne_last
      have hmatch : colSlice C (n + 1) = {rOf (slicePrefix (n + 1) hlt1.le C)} := by
        dsimp only [rOf]; simp only [mem_slicePrefix]
        change colSlice C (n + 1) = {if (0, ⟨n, hlt2⟩) ∈ C then 0 else 1}
        rw [hsl_last]
        by_cases h0p : ((0 : Fin 2), (⟨n, hlt2⟩ : Fin (n + 2))) ∈ C
        · have h0l : ((0 : Fin 2), (⟨n + 1, hlt1⟩ : Fin (n + 2))) ∈ C := by
            by_contra hnot0
            have h1l : ((1 : Fin 2), (⟨n + 1, hlt1⟩ : Fin (n + 2))) ∈ C :=
              (mem_colSlice_of_lt hlt1).mp (by simp [hsl_last, hnot0])
            have hd := hCsep ⟨n, hlt2⟩ ⟨n + 1, hlt1⟩ h0p h1l; dsimp at hd; omega
          simp [h0l, h0p]
        · have h1p : ((1 : Fin 2), (⟨n, hlt2⟩ : Fin (n + 2))) ∈ C :=
            (mem_colSlice_of_lt hlt2).mp (by simp [hsl_prev, h0p])
          have hnot0l : ((0 : Fin 2), (⟨n + 1, hlt1⟩ : Fin (n + 2))) ∉ C := fun h0l ↦ by
            have hd := hCsep ⟨n + 1, hlt1⟩ ⟨n, hlt2⟩ h0l h1p; dsimp at hd; omega
          simp [hnot0l, h0p]
      refine ⟨slicePrefix (n + 1) hlt1.le C, (mem_nonFloodingParallelPathFinsets_iff_rowSeparated
        (by omega)).mpr ⟨hDP, rowSeparated_slicePrefix hlt1.le hCsep⟩, ?_⟩
      simpa [← hmatch] using hglue
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨hDP, hDsep⟩ :=
        (mem_nonFloodingParallelPathFinsets_iff_rowSeparated (by omega)).mp hD
      obtain ⟨hCP, hCn⟩ := (mem_parallelPathFinsets_glueLastCol_succ hn).mpr
        ⟨Finset.singleton_nonempty _, hDP⟩
      have hDn := ((mem_parallelPathFinsets_iff_colSlice.mp hDP).1 (by omega)).2
      have hslD := colSlice_eq_singleton_of_rowSeparated hDsep (Nat.lt_succ_self n) hDn
      have hrD_mem : (rOf D, ⟨n, Nat.lt_succ_self n⟩) ∈ D :=
        (mem_colSlice_of_lt (Nat.lt_succ_self n)).mp (hslD ▸ Finset.mem_singleton_self _)
      refine ⟨⟨hCP, rowSeparated_glueLastCol_singleton hlt1 hDsep fun j hj ↦ ?_⟩, hCn⟩
      have hr01 : rOf D = 0 ∨ rOf D = 1 := by
        have h : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
        exact h (rOf D)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rcases hr01 with hr0 | hr1
      · simp only [hr0, ↓reduceIte] at hj
        have hd := hDsep ⟨n, Nat.lt_succ_self n⟩ j (hr0 ▸ hrD_mem) hj
        have := j.isLt; dsimp at hd; omega
      · simp only [hr1, h10, ↓reduceIte] at hj
        have hd := hDsep j ⟨n, Nat.lt_succ_self n⟩ hj (hr1 ▸ hrD_mem)
        have := j.isLt; dsimp at hd; omega
  have himg2 : Q₂ = (Finset.univ ×ˢ nonFloodingParallelPathFinsets n).image
      (fun p : Fin 2 × Finset (Fin 2 × Fin n) ↦ glueLastCol hlt2 {p.1} p.2) := by
    ext C
    rw [Finset.mem_filter, Finset.mem_image,
      mem_nonFloodingParallelPathFinsets_iff_rowSeparated (by omega)]
    constructor
    · rintro ⟨⟨hCP, hCsep⟩, hnCn⟩
      have hglue : glueLastCol hlt2 (colSlice C (n + 1)) (slicePrefix n hlt2.le C) = C :=
        glueLastCol_slice hlt2 C fun v hv ↦ by
          have := v.2.isLt
          have hvne : (v.2 : ℕ) ≠ n := fun h ↦ hnCn ⟨v.1, (mem_colSlice_of_lt hlt2).mpr
            ((Prod.ext rfl (Fin.ext h) : v = (v.1, ⟨n, hlt2⟩)) ▸ hv)⟩
          omega
      have hC_pair : C ∈ parallelPathFinsets (n + 2) ∧ ¬ (colSlice C n).Nonempty := ⟨hCP, hnCn⟩
      rw [← hglue] at hC_pair
      have hDP := ((mem_parallelPathFinsets_glueLastCol_skip hn).mp hC_pair).2
      have hne_last := ((mem_parallelPathFinsets_iff_colSlice.mp hCP).1 (by omega)).2
      have hsl_last := colSlice_eq_singleton_of_rowSeparated hCsep hlt1 hne_last
      refine ⟨(if (0, ⟨n + 1, hlt1⟩) ∈ C then 0 else 1, slicePrefix n hlt2.le C),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          (mem_nonFloodingParallelPathFinsets_iff_rowSeparated hn).mpr
            ⟨hDP, rowSeparated_slicePrefix hlt2.le hCsep⟩⟩, ?_⟩
      simpa [← hsl_last] using hglue
    · rintro ⟨⟨r, D⟩, hmem, rfl⟩
      obtain ⟨_, hD⟩ := Finset.mem_product.mp hmem
      obtain ⟨hDP, hDsep⟩ := (mem_nonFloodingParallelPathFinsets_iff_rowSeparated hn).mp hD
      obtain ⟨hCP, hnCn⟩ := (mem_parallelPathFinsets_glueLastCol_skip hn).mpr
        ⟨Finset.singleton_nonempty _, hDP⟩
      exact ⟨⟨hCP, rowSeparated_glueLastCol_singleton hlt2 hDsep fun j _ ↦ by
        have := j.isLt; omega⟩, hnCn⟩
  have hinj1 : Function.Injective
      (fun D : Finset (Fin 2 × Fin (n + 1)) ↦ glueLastCol hlt1 {rOf D} D) :=
    fun _ _ h ↦ (Prod.mk.inj (glueLastCol_injective hlt1 h)).2
  have hinj2 : Function.Injective
      (fun p : Fin 2 × Finset (Fin 2 × Fin n) ↦ glueLastCol hlt2 {p.1} p.2) := by
    rintro ⟨r₁, D₁⟩ ⟨r₂, D₂⟩ h
    obtain ⟨hr, hD⟩ := Prod.mk.inj (glueLastCol_injective hlt2 h)
    exact Prod.ext (Finset.singleton_injective hr) hD
  have hsum1 : ∑ C ∈ Q₁, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * parallelPathPolyB (n + 1) := by
    rw [himg1, Finset.sum_image fun _ _ _ _ h ↦ hinj1 h, parallelPathPolyB_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by
      rw [card_glueLastCol, Finset.card_singleton, add_comm, pow_succ']
  have hsum2 : ∑ C ∈ Q₂, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * (2 * parallelPathPolyB n) := by
    have hfin2 : ∑ _r : Fin 2, (Polynomial.X : Polynomial ℤ) = 2 * Polynomial.X := by
      simp [two_mul]
    have hmul : Polynomial.X * (2 * parallelPathPolyB n) =
        (2 * Polynomial.X) * parallelPathPolyB n := by ring
    rw [hmul, ← hfin2, himg2, Finset.sum_image fun _ _ _ _ h ↦ hinj2 h, parallelPathPolyB_def,
      Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun ⟨r, D⟩ _ ↦ by
      rw [card_glueLastCol, Finset.card_singleton, add_comm, pow_succ']
  rw [parallelPathPolyB_def,
    ← Finset.sum_filter_add_sum_filter_not Q (fun C ↦ (colSlice C n).Nonempty), mul_add]
  exact congrArg₂ (· + ·) hsum1 hsum2

/-- Subtraction-indexed recurrence $B_n(x) = x(B_{n - 1}(x) + 2 B_{n - 2}(x))$ for `3 ≤ n`. -/
theorem parallelPathPolyB_rec {n : ℕ} (hn : 3 ≤ n) :
    parallelPathPolyB n =
      Polynomial.X * (parallelPathPolyB (n - 1) + 2 * parallelPathPolyB (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact parallelPathPolyB_add_two (n := k + 1) (by omega)

end RecurrenceB

section EvaluationAndCounterexample

/-- Evaluating `parallelPathPolyA` at `1` satisfies $A_{n + 2}(1) = 3 (A_{n + 1}(1) + A_n(1))$
for `1 ≤ n`. -/
theorem eval_one_parallelPathPolyA_add_two {n : ℕ} (hn : 1 ≤ n) :
    (parallelPathPolyA (n + 2)).eval 1 =
      3 * ((parallelPathPolyA (n + 1)).eval 1 + (parallelPathPolyA n).eval 1) := by
  rw [parallelPathPolyA_add_two hn]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  ring

/-- Evaluating `parallelPathPolyB` at `1` satisfies $B_{n + 2}(1) = B_{n + 1}(1) + 2 B_n(1)$ for
`1 ≤ n`. -/
theorem eval_one_parallelPathPolyB_add_two {n : ℕ} (hn : 1 ≤ n) :
    (parallelPathPolyB (n + 2)).eval 1 =
      (parallelPathPolyB (n + 1)).eval 1 + 2 * (parallelPathPolyB n).eval 1 := by
  rw [parallelPathPolyB_add_two hn]
  simp

/-- Explicit Jacobsthal evaluation $3 B_n(1) = 2 (2^n - (-1)^n)$ for all `n : ℕ`. -/
theorem three_mul_eval_one_parallelPathPolyB (n : ℕ) :
    3 * (parallelPathPolyB n).eval 1 = 2 * (2 ^ n - (-1 : ℤ) ^ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · have hemp : nonFloodingParallelPathFinsets 0 = ∅ := by
        ext C
        simp only [mem_nonFloodingParallelPathFinsets, Finset.notMem_empty, iff_false, not_and]
        intro _
        rw [Finset.eq_empty_of_isEmpty C, Finset.coe_empty, not_not, isFloodingCascadeSet_empty_iff]
        infer_instance
      simp [parallelPathPolyB_def, hemp]
    · simp
    · simp
    · have h1 := ih (k + 2) (by omega)
      have h0 := ih (k + 1) (by omega)
      have hrec := eval_one_parallelPathPolyB_add_two (n := k + 1) (by omega)
      calc 3 * (parallelPathPolyB (k + 3)).eval 1
          = 3 * (parallelPathPolyB (k + 2)).eval 1 +
              2 * (3 * (parallelPathPolyB (k + 1)).eval 1) := by rw [hrec]; ring
        _ = 2 * (2 ^ (k + 2) - (-1 : ℤ) ^ (k + 2)) +
              2 * (2 * (2 ^ (k + 1) - (-1 : ℤ) ^ (k + 1))) := by rw [h1, h0]
        _ = 2 * (2 ^ (k + 3) - (-1 : ℤ) ^ (k + 3)) := by ring

/-- Explicit $8$-vertex subset of `rectGridGraph 3 8` satisfying `HasParallelPathProperty` and
adjacent-row proximity without flooding the grid. -/
def rectGridThreeEightCounterexample : Finset (Fin 3 × Fin 8) :=
  {(2, 0), (1, 1), (0, 3), (2, 4), (1, 6), (0, 6), (1, 7), (0, 7)}

lemma rectGridThreeEightCounterexample_def :
    rectGridThreeEightCounterexample =
      {(2, 0), (1, 1), (0, 3), (2, 4), (1, 6), (0, 6), (1, 7), (0, 7)} := rfl

/-- On `rectGridGraph 3 8`, `rectGridThreeEightCounterexample` satisfies `HasParallelPathProperty`
and has adjacent-column contacts between rows `0` and `1` and between rows `1` and `2`, yet fails
to flood the graph. -/
theorem rectGridGraph_three_eight_counterexample :
    let G := rectGridGraph 3 8
    let C := (rectGridThreeEightCounterexample : Set (Fin 3 × Fin 8))
    HasParallelPathProperty C ∧
      (∃ j j' : Fin 8, ((j : ℤ) - (j' : ℤ)).natAbs ≤ 1 ∧ (0, j) ∈ C ∧ (1, j') ∈ C) ∧
      (∃ j j' : Fin 8, ((j : ℤ) - (j' : ℤ)).natAbs ≤ 1 ∧ (1, j) ∈ C ∧ (2, j') ∈ C) ∧
      ¬ IsFloodingCascadeSet G C := by
  intro G C
  refine ⟨?_, ⟨6, 6, by decide, by decide, by decide⟩, ⟨1, 0, by decide, by decide, by decide⟩, ?_⟩
  · refine ⟨fun _ ↦ ⟨⟨(2, 0), rfl, by decide⟩, ⟨(0, 7), rfl, by decide⟩⟩, fun l hl ↦ ?_⟩
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2, 0), Or.inl rfl, by decide⟩
    · exact ⟨(1, 1), Or.inl rfl, by decide⟩
    · exact ⟨(0, 3), Or.inr rfl, by decide⟩
    · exact ⟨(0, 3), Or.inl rfl, by decide⟩
    · exact ⟨(2, 4), Or.inl rfl, by decide⟩
    · exact ⟨(0, 6), Or.inr rfl, by decide⟩
    · exact ⟨(0, 6), Or.inl rfl, by decide⟩
  · let S : Finset (Fin 3 × Fin 8) := rectGridThreeEightCounterexample ∪ {(1, 0), (2, 1)}
    have hCS : C ⊆ (S : Set (Fin 3 × Fin 8)) := Finset.coe_subset.mpr Finset.subset_union_left
    have hstep : cascadeStep G (S : Set (Fin 3 × Fin 8)) ⊆ (S : Set (Fin 3 × Fin 8)) := by
      rw [← coe_cascadeFinsetStep]
      have heq : cascadeFinsetStep G S = S := by decide
      rw [heq]
    have hne : (S : Set (Fin 3 × Fin 8)) ≠ Set.univ := fun huniv ↦ by
      have hmem : ((0 : Fin 3), (0 : Fin 8)) ∈ S :=
        Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ _)
      exact absurd hmem (by decide)
    exact not_isFloodingCascadeSet_of_cascadeStep_subset hCS hstep hne

end EvaluationAndCounterexample

end Papers.arxiv_2504_04233
