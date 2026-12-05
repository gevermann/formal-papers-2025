module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.SignMatrix

/-!
# Row-Permutation Symmetries and Deformed Minimal Control Sequences

This module formalizes the row-permutation symmetry of Section `sec:symmetries` and the deformed
fractal triangle control sequences with minimal operator count $2^{n-1}$ of Subsection 5.1 from
M. M. Fedin and A. A. Morozov, *"Mathematical aspects of the decomposition of diagonal U(N)
operators"*, `arXiv:2510.11735v1`:
- Renumbering of control wires `permuteRows π A` (`fig:diag_row_comm`), preservation of
  `IsEvenControlSeq` and bijectivity of `prefixParity`, qubit-coordinate row permutation of
  `rMatrix`, non-degenerate recurrent decompositions along every control-wire permutation of
  `pbtSeq (m + 1)`, and the `fig:diag_row_comm` witness `witness_permuteRows_pbtSeq_fig_row_comm`.
- Layerwise pair-flip involution `flipControlPair` and recursive $+2$-shifted triangle control
  sequences `deformedHalfList`, `deformedInvHalfList`, `deformedList`, and `deformedSeq` matching
  `parts/Chapter5.tex:1596-1623` and `fig:n6example`.
- General length, multiplicity parity, `IsEvenControlSeq`, and `prefixParity` bijectivity theorems
  for `deformedSeq k` across all $k \in \mathbb{N}$, yielding non-degenerate minimal recurrent
  decompositions `diagUnitary_eq_recurrent_deformedSeq` (instantiated at $k = 1$, $n = 5$ in
  `witness_deformedSeq_decomposition`) distinct from `pbtSeq` and its row-permutation orbit.
- Concrete formalization and singular-matrix counterexample for the literal unshifted recurrence in
  `parts/Chapter5.tex:1618-1620` (`counterexample_unshifted_deformed_recurrence`).

## Main declarations

- `Papers.«arxiv-2510.11735».permuteRows`, `qubitWirePerm`, `rMatrix_permuteRows`:
  control-wire permutation of $A_n$, induced basis permutation on `Fin (2 ^ m)`, and row-permuted
  sign matrix identity.
- `Papers.«arxiv-2510.11735».permuteRows_isEvenControlSeq`, `prefixParity_permuteRows`,
  `prefixParity_permuteRows_bijective`, `diagUnitary_succ_eq_recurrent_permuteRows_pbtSeq`,
  `witness_permuteRows_pbtSeq_fig_row_comm`:
  row-symmetry invariance, valid permuted Perfect Binary Tree decompositions, and the
  `fig:diag_row_comm` witness.
- `Papers.«arxiv-2510.11735».flipControlPair`, `shiftControlPair`, `deformedHalfList`,
  `deformedInvHalfList`, `deformedList`, `deformedSeq`:
  deformed fractal triangle sequences (`parts/Chapter5.tex:1596-1623`, `fig:n6example`).
- `Papers.«arxiv-2510.11735».deformedSeq_isEvenControlSeq`, `prefixParity_deformedSeq_bijective`,
  `isUnit_det_rMatrix_deformedSeq`, `diagUnitary_eq_recurrent_deformedSeq`,
  `deformedSeq_one_ne_permuteRows_pbtSeq`, `deformedSeq_one_ne_pbtSeq`,
  `witness_deformedSeq_decomposition`:
  evenness, non-degeneracy, recurrent decomposition, orbit distinctness, and $n = 5$ witness.
- `Papers.«arxiv-2510.11735».literalUnshiftedDeformedList1`, `literalUnshiftedDeformedSeq1`,
  `counterexample_unshifted_deformed_recurrence`:
  singular-matrix counterexample for the literal unshifted display (`parts/Chapter5.tex:1618-1620`).

## Source correspondence

- Section `sec:symmetries` and `fig:diag_row_comm` (`parts/Chapter5.tex:883, 1043-1172`):
  `permuteRows`, `qubitWirePerm`, `permuteRows_isEvenControlSeq`, `prefixParity_permuteRows`,
  `prefixParity_permuteRows_bijective`, `rMatrix_permuteRows`,
  `permuteRows_pbtSeq_isEvenControlSeq`, `prefixParity_permuteRows_pbtSeq_bijective`,
  `diagUnitary_succ_eq_recurrent_permuteRows_pbtSeq`, `witness_permuteRows_pbtSeq_fig_row_comm`.
- Subsection 5.1, `fig:visual_proof_deform1`, `fig:visual_proof_deform1_triangle`, and
  `fig:n6example` (`parts/Chapter5.tex:1175-1623`): `flipControlPair`, `shiftControlPair`,
  `deformedHalfList`, `deformedInvHalfList`, `deformedList`, `deformedSeq`, `deformedList_zero`,
  `deformedInvHalfList_zero`, `deformedList_one`, `deformedInvHalfList_one`,
  `deformedHalfList_two`, `deformedHalfList_length`, `deformedList_length`,
  `deformedSeq_isEvenControlSeq`, `prefixParity_deformedSeq_bijective`,
  `isUnit_det_rMatrix_deformedSeq`, `diagUnitary_eq_recurrent_deformedSeq`,
  `deformedSeq_one_ne_pbtSeq`, `deformedSeq_one_ne_permuteRows_pbtSeq`,
  `witness_deformedSeq_decomposition`.

## Formalization notes

In `parts/Chapter5.tex:1618-1620`, $\overline{a_2} = 3 - a_2$ for $a_2 = \{2, 1, 2\}$ is written as
$\{2, 1, 2\}$ rather than $a_{2,\mathrm{inv}} = \{1, 2, 1\}$, and the general recursion
$a_{n+2} = a_n \circ \{2\} \circ \overline{a_n} \circ \{1\} \circ \overline{a_n} \circ \{2\} \circ
a_n$ omits the $+ 2$ upward layer shift described in `parts/Chapter5.tex:1602, 1612` and
illustrated in `parts/Chapter5.tex:1605, 1615` and `fig:n6example`. Evaluating the literal
unshifted recursion at $n = 2$ (`literalUnshiftedDeformedList1`, `literalUnshiftedDeformedSeq1`)
omits control wires `2, 3` (1-based `3, 4`), fails `prefixParity` bijectivity, and yields
$\det(r_5) = 0$ (`counterexample_unshifted_deformed_recurrence`), whereas including the $+ 2$ layer
shift (`deformedHalfList`, `deformedSeq`) matches all examples and yields a valid non-degenerate
decomposition for every $k \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix
open scoped BigOperators Matrix

/-! ### Row-permutation symmetry of control sequences (`sec:symmetries`, `fig:diag_row_comm`) -/

/-- Renumbering of the control wires in a control sequence $A_n$ by a permutation
`π : Equiv.Perm (Fin (n - 1))` (`parts/Chapter5.tex:883`, `fig:diag_row_comm`). -/
def permuteRows {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) (A : ControlSeq n) : ControlSeq n :=
  fun i ↦ π (A i)

theorem permuteRows_def {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) (A : ControlSeq n) :
    permuteRows π A = fun i ↦ π (A i) := by
  rfl

@[simp]
theorem permuteRows_apply {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) (A : ControlSeq n)
    (i : Fin (2 ^ (n - 1))) :
    permuteRows π A i = π (A i) := by
  rfl

private theorem perm_apply_eq_iff {α : Type*} (π : Equiv.Perm α) (x y : α) :
    (π x = y) ↔ (x = π.symm y) :=
  ⟨fun h ↦ by rw [← h, π.symm_apply_apply], fun h ↦ by rw [h, π.apply_symm_apply]⟩

/-- Permuting control-wire indices preserves `IsEvenControlSeq` (`parts/Chapter5.tex:883`). -/
theorem permuteRows_isEvenControlSeq {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) {A : ControlSeq n}
    (hA : IsEvenControlSeq A) :
    IsEvenControlSeq (permuteRows π A) := by
  rw [isEvenControlSeq_iff] at hA ⊢
  intro q
  simpa only [permuteRows_apply, perm_apply_eq_iff] using hA (π.symm q)

/-- Prefix parities of `permuteRows π A` pull back along `π.symm` on control-wire indices
(`parts/Chapter5.tex:883`, `fig:diag_row_comm`). -/
theorem prefixParity_permuteRows {n : ℕ} (π : Equiv.Perm (Fin (n - 1))) (A : ControlSeq n)
    (i : Fin (2 ^ (n - 1))) (q : Fin (n - 1)) :
    prefixParity (permuteRows π A) i q = prefixParity A i (π.symm q) := by
  simp only [prefixParity_apply, permuteRows_apply, perm_apply_eq_iff]

/-- Bijectivity of `prefixParity` is invariant under permuting control-wire rows by `π`
(`parts/Chapter5.tex:883`, `fig:diag_row_comm`). -/
theorem prefixParity_permuteRows_bijective {n : ℕ} (π : Equiv.Perm (Fin (n - 1)))
    (A : ControlSeq n) :
    Function.Bijective (prefixParity A) ↔
      Function.Bijective (prefixParity (permuteRows π A)) := by
  let e : (Fin (n - 1) → Fin 2) ≃ (Fin (n - 1) → Fin 2) :=
    Equiv.arrowCongr π (Equiv.refl (Fin 2))
  have hcomp : prefixParity (permuteRows π A) = e ∘ prefixParity A := by
    ext i q
    rw [Function.comp_apply, prefixParity_permuteRows]
    rfl
  have hinv : prefixParity A = e.symm ∘ prefixParity (permuteRows π A) := by
    rw [hcomp]
    ext i q
    simp [e]
  exact ⟨fun h ↦ hcomp ▸ e.bijective.comp h, fun h ↦ hinv ▸ e.symm.bijective.comp h⟩

/-- Basis-state permutation on `Fin (2 ^ m)` induced by permuting qubit coordinates in
`bitsEquiv m` via `π : Equiv.Perm (Fin m)` (`parts/Chapter5.tex:883`). -/
def qubitWirePerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 ^ m)) :=
  (bitsEquiv m).symm.trans ((Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))).trans (bitsEquiv m))

@[simp]
theorem qubitWirePerm_bitsEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) (ρ : Fin m → Fin 2) :
    qubitWirePerm π (bitsEquiv m ρ) = bitsEquiv m (ρ ∘ π) := by
  simp only [qubitWirePerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Sign matrix row-permutation identity: `rMatrix (m + 1) (permuteRows π A)` is obtained from
`rMatrix (m + 1) A` by reindexing rows via `qubitWirePerm π` (`parts/Chapter5.tex:883`,
`fig:diag_row_comm`). -/
theorem rMatrix_permuteRows (m : ℕ) (π : Equiv.Perm (Fin m)) (A : ControlSeq (m + 1)) :
    rMatrix (m + 1) (permuteRows (n := m + 1) π A) =
      (rMatrix (m + 1) A).submatrix (qubitWirePerm π) id := by
  ext j i
  obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j
  have hsymm1 : (bitsEquiv (m + 1 - 1)).symm (bitsEquiv m ρ) = ρ :=
    (bitsEquiv m).symm_apply_apply ρ
  have hsymm2 : (bitsEquiv (m + 1 - 1)).symm (bitsEquiv m (ρ ∘ π)) = ρ ∘ π :=
    (bitsEquiv m).symm_apply_apply (ρ ∘ π)
  simp only [Matrix.submatrix_apply, qubitWirePerm_bitsEquiv, id_eq, rMatrix_apply, hsymm1,
    hsymm2, chiSeq_apply, permuteRows_apply, Function.comp_apply]

/-- For every $m \ge 1$ and wire permutation `π : Equiv.Perm (Fin m)`,
`permuteRows π (pbtSeq (m + 1) _)` satisfies `IsEvenControlSeq` (`parts/Chapter5.tex:883`). -/
theorem permuteRows_pbtSeq_isEvenControlSeq {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    IsEvenControlSeq (permuteRows (n := m + 1) π (pbtSeq (m + 1) (by omega))) :=
  permuteRows_isEvenControlSeq (n := m + 1) π (pbtSeq_isEvenControlSeq (m + 1) (by omega))

/-- For every $m \ge 1$ and wire permutation `π : Equiv.Perm (Fin m)`,
`permuteRows π (pbtSeq (m + 1) _)` has bijective `prefixParity` (`parts/Chapter5.tex:883`). -/
theorem prefixParity_permuteRows_pbtSeq_bijective {m : ℕ} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin m)) :
    Function.Bijective
      (prefixParity (permuteRows (n := m + 1) π (pbtSeq (m + 1) (by omega)))) :=
  (prefixParity_permuteRows_bijective (n := m + 1) π _).mp (prefixParity_pbtSeq_bijective m hm)

/-- Every control-wire permutation `permuteRows π (pbtSeq (m + 1) _)` ($m \ge 1$) and gate $X$
satisfying `IsXMatrix X` yield a valid non-degenerate recurrent decomposition of
`diagUnitary (m + 1) α` with minimal count of $2^m$ control operators
(`parts/Chapter5.tex:883-886`, `fig:diag_row_comm`). -/
theorem diagUnitary_succ_eq_recurrent_permuteRows_pbtSeq {m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (π : Equiv.Perm (Fin m))
    (α : Fin (2 ^ (m + 1)) → ℝ) :
    let A : ControlSeq (m + 1) := permuteRows (n := m + 1) π (pbtSeq (m + 1) (by omega))
    let p := (paramLinearEquiv A (prefixParity_permuteRows_pbtSeq_bijective hm π)).symm α
    diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m p.1) 1 * uTail (m + 1) X A p.2 :=
  diagUnitary_succ_eq_recurrent_of_valid hX (permuteRows_pbtSeq_isEvenControlSeq hm π)
    (prefixParity_permuteRows_pbtSeq_bijective hm π) α

/-- Non-vacuity witness matching `fig:diag_row_comm` (`parts/Chapter5.tex:1043-1172`): swapping
control wires `1` and `3` (1-based `2` and `4`) on $m = 4$ control wires ($n = 5$ qubits) yields
an explicit permuted control sequence distinct from `pbtSeq 5`, an invertible sign matrix $r_5$,
and a recurrent decomposition of `diagUnitary 5 α` for `pauliX` and every `α : Fin (2 ^ 5) → ℝ`. -/
theorem witness_permuteRows_pbtSeq_fig_row_comm :
    let π : Equiv.Perm (Fin 4) := Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩
    let A : ControlSeq 5 := permuteRows (n := 5) π (pbtSeq 5 (by decide))
    List.ofFn A = [1, 2, 1, 3, 1, 2, 1, 0, 1, 2, 1, 3, 1, 2, 1, 0] ∧
      A ≠ pbtSeq 5 (by decide) ∧
      IsUnit (rMatrix 5 A).det ∧
      ∀ α : Fin (2 ^ 5) → ℝ,
        let p :=
          (paramLinearEquiv A (prefixParity_permuteRows_pbtSeq_bijective (by decide) π)).symm α
        diagUnitary 5 α = qubitKronecker (diagUnitary 4 p.1) 1 * uTail 5 pauliX A p.2 := by
  intro π A
  have hofFn : List.ofFn A = [1, 2, 1, 3, 1, 2, 1, 0, 1, 2, 1, 3, 1, 2, 1, 0] := by
    have hmap : List.ofFn A = (List.ofFn (pbtSeq 5 (by decide))).map π := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [A, permuteRows_apply]
    rw [hmap, ofFn_pbtSeq, pbtList_four_eq]
    decide
  have hne : A ≠ pbtSeq 5 (by decide) := by
    intro h
    have hlist : List.ofFn A = List.ofFn (pbtSeq 5 (by decide)) := congr_arg List.ofFn h
    rw [hofFn, ofFn_pbtSeq, pbtList_four_eq] at hlist
    exact absurd hlist (by decide)
  have hdet : IsUnit (rMatrix 5 A).det :=
    (isUnit_det_rMatrix_iff_bijective 4 A).mpr
      (prefixParity_permuteRows_pbtSeq_bijective (by decide) π)
  exact ⟨hofFn, hne, hdet, fun α ↦
    diagUnitary_succ_eq_recurrent_permuteRows_pbtSeq (m := 4) (by decide) pauliX_isXMatrix π α⟩

/-! ### Subsection 5.1: Deformed fractal triangle sequence (`fig:visual_proof_deform1_triangle`,
`fig:n6example`) -/

/-- Layerwise pair-flip involution on `Fin (2 * k)` swapping adjacent control wires
`2 * m ↔ 2 * m + 1` (`parts/Chapter5.tex:1602, 1612`, `fig:visual_proof_deform1_triangle`). -/
def flipControlPair {k : ℕ} (q : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if q.1 % 2 = 0 then q.1 + 1 else q.1 - 1, by have := q.isLt; split_ifs <;> omega⟩

theorem flipControlPair_def {k : ℕ} (q : Fin (2 * k)) :
    flipControlPair q =
      ⟨if q.1 % 2 = 0 then q.1 + 1 else q.1 - 1, by have := q.isLt; split_ifs <;> omega⟩ := by
  rfl

@[simp]
theorem flipControlPair_val {k : ℕ} (q : Fin (2 * k)) :
    (flipControlPair q).1 = if q.1 % 2 = 0 then q.1 + 1 else q.1 - 1 := by
  rfl

/-- `flipControlPair` is an involution on `Fin (2 * k)`. -/
theorem flipControlPair_involutive (k : ℕ) :
    Function.Involutive (flipControlPair (k := k)) := by
  intro q
  ext
  simp only [flipControlPair_val]
  split_ifs <;> omega

@[simp]
theorem flipControlPair_flipControlPair {k : ℕ} (q : Fin (2 * k)) :
    flipControlPair (flipControlPair q) = q :=
  flipControlPair_involutive k q

/-- `flipControlPair` is a bijection on `Fin (2 * k)`. -/
theorem flipControlPair_bijective (k : ℕ) :
    Function.Bijective (flipControlPair (k := k)) :=
  (flipControlPair_involutive k).bijective

/-- Upward layer shift `q ↦ q + 2` from `Fin (2 * (k + 1))` into `Fin (2 * (k + 2))`
(`parts/Chapter5.tex:1602, 1612`). -/
def shiftControlPair {k : ℕ} (q : Fin (2 * (k + 1))) : Fin (2 * (k + 2)) :=
  ⟨q.1 + 2, by omega⟩

@[simp]
theorem shiftControlPair_val {k : ℕ} (q : Fin (2 * (k + 1))) :
    (shiftControlPair q).1 = q.1 + 2 := by
  rfl

private theorem flipControlPair_shiftControlPair {k : ℕ} (q : Fin (2 * (k + 1))) :
    flipControlPair (shiftControlPair q) = shiftControlPair (flipControlPair q) := by
  ext
  simp only [flipControlPair_val, shiftControlPair_val]
  have hmod : (q.1 + 2) % 2 = q.1 % 2 := Nat.add_mod_right q.1 2
  rw [hmod]
  split_ifs <;> omega

/-- Shifted recursive deformed triangle half-sequence $a_{2(k+1)}$ of length $2^{2(k+1)} - 1$ in
`Fin (2 * (k + 1))`, adding two control layers per step (`parts/Chapter5.tex:1596-1623`,
`fig:visual_proof_deform1_triangle`, `fig:n6example`). -/
def deformedHalfList : (k : ℕ) → List (Fin (2 * (k + 1)))
  | 0 => [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
  | k + 1 =>
    let prev := deformedHalfList k
    let inv := prev.map flipControlPair
    (prev.map shiftControlPair) ++ [⟨1, by omega⟩] ++ (inv.map shiftControlPair) ++
      [⟨0, by omega⟩] ++ (inv.map shiftControlPair) ++ [⟨1, by omega⟩] ++
      (prev.map shiftControlPair)

@[simp]
theorem deformedHalfList_zero :
    deformedHalfList 0 = [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] := by
  rfl

/-- Recursive step of `deformedHalfList (k + 1)` placing $+2$-shifted normal triangles in the outer
quarters and $+2$-shifted inverted triangles in the central quarters
(`parts/Chapter5.tex:1592-1606`, `fig:visual_proof_deform1_triangle`). -/
theorem deformedHalfList_succ (k : ℕ) :
    deformedHalfList (k + 1) =
      (deformedHalfList k).map shiftControlPair ++ [⟨1, by omega⟩] ++
        ((deformedHalfList k).map flipControlPair).map shiftControlPair ++
        [⟨0, by omega⟩] ++
        ((deformedHalfList k).map flipControlPair).map shiftControlPair ++
        [⟨1, by omega⟩] ++ (deformedHalfList k).map shiftControlPair := by
  rfl

/-- Inverted deformed triangle half-sequence $a_{2(k+1),\mathrm{inv}}$ obtained by applying
`flipControlPair` to `deformedHalfList k` (`parts/Chapter5.tex:1609-1616`). -/
def deformedInvHalfList (k : ℕ) : List (Fin (2 * (k + 1))) :=
  (deformedHalfList k).map flipControlPair

theorem deformedInvHalfList_def (k : ℕ) :
    deformedInvHalfList k = (deformedHalfList k).map flipControlPair := by
  rfl

/-- Recursive decomposition of `deformedInvHalfList (k + 1)` placing inverted triangles in the
outer quarters and normal triangles in the central quarters
(`fig:visual_proof_deform1_triangle`, `parts/Chapter5.tex:1459, 1612-1616`). -/
theorem deformedInvHalfList_succ (k : ℕ) :
    deformedInvHalfList (k + 1) =
      (deformedInvHalfList k).map shiftControlPair ++ [⟨0, by omega⟩] ++
        (deformedHalfList k).map shiftControlPair ++ [⟨1, by omega⟩] ++
        (deformedHalfList k).map shiftControlPair ++ [⟨0, by omega⟩] ++
        (deformedInvHalfList k).map shiftControlPair := by
  have h1 : flipControlPair (⟨1, by omega⟩ : Fin (2 * (k + 2))) = ⟨0, by omega⟩ :=
    Fin.ext (by simp only [flipControlPair_val]; decide)
  have h0 : flipControlPair (⟨0, by omega⟩ : Fin (2 * (k + 2))) = ⟨1, by omega⟩ :=
    Fin.ext (by simp only [flipControlPair_val]; decide)
  have hprev : ((deformedHalfList k).map shiftControlPair).map flipControlPair =
      (deformedInvHalfList k).map shiftControlPair := by
    rw [deformedInvHalfList_def, List.map_map, List.map_map]
    exact List.map_congr_left fun q _ ↦ flipControlPair_shiftControlPair q
  have hinv : (((deformedHalfList k).map flipControlPair).map shiftControlPair).map
        flipControlPair =
      (deformedHalfList k).map shiftControlPair := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply, flipControlPair_shiftControlPair,
      flipControlPair_flipControlPair]
  simp only [deformedInvHalfList_def, deformedHalfList_succ, List.map_append, List.map_singleton,
    h1, h0, hprev, hinv]

/-- Full deformed triangle control list $A_{2(k+1)} = a_{2(k+1)} \circ \{0\}$ of length
$2^{2(k+1)}$ in `Fin (2 * (k + 1))` (`parts/Chapter5.tex:1596-1606`). -/
def deformedList (k : ℕ) : List (Fin (2 * (k + 1))) :=
  deformedHalfList k ++ [⟨0, by omega⟩]

theorem deformedList_def (k : ℕ) :
    deformedList k = deformedHalfList k ++ [⟨0, by omega⟩] := by
  rfl

/-- Concrete evaluation of `deformedList 0` in 0-based `Fin 2`, matching 1-based
$A_2 = \{2, 1, 2, 1\}$ (`parts/Chapter5.tex:1600`). -/
theorem deformedList_zero :
    deformedList 0 = [1, 0, 1, 0] := by
  decide

/-- Concrete evaluation of `deformedInvHalfList 0` in 0-based `Fin 2`, matching 1-based
$a_{2,\mathrm{inv}} = \{1, 2, 1\}$ (`parts/Chapter5.tex:1610`). -/
theorem deformedInvHalfList_zero :
    deformedInvHalfList 0 = [0, 1, 0] := by
  decide

/-- Concrete evaluation of `deformedList 1` in 0-based `Fin 4`, matching 1-based
$A_4 = \{4, 3, 4, 2, 3, 4, 3, 1, 3, 4, 3, 2, 4, 3, 4, 1\}$ (`parts/Chapter5.tex:1605`). -/
theorem deformedList_one :
    deformedList 1 = [3, 2, 3, 1, 2, 3, 2, 0, 2, 3, 2, 1, 3, 2, 3, 0] := by
  decide

/-- Concrete evaluation of `deformedInvHalfList 1` in 0-based `Fin 4`, matching 1-based
$a_{4,\mathrm{inv}} = \{3, 4, 3, 1, 4, 3, 4, 2, 4, 3, 4, 1, 3, 4, 3\}$
(`parts/Chapter5.tex:1615`). -/
theorem deformedInvHalfList_one :
    deformedInvHalfList 1 = [2, 3, 2, 0, 3, 2, 3, 1, 3, 2, 3, 0, 2, 3, 2] := by
  decide

/-- Concrete evaluation of all $63$ vertices of `deformedHalfList 2` in 0-based `Fin 6`, matching
the three-layer deformed tree diagram for $6$ control rows (`fig:n6example`,
`parts/Chapter5.tex:1468-1579`). -/
theorem deformedHalfList_two :
    deformedHalfList 2 =
      [5, 4, 5, 3, 4, 5, 4, 2, 4, 5, 4, 3, 5, 4, 5, 1,
       4, 5, 4, 2, 5, 4, 5, 3, 5, 4, 5, 2, 4, 5, 4, 0,
       4, 5, 4, 2, 5, 4, 5, 3, 5, 4, 5, 2, 4, 5, 4, 1,
       5, 4, 5, 3, 4, 5, 4, 2, 4, 5, 4, 3, 5, 4, 5] := by
  decide

private theorem two_pow_two_mul_succ (k : ℕ) :
    2 ^ (2 * (k + 1 + 1)) = 4 * 2 ^ (2 * (k + 1)) := by
  have hexp : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
  rw [hexp, pow_add]
  ring

/-- `deformedHalfList k` has length $2^{2(k+1)} - 1$ for every $k \in \mathbb{N}$
(`parts/Chapter5.tex:1596-1623`, `fig:n6example`). -/
@[simp]
theorem deformedHalfList_length :
    ∀ k : ℕ, (deformedHalfList k).length = 2 ^ (2 * (k + 1)) - 1
  | 0 => by rfl
  | k + 1 => by
    simp only [deformedHalfList_succ, List.length_append, List.length_map,
      deformedHalfList_length k, List.length_singleton]
    have hpow : 1 ≤ 2 ^ (2 * (k + 1)) := Nat.one_le_two_pow
    rw [two_pow_two_mul_succ k]
    omega

/-- `deformedInvHalfList k` has length $2^{2(k+1)} - 1$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem deformedInvHalfList_length (k : ℕ) :
    (deformedInvHalfList k).length = 2 ^ (2 * (k + 1)) - 1 := by
  rw [deformedInvHalfList_def, List.length_map, deformedHalfList_length]

/-- `deformedList k` has length $2^{2(k+1)}$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem deformedList_length (k : ℕ) :
    (deformedList k).length = 2 ^ (2 * (k + 1)) := by
  rw [deformedList_def, List.length_append, deformedHalfList_length, List.length_singleton]
  have hpow : 1 ≤ 2 ^ (2 * (k + 1)) := Nat.one_le_two_pow
  omega

/-- Deformed minimal control sequence
$A_{2(k+1)+1} : \mathrm{Fin}(2^{2(k+1)}) \to \mathrm{Fin}(2(k+1))$ on $n = 2(k+1)+1$ qubits
(`parts/Chapter5.tex:1596-1623`). -/
def deformedSeq (k : ℕ) : ControlSeq (2 * (k + 1) + 1) :=
  fun i ↦ (deformedList k).get (i.cast (deformedList_length k).symm)

theorem deformedSeq_def (k : ℕ) :
    deformedSeq k = fun i ↦ (deformedList k).get (i.cast (deformedList_length k).symm) := by
  rfl

@[simp]
theorem deformedSeq_apply (k : ℕ) (i : Fin (2 ^ (2 * (k + 1)))) :
    deformedSeq k i =
      (deformedList k)[i.1]'(by rw [deformedList_length]; exact i.isLt) := by
  rfl

/-- Converting `deformedSeq k` to a list via `List.ofFn` recovers `deformedList k`. -/
theorem ofFn_deformedSeq (k : ℕ) :
    List.ofFn (deformedSeq k) = deformedList k := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp

/-! ### Multiplicity parity and `prefixParity` bijectivity of `deformedSeq` -/

private theorem count_lt_two_map_shift {k : ℕ} (L : List (Fin (2 * (k + 1))))
    {q : Fin (2 * (k + 2))} (hq : q.1 < 2) :
    (L.map shiftControlPair).count q = 0 := by
  rw [List.count_eq_zero, List.mem_map]
  rintro ⟨r, _, heq⟩
  have hval := congr_arg Fin.val heq
  simp only [shiftControlPair_val] at hval
  omega

private theorem count_shiftControlPair_map {k : ℕ} (q : Fin (2 * (k + 1))) :
    ∀ L : List (Fin (2 * (k + 1))),
      (L.map shiftControlPair).count (shiftControlPair q) = L.count q
  | [] => rfl
  | x :: xs => by
    have hxq : (shiftControlPair x = shiftControlPair q) ↔ (x = q) := by
      simp [Fin.ext_iff]
    by_cases hx : x = q <;> simp [hx, hxq, count_shiftControlPair_map q xs]

private theorem count_map_flipControlPair {k : ℕ} (q : Fin (2 * k)) :
    ∀ L : List (Fin (2 * k)),
      (L.map flipControlPair).count q = L.count (flipControlPair q)
  | [] => rfl
  | x :: xs => by
    have hxq : (flipControlPair x = q) ↔ (x = flipControlPair q) :=
      ⟨fun h ↦ by rw [← h, flipControlPair_flipControlPair],
       fun h ↦ by rw [h, flipControlPair_flipControlPair]⟩
    by_cases hx : x = flipControlPair q <;> simp [hx, hxq, count_map_flipControlPair q xs]

/-- Control wire `0` appears exactly once in `deformedHalfList k` for every $k \in \mathbb{N}$. -/
theorem deformedHalfList_count_zero :
    ∀ k : ℕ, (deformedHalfList k).count ⟨0, by omega⟩ = 1
  | 0 => by decide
  | k + 1 => by
    have h0 : ∀ L : List (Fin (2 * (k + 1))),
        (L.map shiftControlPair).count (⟨0, by omega⟩ : Fin (2 * (k + 2))) = 0 :=
      fun L ↦ count_lt_two_map_shift L (by simp)
    have h10 : ([⟨1, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨0, by omega⟩ = 0 :=
      List.count_eq_zero.mpr (by simp)
    have h00 : ([⟨0, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨0, by omega⟩ = 1 := by simp
    simp only [deformedHalfList_succ, List.count_append, h0, h10, h00]

/-- Control wire `1` appears exactly twice in `deformedHalfList k` for every $k \in \mathbb{N}$. -/
theorem deformedHalfList_count_one :
    ∀ k : ℕ, (deformedHalfList k).count ⟨1, by omega⟩ = 2
  | 0 => by decide
  | k + 1 => by
    have h1 : ∀ L : List (Fin (2 * (k + 1))),
        (L.map shiftControlPair).count (⟨1, by omega⟩ : Fin (2 * (k + 2))) = 0 :=
      fun L ↦ count_lt_two_map_shift L (by simp)
    have h01 : ([⟨0, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨1, by omega⟩ = 0 :=
      List.count_eq_zero.mpr (by simp)
    have h11 : ([⟨1, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨1, by omega⟩ = 1 := by simp
    simp only [deformedHalfList_succ, List.count_append, h1, h01, h11]

/-- Total parity of `deformedHalfList k`: control wire `0` appears an odd number of times (`1`) and
every wire `q ≠ 0` appears an even number of times. -/
theorem deformedHalfList_count_mod_two :
    ∀ (k : ℕ) (q : Fin (2 * (k + 1))),
      (deformedHalfList k).count q % 2 = if q.1 = 0 then 1 else 0
  | 0, q => by fin_cases q <;> decide
  | k + 1, q => by
    by_cases hq0 : q.1 = 0
    · have hq : q = ⟨0, by omega⟩ := Fin.ext hq0
      rw [hq, deformedHalfList_count_zero]
      rfl
    · by_cases hq1 : q.1 = 1
      · have hq : q = ⟨1, by omega⟩ := Fin.ext hq1
        rw [hq, deformedHalfList_count_one]
        rfl
      · have hge : 2 ≤ q.1 := by omega
        let r : Fin (2 * (k + 1)) := ⟨q.1 - 2, by omega⟩
        have hqr : q = shiftControlPair r := Fin.ext (by simp [r]; omega)
        have hne0 : (⟨0, by omega⟩ : Fin (2 * (k + 2))) ≠ shiftControlPair r := fun h ↦ by
          have hv := congr_arg Fin.val h
          simp only [shiftControlPair_val] at hv
          omega
        have hne1 : (⟨1, by omega⟩ : Fin (2 * (k + 2))) ≠ shiftControlPair r := fun h ↦ by
          have hv := congr_arg Fin.val h
          simp only [shiftControlPair_val] at hv
          omega
        have hs0 : ([⟨0, by omega⟩] : List (Fin (2 * (k + 2)))).count (shiftControlPair r) = 0 :=
          List.count_eq_zero.mpr (by simpa using hne0.symm)
        have hs1 : ([⟨1, by omega⟩] : List (Fin (2 * (k + 2)))).count (shiftControlPair r) = 0 :=
          List.count_eq_zero.mpr (by simpa using hne1.symm)
        have hr0 : r.1 + 2 ≠ 0 := by omega
        rw [hqr, deformedHalfList_succ]
        simp only [List.count_append, count_shiftControlPair_map, hs0, hs1, shiftControlPair_val,
          hr0, ↓reduceIte]
        omega

private theorem ofFn_succ_snoc {α : Type*} {M : ℕ} (f : Fin (M + 1) → α) :
    List.ofFn f = List.ofFn (f ∘ Fin.castSucc) ++ [f (Fin.last M)] := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_ofFn]
  by_cases hk : k < M
  · rw [List.getElem_append_left (by simpa using hk)]
    simp only [List.getElem_ofFn, Function.comp_apply]
    congr 1
  · have hkeq : k = M := by simp at hk1; omega
    subst hkeq
    rw [List.getElem_append_right (by simp)]
    simp [Fin.last]

private theorem list_count_ofFn {α : Type*} [DecidableEq α] :
    ∀ {N : ℕ} (f : Fin N → α) (q : α),
      (List.ofFn f).count q = ∑ i : Fin N, if f i = q then 1 else 0
  | 0, _, _ => by simp
  | M + 1, f, q => by
    rw [ofFn_succ_snoc, List.count_append, list_count_ofFn (f ∘ Fin.castSucc) q,
      Fin.sum_univ_castSucc]
    by_cases h : f (Fin.last M) = q <;> simp [h]

/-- Every deformed triangle control sequence `deformedSeq k` satisfies `IsEvenControlSeq`
(`parts/Chapter5.tex:1596-1623`). -/
theorem deformedSeq_isEvenControlSeq (k : ℕ) : IsEvenControlSeq (deformedSeq k) := by
  rw [isEvenControlSeq_iff]
  intro q
  rw [← list_count_ofFn (deformedSeq k) q, ofFn_deformedSeq, deformedList_def, List.count_append]
  by_cases hq : q.1 = 0
  · have hq0 : q = ⟨0, by omega⟩ := Fin.ext hq
    rw [hq0, deformedHalfList_count_zero k, List.count_singleton_self]
  · have hne : q ≠ ⟨0, by omega⟩ := fun h ↦ hq (congr_arg Fin.val h)
    have hsingle : ([⟨0, by omega⟩] : List (Fin (2 * (k + 1)))).count q = 0 :=
      List.count_eq_zero.mpr (by simpa using hne)
    rw [hsingle, add_zero, deformedHalfList_count_mod_two k q]
    simp [hq]

private theorem take_succ_eq_append_getElem {α : Type*} :
    ∀ (L : List α) {k : ℕ} (hk : k < L.length),
      L.take (k + 1) = L.take k ++ [L[k]]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | x :: xs, k + 1, hk => by
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    change x :: xs.take (k + 1) = x :: (xs.take k ++ [xs[k]'hk'])
    exact congr_arg (x :: ·) (take_succ_eq_append_getElem xs hk')

private theorem take_map_eq {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ), (L.map f).take n = (L.take n).map f
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | x :: xs, n + 1 => congr_arg (f x :: ·) (take_map_eq f xs n)

private theorem take_add_length_append {α : Type*} (A B : List α) (r : ℕ) :
    (A ++ B).take (A.length + r) = A ++ B.take r := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem sum_filter_lt_eq_take_count {α : Type*} [DecidableEq α] {N : ℕ}
    (f : Fin N → α) (q : α) :
    ∀ {r : ℕ}, r ≤ N →
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < r), if f k = q then 1 else 0) =
        ((List.ofFn f).take r).count q
  | 0, _ => by simp
  | r + 1, hr => by
    let rFin : Fin N := ⟨r, hr⟩
    have hfilter : Finset.univ.filter (fun k : Fin N ↦ k.1 < r + 1) =
        insert rFin (Finset.univ.filter (fun k : Fin N ↦ k.1 < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rFin]
      omega
    have hnotmem : rFin ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < r) := by
      simp [rFin]
    have hlen : r < (List.ofFn f).length := by simpa using hr
    rw [hfilter, Finset.sum_insert hnotmem, sum_filter_lt_eq_take_count f q (Nat.le_of_lt hr),
      take_succ_eq_append_getElem (List.ofFn f) hlen, List.count_append, List.getElem_ofFn]
    by_cases hfq : f rFin = q <;> simp [hfq, rFin, add_comm]

private def deformedTakeParity (k idx : ℕ) (q : Fin (2 * (k + 1))) : Fin 2 :=
  ⟨((deformedHalfList k).take idx).count q % 2, Nat.mod_lt _ (by decide)⟩

private def quarterPrefix (k : ℕ) : Fin 4 → List (Fin (2 * (k + 2)))
  | 0 => []
  | 1 => (deformedHalfList k).map shiftControlPair ++ [⟨1, by omega⟩]
  | 2 => (deformedHalfList k).map shiftControlPair ++ [⟨1, by omega⟩] ++
      ((deformedInvHalfList k).map shiftControlPair ++ [⟨0, by omega⟩])
  | 3 => (deformedHalfList k).map shiftControlPair ++ [⟨1, by omega⟩] ++
      ((deformedInvHalfList k).map shiftControlPair ++ [⟨0, by omega⟩]) ++
      ((deformedInvHalfList k).map shiftControlPair ++ [⟨1, by omega⟩])

private def quarterSublist (k : ℕ) : Fin 4 → List (Fin (2 * (k + 1)))
  | 0 => deformedHalfList k
  | 1 => deformedInvHalfList k
  | 2 => deformedInvHalfList k
  | 3 => deformedHalfList k

private theorem deformedHalfList_succ_take_quarter (k : ℕ) (c : Fin 4) {r : ℕ}
    (hr : r < 2 ^ (2 * (k + 1))) :
    (deformedHalfList (k + 1)).take (c.1 * 2 ^ (2 * (k + 1)) + r) =
      quarterPrefix k c ++ ((quarterSublist k c).take r).map shiftControlPair := by
  let N := 2 ^ (2 * (k + 1))
  let P := (deformedHalfList k).map shiftControlPair
  let I := (deformedInvHalfList k).map shiftControlPair
  let B0 : List (Fin (2 * (k + 2))) := P ++ [⟨1, by omega⟩]
  let B1 : List (Fin (2 * (k + 2))) := I ++ [⟨0, by omega⟩]
  let B2 : List (Fin (2 * (k + 2))) := I ++ [⟨1, by omega⟩]
  have hpow : 1 ≤ N := Nat.one_le_two_pow
  have hPlen : P.length = N - 1 := by simp [P, N]
  have hIlen : I.length = N - 1 := by simp [I, N]
  have hB0 : B0.length = N := by
    simp only [B0, List.length_append, hPlen, List.length_singleton]; omega
  have hB1 : B1.length = N := by
    simp only [B1, List.length_append, hIlen, List.length_singleton]; omega
  have hB2 : B2.length = N := by
    simp only [B2, List.length_append, hIlen, List.length_singleton]; omega
  have hsplit : deformedHalfList (k + 1) = B0 ++ (B1 ++ (B2 ++ P)) := by
    simp [deformedHalfList_succ, deformedInvHalfList_def, B0, B1, B2, P, I, List.append_assoc]
  have htakeB0 : B0.take r = ((deformedHalfList k).take r).map shiftControlPair := by
    rw [List.take_append_of_le_length (by omega), take_map_eq]
  have htakeB1 : B1.take r = ((deformedInvHalfList k).take r).map shiftControlPair := by
    rw [List.take_append_of_le_length (by omega), take_map_eq]
  have htakeB2 : B2.take r = ((deformedInvHalfList k).take r).map shiftControlPair := by
    rw [List.take_append_of_le_length (by omega), take_map_eq]
  have htakeP : P.take r = ((deformedHalfList k).take r).map shiftControlPair :=
    take_map_eq _ _ _
  rw [hsplit]
  fin_cases c
  · simp only [zero_mul, zero_add, quarterPrefix, quarterSublist, List.nil_append]
    rw [List.take_append_of_le_length (by omega), htakeB0]
  · change (B0 ++ (B1 ++ (B2 ++ P))).take (1 * N + r) =
      B0 ++ ((deformedInvHalfList k).take r).map shiftControlPair
    rw [one_mul, ← hB0, take_add_length_append, List.take_append_of_le_length (by omega), htakeB1]
  · change (B0 ++ (B1 ++ (B2 ++ P))).take (2 * N + r) =
      quarterPrefix k 2 ++ ((deformedInvHalfList k).take r).map shiftControlPair
    have hidx : 2 * N + r = B0.length + (B1.length + r) := by omega
    rw [hidx, take_add_length_append, take_add_length_append,
      List.take_append_of_le_length (by omega), htakeB2]
    simp only [quarterPrefix, B0, B1, P, I, List.append_assoc]
  · change (B0 ++ (B1 ++ (B2 ++ P))).take (3 * N + r) =
      quarterPrefix k 3 ++ ((deformedHalfList k).take r).map shiftControlPair
    have hidx : 3 * N + r = B0.length + (B1.length + (B2.length + r)) := by omega
    rw [hidx, take_add_length_append, take_add_length_append, take_add_length_append, htakeP]
    simp only [quarterPrefix, B0, B1, B2, P, I, List.append_assoc]

private def quarterTopBits : Fin 4 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 0)

private theorem quarterTopBits_injective : Function.Injective quarterTopBits := by
  intro c₁ c₂ h
  fin_cases c₁ <;> fin_cases c₂ <;> revert h <;> decide

private theorem quarterPrefix_top_parities (k : ℕ) (c : Fin 4) :
    ((quarterPrefix k c).count ⟨0, by omega⟩ % 2,
     (quarterPrefix k c).count ⟨1, by omega⟩ % 2) = quarterTopBits c := by
  have hz0 : ∀ L : List (Fin (2 * (k + 1))),
      (L.map shiftControlPair).count (⟨0, by omega⟩ : Fin (2 * (k + 2))) = 0 :=
    fun L ↦ count_lt_two_map_shift L (by simp)
  have hz1 : ∀ L : List (Fin (2 * (k + 1))),
      (L.map shiftControlPair).count (⟨1, by omega⟩ : Fin (2 * (k + 2))) = 0 :=
    fun L ↦ count_lt_two_map_shift L (by simp)
  have h10 : ([⟨1, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨0, by omega⟩ = 0 :=
    List.count_eq_zero.mpr (by simp)
  have h01 : ([⟨0, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨1, by omega⟩ = 0 :=
    List.count_eq_zero.mpr (by simp)
  have h00 : ([⟨0, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨0, by omega⟩ = 1 := by simp
  have h11 : ([⟨1, by omega⟩] : List (Fin (2 * (k + 2)))).count ⟨1, by omega⟩ = 1 := by simp
  fin_cases c
  · rfl
  · simp only [quarterPrefix, quarterTopBits, List.count_append, hz0, hz1, h10, h11]
  · simp only [quarterPrefix, quarterTopBits, List.count_append, hz0, hz1, h10, h01, h00, h11]
  · simp only [quarterPrefix, quarterTopBits, List.count_append, hz0, hz1, h10, h01, h00, h11]

private theorem deformedTakeParity_injective :
    ∀ k : ℕ, Function.Injective (fun i : Fin (2 ^ (2 * (k + 1))) ↦ deformedTakeParity k i.1)
  | 0 => by
    intro i₁ i₂ h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [deformedTakeParity]
  | k + 1 => by
    have ih := deformedTakeParity_injective k
    intro i₁ i₂ h
    dsimp only at h
    let N := 2 ^ (2 * (k + 1))
    have hNpos : 0 < N := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
    have hi₁_4N : i₁.1 < 4 * N := two_pow_two_mul_succ k ▸ i₁.isLt
    have hi₂_4N : i₂.1 < 4 * N := two_pow_two_mul_succ k ▸ i₂.isLt
    let c₁ : Fin 4 := ⟨i₁.1 / N, (Nat.div_lt_iff_lt_mul hNpos).mpr hi₁_4N⟩
    let c₂ : Fin 4 := ⟨i₂.1 / N, (Nat.div_lt_iff_lt_mul hNpos).mpr hi₂_4N⟩
    let r₁ : Fin N := ⟨i₁.1 % N, Nat.mod_lt _ hNpos⟩
    let r₂ : Fin N := ⟨i₂.1 % N, Nat.mod_lt _ hNpos⟩
    have hi₁ : i₁.1 = c₁.1 * N + r₁.1 := (Nat.div_add_mod' i₁.1 N).symm
    have hi₂ : i₂.1 = c₂.1 * N + r₂.1 := (Nat.div_add_mod' i₂.1 N).symm
    have htk₁ := deformedHalfList_succ_take_quarter k c₁ r₁.isLt
    have htk₂ := deformedHalfList_succ_take_quarter k c₂ r₂.isLt
    rw [← hi₁] at htk₁
    rw [← hi₂] at htk₂
    have htop : ∀ (idx : ℕ) (c : Fin 4) (r : ℕ),
        (deformedHalfList (k + 1)).take idx =
          quarterPrefix k c ++ ((quarterSublist k c).take r).map shiftControlPair →
        ((deformedTakeParity (k + 1) idx ⟨0, by omega⟩).1,
         (deformedTakeParity (k + 1) idx ⟨1, by omega⟩).1) =
          ((quarterPrefix k c).count ⟨0, by omega⟩ % 2,
           (quarterPrefix k c).count ⟨1, by omega⟩ % 2) := by
      intro idx c r htk
      have hz0 := count_lt_two_map_shift ((quarterSublist k c).take r)
        (q := ⟨0, by omega⟩) (by simp)
      have hz1 := count_lt_two_map_shift ((quarterSublist k c).take r)
        (q := ⟨1, by omega⟩) (by simp)
      simp only [deformedTakeParity, htk, List.count_append, hz0, hz1, add_zero]
    have hpair : quarterTopBits c₁ = quarterTopBits c₂ := by
      rw [← quarterPrefix_top_parities k c₁, ← quarterPrefix_top_parities k c₂,
        ← htop i₁.1 c₁ r₁.1 htk₁, ← htop i₂.1 c₂ r₂.1 htk₂, h]
    have hc : c₁ = c₂ := quarterTopBits_injective hpair
    rw [hc] at hi₁ htk₁
    have hsub : ∀ (c : Fin 4) (q : Fin (2 * (k + 1))),
        (deformedHalfList (k + 1)).take i₁.1 =
          quarterPrefix k c ++ ((quarterSublist k c).take r₁.1).map shiftControlPair →
        (deformedHalfList (k + 1)).take i₂.1 =
          quarterPrefix k c ++ ((quarterSublist k c).take r₂.1).map shiftControlPair →
        ((quarterSublist k c).take r₁.1).count q % 2 =
          ((quarterSublist k c).take r₂.1).count q % 2 := by
      intro c q ht1 ht2
      have hsq := congr_arg Fin.val (congr_fun h (shiftControlPair q))
      simp only [deformedTakeParity, ht1, ht2, List.count_append,
        count_shiftControlPair_map] at hsq
      omega
    have hsub' : ∀ q : Fin (2 * (k + 1)),
        ((quarterSublist k c₂).take r₁.1).count q % 2 =
          ((quarterSublist k c₂).take r₂.1).count q % 2 :=
      fun q ↦ hsub c₂ q htk₁ htk₂
    have hpar : ∀ c : Fin 4,
        (∀ q : Fin (2 * (k + 1)),
          ((quarterSublist k c).take r₁.1).count q % 2 =
            ((quarterSublist k c).take r₂.1).count q % 2) →
        deformedTakeParity k r₁.1 = deformedTakeParity k r₂.1 := by
      intro c hsc
      funext q
      apply Fin.ext
      dsimp only [deformedTakeParity]
      fin_cases c
      · exact hsc q
      · simpa only [quarterSublist, deformedInvHalfList_def, take_map_eq,
          count_map_flipControlPair, flipControlPair_flipControlPair] using hsc (flipControlPair q)
      · simpa only [quarterSublist, deformedInvHalfList_def, take_map_eq,
          count_map_flipControlPair, flipControlPair_flipControlPair] using hsc (flipControlPair q)
      · exact hsc q
    have hr : r₁.1 = r₂.1 := congr_arg Fin.val (ih (hpar c₂ hsub'))
    exact Fin.ext (by rw [hi₁, hi₂, hr])

private theorem prefixParity_deformedSeq_eq_takeParity (k : ℕ) :
    prefixParity (deformedSeq k) =
      fun i : Fin (2 ^ (2 * (k + 1))) ↦ deformedTakeParity k i.1 := by
  ext i q
  have hsum := sum_filter_lt_eq_take_count (deformedSeq k) q (Nat.le_of_lt i.isLt)
  rw [prefixParity_apply]
  dsimp only [deformedTakeParity]
  have hfilt : (∑ m ∈ Finset.univ.filter (· < i), if deformedSeq k m = q then 1 else 0) =
      ((List.ofFn (deformedSeq k)).take i.1).count q := hsum
  rw [hfilt, ofFn_deformedSeq, deformedList_def, List.take_append_of_le_length]
  rw [deformedHalfList_length]
  have hi : i.1 < 2 ^ (2 * (k + 1)) := i.isLt
  omega

private theorem bijective_of_injective_prefixParity {m : ℕ} {A : ControlSeq (m + 1)}
    (hinj : Function.Injective (prefixParity A)) :
    Function.Bijective (prefixParity A) := by
  have hbij : Function.Bijective ((bitsEquiv m) ∘ prefixParity A) :=
    Finite.injective_iff_bijective.mp ((bitsEquiv m).injective.comp hinj)
  exact ⟨hinj, fun ρ ↦ let ⟨i, hi⟩ := hbij.2 (bitsEquiv m ρ); ⟨i, (bitsEquiv m).injective hi⟩⟩

/-- For every $k \in \mathbb{N}$, the prefix parities of the deformed triangle sequence
`deformedSeq k` visit all $2^{2(k+1)}$ bit tuples in `Fin (2 * (k + 1)) → Fin 2` bijectively
(`parts/Chapter5.tex:1582-1623`, `fig:visual_proof_deform1`, `fig:n6example`). -/
theorem prefixParity_deformedSeq_bijective (k : ℕ) :
    Function.Bijective (prefixParity (deformedSeq k)) := by
  refine bijective_of_injective_prefixParity ?_
  rw [prefixParity_deformedSeq_eq_takeParity k]
  exact deformedTakeParity_injective k

/-- Nonsingularity of the sign matrix `rMatrix (2 * (k + 1) + 1) (deformedSeq k)` for every
$k \in \mathbb{N}$. -/
theorem isUnit_det_rMatrix_deformedSeq (k : ℕ) :
    IsUnit (rMatrix (2 * (k + 1) + 1) (deformedSeq k)).det :=
  (isUnit_det_rMatrix_iff_bijective (2 * (k + 1)) (deformedSeq k)).mpr
    (prefixParity_deformedSeq_bijective k)

/-- For every $k \in \mathbb{N}$ and gate $X$ satisfying `IsXMatrix X`, every diagonal unitary
operator $D_{2(k+1)+1}(\alpha)$ admits a valid non-degenerate recurrent decomposition along
`deformedSeq k` using the minimal count of $2^{2(k+1)}$ control operators
(`parts/Chapter5.tex:1582-1623`, `fig:n6example`). -/
theorem diagUnitary_eq_recurrent_deformedSeq (k : ℕ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) (α : Fin (2 ^ (2 * (k + 1) + 1)) → ℝ) :
    let p := (paramLinearEquiv (deformedSeq k) (prefixParity_deformedSeq_bijective k)).symm α
    diagUnitary (2 * (k + 1) + 1) α =
      qubitKronecker (diagUnitary (2 * (k + 1)) p.1) 1 *
        uTail (2 * (k + 1) + 1) X (deformedSeq k) p.2 :=
  diagUnitary_succ_eq_recurrent_of_valid hX (deformedSeq_isEvenControlSeq k)
    (prefixParity_deformedSeq_bijective k) α

/-- `deformedSeq 1` lies outside the entire control-wire row-permutation orbit of `pbtSeq 5`: in
`pbtSeq 5` control wire `3` occurs $8$ times, whereas every wire in `deformedSeq 1` occurs at most
$6$ times (`parts/Chapter5.tex:1585-1606`). -/
theorem deformedSeq_one_ne_permuteRows_pbtSeq (π : Equiv.Perm (Fin 4)) :
    deformedSeq 1 ≠ permuteRows (n := 5) π (pbtSeq 5 (by decide)) := by
  intro h
  let q3 : Fin 4 := ⟨3, by decide⟩
  have hcnt_def : (List.ofFn (deformedSeq 1)).count (π q3) ≤ 6 := by
    rw [ofFn_deformedSeq, deformedList_one]
    generalize π q3 = w
    fin_cases w <;> decide
  have hcnt_pbt :
      (List.ofFn (permuteRows (n := 5) π (pbtSeq 5 (by decide)))).count (π q3) = 8 := by
    rw [list_count_ofFn]
    simp only [permuteRows_apply, π.injective.eq_iff]
    rw [← list_count_ofFn (pbtSeq 5 (by decide)) q3, ofFn_pbtSeq, pbtList_def, List.count_append,
      pbtHalfList_count q3]
    decide
  rw [h, hcnt_pbt] at hcnt_def
  omega

/-- At $k = 1$ ($n = 5$ qubits, $4$ control rows, $16$ control operators), `deformedSeq 1` is
genuinely distinct from the Perfect Binary Tree sequence `pbtSeq 5`
(`parts/Chapter5.tex:1585-1606`, `fig:visual_proof_deform1`). -/
theorem deformedSeq_one_ne_pbtSeq :
    deformedSeq 1 ≠ pbtSeq 5 (by decide) :=
  deformedSeq_one_ne_permuteRows_pbtSeq (Equiv.refl (Fin 4))

/-- Unconditional non-vacuity witness instantiating `diagUnitary_eq_recurrent_deformedSeq` at
$k = 1$ ($n = 5$ qubits, $4$ control wires) with gate `pauliX`: `deformedSeq 1` differs from
`pbtSeq 5`, has an invertible sign matrix $r_5$, and decomposes `diagUnitary 5 α` for every phase
vector `α : Fin (2 ^ 5) → ℝ`. -/
theorem witness_deformedSeq_decomposition :
    deformedSeq 1 ≠ pbtSeq 5 (by decide) ∧
      IsUnit (rMatrix 5 (deformedSeq 1)).det ∧
      ∀ α : Fin (2 ^ 5) → ℝ,
        let p :=
          (paramLinearEquiv (deformedSeq 1) (prefixParity_deformedSeq_bijective 1)).symm α
        diagUnitary 5 α =
          qubitKronecker (diagUnitary 4 p.1) 1 * uTail 5 pauliX (deformedSeq 1) p.2 :=
  ⟨deformedSeq_one_ne_pbtSeq, isUnit_det_rMatrix_deformedSeq 1,
    fun α ↦ diagUnitary_eq_recurrent_deformedSeq 1 pauliX_isXMatrix α⟩

/-! ### Counterexample for the literal unshifted recurrence (`parts/Chapter5.tex:1618-1620`) -/

/-- Literal unshifted list for $A_4$ in `Fin 4` obtained by evaluating the displayed recurrence in
`parts/Chapter5.tex:1618-1620` at $n = 2$ from $a_2 = [1, 0, 1]$ and $\overline{a_2} = [0, 1, 0]$
without the $+ 2$ upward layer shift (`parts/Chapter5.tex:1602, 1612`). -/
def literalUnshiftedDeformedList1 : List (Fin 4) :=
  let a2 : List (Fin 4) := (deformedHalfList 0).map (Fin.castLE (by decide))
  let barA2 : List (Fin 4) := (deformedInvHalfList 0).map (Fin.castLE (by decide))
  a2 ++ [1] ++ barA2 ++ [0] ++ barA2 ++ [1] ++ a2 ++ [0]

/-- Control sequence $A_5 : \mathrm{Fin}\, 16 \to \mathrm{Fin}\, 4$ defined by
`literalUnshiftedDeformedList1` (`parts/Chapter5.tex:1618-1620`). -/
def literalUnshiftedDeformedSeq1 : ControlSeq 5 :=
  fun i ↦ literalUnshiftedDeformedList1.get (i.cast (by decide))

/-- Counterexample for the literal unshifted recurrence in `parts/Chapter5.tex:1618-1620` at
$n = 2$: although `literalUnshiftedDeformedSeq1` satisfies `IsEvenControlSeq`, none of its entries
equal `2` or `3` (1-based `3` or `4`, contrasting with `parts/Chapter5.tex:1605`), its
`prefixParity` map is not bijective, and its sign matrix has determinant zero. -/
theorem counterexample_unshifted_deformed_recurrence :
    IsEvenControlSeq literalUnshiftedDeformedSeq1 ∧
      (∀ q ∈ literalUnshiftedDeformedList1, q ≠ 2 ∧ q ≠ 3) ∧
      ¬ Function.Bijective (prefixParity literalUnshiftedDeformedSeq1) ∧
      (rMatrix 5 literalUnshiftedDeformedSeq1).det = 0 := by
  have heven : IsEvenControlSeq literalUnshiftedDeformedSeq1 :=
    (isEvenControlSeq_iff _).mpr fun q ↦ by fin_cases q <;> decide
  have hmem : ∀ q ∈ literalUnshiftedDeformedList1, q ≠ 2 ∧ q ≠ 3 := by decide
  have hcol : prefixParity literalUnshiftedDeformedSeq1 2 =
      prefixParity literalUnshiftedDeformedSeq1 4 := by
    funext q
    rw [prefixParity_apply, prefixParity_apply]
    fin_cases q <;> decide
  have hnotbij : ¬ Function.Bijective (prefixParity literalUnshiftedDeformedSeq1) := by
    intro hbij
    have heq := hbij.1 hcol
    exact absurd heq (by decide)
  have hdet : (rMatrix 5 literalUnshiftedDeformedSeq1).det = 0 := by
    refine Matrix.det_zero_of_column_eq (i := 2) (j := 4) (by decide) fun row ↦ ?_
    rw [rMatrix_succ_eq_r2TensorPow_submatrix]
    simp only [Matrix.submatrix_apply, id_eq, hcol]
  exact ⟨heven, hmem, hnotbij, hdet⟩

end Papers.arxiv_2510_11735
