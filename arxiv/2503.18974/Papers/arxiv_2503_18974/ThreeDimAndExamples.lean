module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Bhandari, "A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices",
arXiv:2503.18974 (v4, with extensions from the earlier v1 preprint),
https://arxiv.org/abs/2503.18974. Original paper copyright (c) 2025-2026 Swastik Bhandari,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2503_18974.Complexity

/-!
# Three-Dimensional Extension, Figure 1 Trace, and Edge Cases (`v1` Preprint Extensions)

This module formalizes extensions present in the earlier `v1` preprint (absent from
`arXiv:2503.18974v4`):
1. **Section 6.2 (`v1`, Three-Dimensional Matrix Analysis)**: the depth-continuous frequency matrix
   `depthFreqAt` (`depthFreqPrefix`, Eq. (2)), three-dimensional cubic submatrices
   `HasCubeOfOnesEndingAt` and `HasCubeOfOnes`, the geometric structure detection
   criterion `prop_geometric_structure_detection` (Proposition 1), dimensional reduction
   to 2D thresholded slices `thresholdSlice` and `dimensional_reduction_iff`
   (Remark 1), and explicit validation on the $3 \times 3 \times 3$ matrix
   `exampleFreqMatrix` and 3D tensor `exampleCubeTensor` (Example 1, Eqs. (3)–(4)).
2. **Figure 1 Execution Trace (`v1`)**: the concrete $5 \times 5$ binary matrix `fig1Matrix`, exact
   step-by-step state invariants after rows 0, 1, and 2 (`fig1Matrix_row0_trace`,
   `fig1Matrix_row1_trace`, `fig1Matrix_row2_trace`), and final side $3$ / area $9$
   agreement (`fig1Matrix_final`).
3. **Table II Edge Cases (`v1`)**: verified behavior and algorithm-vs-DP agreement across empty,
   all-zero (`edgeCase_allZeros`), all-one (`allOnesMatrix`, `edgeCase_allOnes`), single-row
   (`edgeCase_singleRow`), and single-column (`edgeCase_singleCol`) binary matrices.

## Main declarations (inside `Papers.arxiv_2503_18974.Matrix`)

- `depthFreqPrefix`, `depthFreqAt`, `le_depthFreqAt_iff`:
  Definition 1 (`v1`).
- `HasCubeOfOnesEndingAt`, `HasCubeOfOnes`, `HasNatSubsquareAtLeast`,
  `HasNatSubsquareAtLeastAny`, `hasNatSubsquareAtLeast_depthFreqAt_iff`,
  `prop_geometric_structure_detection`: Proposition 1 (`v1`).
- `thresholdSlice`, `dimensional_reduction_endingAt_iff`,
  `dimensional_reduction_iff`, `dimensional_reduction_freqSquareAlg_iff`: Remark 1
  (`v1`).
- `exampleFreqMatrix`, `exampleCubeTensor`, `depthFreqAt_exampleCubeTensor`,
  `exampleCubeTensor_has_cube_2x2x2`, `exampleCubeTensor_not_has_cube_3x3x3`:
  Example 1 (`v1`).
- `fig1Matrix`, `fig1Matrix_row0_trace`, `fig1Matrix_row1_trace`,
  `fig1Matrix_row2_trace`, `fig1Matrix_final`: Figure 1 trace (`v1`).
- `allOnesMatrix`, `edgeCase_empty`, `edgeCase_allZeros`,
  `edgeCase_allOnes`, `edgeCase_singleRow`, `edgeCase_singleCol`: Table II
  edge cases (`v1`).

## Source correspondence (earlier `v1` extensions)

- Section 6.2, Definition 1 / Eq. (2) (`v1`):
  `depthFreqPrefix`, `depthFreqAt`.
- Section 6.2, Proposition 1 (`v1`):
  `hasNatSubsquareAtLeast_depthFreqAt_iff`, `prop_geometric_structure_detection`.
- Section 6.2, Remark 1 (`v1`):
  `thresholdSlice`, `dimensional_reduction_endingAt_iff`,
  `dimensional_reduction_iff`, `dimensional_reduction_freqSquareAlg_iff`.
- Section 6.2, Example 1 / Eqs. (3)–(4) (`v1`):
  `exampleFreqMatrix`, `exampleCubeTensor`,
  `depthFreqAt_exampleCubeTensor`, `exampleCubeTensor_has_cube_2x2x2`.
- Figure 1 (`v1`):
  `fig1Matrix`, `fig1Matrix_row0_trace`, `fig1Matrix_row1_trace`,
  `fig1Matrix_row2_trace`, `fig1Matrix_final`.
- Table II (`v1`):
  `edgeCase_empty`, `edgeCase_allZeros`, `edgeCase_allOnes`,
  `edgeCase_singleRow`, `edgeCase_singleCol`.
-/

public section

namespace Papers.arxiv_2503_18974

namespace Matrix

section ThreeDimensionalAnalysis

/-- Depth-continuous frequency matrix prefix over layers $0, \dots, r - 1$ of a 3D binary matrix
$M \in \{\mathrm{false}, \mathrm{true}\}^{\ell \times m \times n}$. -/
@[expose] def depthFreqPrefix {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) :
    (r : ℕ) → r ≤ ℓ → Matrix (Fin m) (Fin n) ℕ
  | 0, _ => _root_.Matrix.of fun _ _ ↦ 0
  | r + 1, hr =>
    _root_.Matrix.of fun i j ↦
      if M ⟨r, hr⟩ i j then depthFreqPrefix M r (Nat.le_of_succ_le hr) i j + 1 else 0

/-- Base case of `Matrix.depthFreqPrefix` at depth prefix $0$. -/
@[simp, grind =]
lemma depthFreqPrefix_zero {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (h0 : 0 ≤ ℓ) (i : Fin m) (j : Fin n) :
    depthFreqPrefix M 0 h0 i j = 0 := rfl

/-- Step recurrence of `Matrix.depthFreqPrefix` at depth layer $r < \ell$. -/
@[simp, grind =]
lemma depthFreqPrefix_succ {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r + 1 ≤ ℓ) (i : Fin m) (j : Fin n) :
    depthFreqPrefix M (r + 1) hr i j =
      if M ⟨r, hr⟩ i j then depthFreqPrefix M r (Nat.le_of_succ_le hr) i j + 1 else 0 := rfl

/-- **Definition 1 (Depth-Continuous Frequency Transformation)**: frequency matrix $f_1^{(d)}$
at depth layer $d \in \mathrm{Fin}\,\ell$, recording consecutive `true` layers ending at $d$. -/
@[expose] def depthFreqAt {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (d : Fin ℓ) :
    Matrix (Fin m) (Fin n) ℕ :=
  depthFreqPrefix M (d.1 + 1) d.isLt

/-- Definitional equality for `Matrix.depthFreqAt`. -/
lemma depthFreqAt_def {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (d : Fin ℓ) :
    depthFreqAt M d = depthFreqPrefix M (d.1 + 1) d.isLt := rfl

/-- Initialization $f_1^{(0)}[i][j] = M[0][i][j]$ for Definition 1 when $0 < \ell$. -/
@[simp, grind =]
lemma depthFreqAt_zero {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (h0 : 0 < ℓ) (i : Fin m) (j : Fin n) :
    depthFreqAt M ⟨0, h0⟩ i j = if M ⟨0, h0⟩ i j then 1 else 0 := rfl

/-- Recursive update (Eq. (2)) for Definition 1 at depth $d + 1 < \ell$. -/
@[simp, grind =]
lemma depthFreqAt_succ {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    {d : ℕ} (hd : d + 1 < ℓ) (i : Fin m) (j : Fin n) :
    depthFreqAt M ⟨d + 1, hd⟩ i j =
      if M ⟨d + 1, hd⟩ i j then depthFreqAt M ⟨d, Nat.lt_of_succ_lt hd⟩ i j + 1 else 0 := rfl

/-- Upper bound `depthFreqPrefix M r hr i j ≤ r`. -/
theorem depthFreqPrefix_le {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ ℓ) (i : Fin m) (j : Fin n) :
    depthFreqPrefix M r hr i j ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [depthFreqPrefix_succ]
    split_ifs
    · exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hr))
    · exact Nat.zero_le _

/-- Upper bound `depthFreqAt M d i j ≤ d.1 + 1`. -/
theorem depthFreqAt_le {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (d : Fin ℓ) (i : Fin m) (j : Fin n) :
    depthFreqAt M d i j ≤ d.1 + 1 :=
  depthFreqPrefix_le M d.isLt i j

/-- Exact depth-continuity characterization of `Matrix.depthFreqPrefix`:
$k \le \mathrm{depthFreqPrefix}(M, r, i, j)$ iff $k \le r$ and the trailing $k$ layers ending before
depth $r$ all hold `true` at $(i, j)$. -/
theorem le_depthFreqPrefix_iff {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ ℓ) (i : Fin m) (j : Fin n) (k : ℕ) :
    k ≤ depthFreqPrefix M r hr i j ↔
      ∃ (_ : k ≤ r), ∀ dd : Fin k, M ⟨r - k + dd.1, by omega⟩ i j = true := by
  have hCol : ∀ (r' : ℕ) (hr' : r' ≤ ℓ),
      colConsecOnes (_root_.Matrix.of fun (d' : Fin ℓ) (_ : Fin 1) ↦ M d' i j) r' hr' 0 =
        depthFreqPrefix M r' hr' i j := by
    intro r'
    induction r' with
    | zero => intro _; rfl
    | succ r' ih =>
      intro hr'
      rw [colConsecOnes_succ, depthFreqPrefix_succ, _root_.Matrix.of_apply,
        ih (Nat.le_of_succ_le hr')]
  have hEq := le_colConsecOnes_iff
    (_root_.Matrix.of fun (d' : Fin ℓ) (_ : Fin 1) ↦ M d' i j) hr 0 k
  simpa [hCol r hr] using hEq

/-- Exact depth-continuity characterization of `Matrix.depthFreqAt`: $k \le f_1^{(d)}[i][j]$ iff
$k \le d + 1$ and the $k$ consecutive depth layers terminating at $d$ are `true` at $(i, j)$. -/
theorem le_depthFreqAt_iff {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ) :
    k ≤ depthFreqAt M d i j ↔
      ∃ (_ : k ≤ d.1 + 1), ∀ dd : Fin k, M ⟨d.1 + 1 - k + dd.1, by omega⟩ i j = true :=
  le_depthFreqPrefix_iff M d.isLt i j k

/-- Predicate asserting that 3D binary matrix $M \in \{\mathrm{false}, \mathrm{true}\}^{\ell \times
m \times n}$ contains a contiguous $k \times k \times k$ subcube of `true` entries terminating at
$(d, i, j)$. -/
@[expose] def HasCubeOfOnesEndingAt {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ) : Prop :=
  ∃ (hd : k ≤ d.1 + 1) (hh : k ≤ i.1 + 1) (hw : k ≤ j.1 + 1),
    ∀ (dd dr dc : Fin k),
      M ⟨d.1 + 1 - k + dd.1, by omega⟩ ⟨i.1 + 1 - k + dr.1, by omega⟩
        ⟨j.1 + 1 - k + dc.1, by omega⟩ = true

/-- Definitional equality for `Matrix.HasCubeOfOnesEndingAt`. -/
lemma hasCubeOfOnesEndingAt_def {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ) :
    HasCubeOfOnesEndingAt M d i j k =
      (∃ (hd : k ≤ d.1 + 1) (hh : k ≤ i.1 + 1) (hw : k ≤ j.1 + 1),
        ∀ (dd dr dc : Fin k),
          M ⟨d.1 + 1 - k + dd.1, by omega⟩ ⟨i.1 + 1 - k + dr.1, by omega⟩
            ⟨j.1 + 1 - k + dc.1, by omega⟩ = true) := rfl

instance instDecidableHasCubeOfOnesEndingAt {ℓ m n : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ) :
    Decidable (HasCubeOfOnesEndingAt M d i j k) :=
  if hd : k ≤ d.1 + 1 then
    if hh : k ≤ i.1 + 1 then
      if hw : k ≤ j.1 + 1 then
        decidable_of_iff
          (∀ (dd dr dc : Fin k),
            M ⟨d.1 + 1 - k + dd.1, by omega⟩ ⟨i.1 + 1 - k + dr.1, by omega⟩
              ⟨j.1 + 1 - k + dc.1, by omega⟩ = true)
          ⟨fun hM ↦ ⟨hd, hh, hw, hM⟩, fun ⟨_, _, _, hM⟩ ↦ hM⟩
      else isFalse fun ⟨_, _, hw', _⟩ ↦ hw hw'
    else isFalse fun ⟨_, hh', _, _⟩ ↦ hh hh'
  else isFalse fun ⟨hd', _, _, _⟩ ↦ hd hd'

/-- A $0 \times 0 \times 0$ subcube ending at $(d, i, j)$ holds vacuously. -/
@[simp]
lemma hasCubeOfOnesEndingAt_zero {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (d : Fin ℓ) (i : Fin m) (j : Fin n) :
    HasCubeOfOnesEndingAt M d i j 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun dd ↦ dd.elim0⟩

/-- Predicate asserting that 3D binary matrix $M \in \{\mathrm{false}, \mathrm{true}\}^{\ell \times
m \times n}$ contains some contiguous $k \times k \times k$ subcube of `true` entries. -/
@[expose] def HasCubeOfOnes {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (k : ℕ) : Prop :=
  ∃ (d₀ : Fin (ℓ + 1 - k)) (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
    ∀ (dd dr dc : Fin k),
      M ⟨d₀.1 + dd.1, by omega⟩ ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true

/-- Definitional equality for `Matrix.HasCubeOfOnes`. -/
lemma hasCubeOfOnes_def {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    HasCubeOfOnes M k =
      (∃ (d₀ : Fin (ℓ + 1 - k)) (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
        ∀ (dd dr dc : Fin k),
          M ⟨d₀.1 + dd.1, by omega⟩ ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true) :=
  rfl

instance instDecidableHasCubeOfOnes {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool)
    (k : ℕ) : Decidable (HasCubeOfOnes M k) :=
  inferInstanceAs <| Decidable
    (∃ (d₀ : Fin (ℓ + 1 - k)) (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
      ∀ (dd dr dc : Fin k),
        M ⟨d₀.1 + dd.1, by omega⟩ ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true)

/-- Every 3D binary matrix contains a $0 \times 0 \times 0$ subcube. -/
@[simp]
lemma hasCubeOfOnes_zero {ℓ m n : ℕ} (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) :
    HasCubeOfOnes M 0 :=
  ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, fun dd ↦ dd.elim0⟩

/-- Equivalence between containing a positive-side $k \times k \times k$ subcube and having some
terminal corner $(d, i, j)$ satisfying `Matrix.HasCubeOfOnesEndingAt`. -/
theorem hasCubeOfOnes_iff_exists_endingAt {ℓ m n k : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (hk : 0 < k) :
    HasCubeOfOnes M k ↔
      ∃ (d : Fin ℓ) (i : Fin m) (j : Fin n), HasCubeOfOnesEndingAt M d i j k := by
  constructor
  · rintro ⟨d₀, r₀, c₀, hM⟩
    refine ⟨⟨d₀.1 + k - 1, by omega⟩, ⟨r₀.1 + k - 1, by omega⟩, ⟨c₀.1 + k - 1, by omega⟩,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, fun dd dr dc ↦ ?_⟩
    convert hM dd dr dc using 2 <;> exact Fin.ext (by dsimp; omega)
  · rintro ⟨d, i, j, hd, hh, hw, hM⟩
    refine ⟨⟨d.1 + 1 - k, by omega⟩, ⟨i.1 + 1 - k, by omega⟩, ⟨j.1 + 1 - k, by omega⟩,
      fun dd dr dc ↦ ?_⟩
    exact hM dd dr dc

/-- Predicate asserting that integer matrix $F \in \mathbb{N}^{m \times n}$ contains a contiguous
$k \times k$ submatrix ending at $(i, j)$ whose entries are all $\ge k$. -/
@[expose] def HasNatSubsquareAtLeast {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) (k : ℕ) : Prop :=
  ∃ (_ : k ≤ i.1 + 1) (_ : k ≤ j.1 + 1),
    ∀ (dr dc : Fin k),
      k ≤ F ⟨i.1 + 1 - k + dr.1, by omega⟩ ⟨j.1 + 1 - k + dc.1, by omega⟩

/-- Definitional equality for `Matrix.HasNatSubsquareAtLeast`. -/
lemma hasNatSubsquareAtLeast_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) (k : ℕ) :
    HasNatSubsquareAtLeast F i j k =
      (∃ (_ : k ≤ i.1 + 1) (_ : k ≤ j.1 + 1),
        ∀ (dr dc : Fin k),
          k ≤ F ⟨i.1 + 1 - k + dr.1, by omega⟩ ⟨j.1 + 1 - k + dc.1, by omega⟩) := rfl

instance instDecidableHasNatSubsquareAtLeast {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) (k : ℕ) : Decidable (HasNatSubsquareAtLeast F i j k) :=
  if hh : k ≤ i.1 + 1 then
    if hw : k ≤ j.1 + 1 then
      decidable_of_iff
        (∀ (dr dc : Fin k),
          k ≤ F ⟨i.1 + 1 - k + dr.1, by omega⟩ ⟨j.1 + 1 - k + dc.1, by omega⟩)
        ⟨fun hF ↦ ⟨hh, hw, hF⟩, fun ⟨_, _, hF⟩ ↦ hF⟩
    else isFalse fun ⟨_, hw', _⟩ ↦ hw hw'
  else isFalse fun ⟨hh', _, _⟩ ↦ hh hh'

/-- Unanchored predicate asserting that integer matrix $F \in \mathbb{N}^{m \times n}$ contains
some contiguous $k \times k$ submatrix with all entries $\ge k$. -/
@[expose] def HasNatSubsquareAtLeastAny {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) : Prop :=
  ∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
    ∀ (dr dc : Fin k), k ≤ F ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩

/-- Definitional equality for `Matrix.HasNatSubsquareAtLeastAny`. -/
lemma hasNatSubsquareAtLeastAny_def {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) :
    HasNatSubsquareAtLeastAny F k =
      (∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
        ∀ (dr dc : Fin k), k ≤ F ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩) := rfl

instance instDecidableHasNatSubsquareAtLeastAny {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ)
    (k : ℕ) : Decidable (HasNatSubsquareAtLeastAny F k) :=
  inferInstanceAs <| Decidable
    (∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
      ∀ (dr dc : Fin k), k ≤ F ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩)

/-- Corner-based vs. unanchored characterization of `Matrix.HasNatSubsquareAtLeastAny` for
$0 < k$. -/
theorem hasNatSubsquareAtLeastAny_iff_exists_endingAt {m n k : ℕ}
    (F : Matrix (Fin m) (Fin n) ℕ) (hk : 0 < k) :
    HasNatSubsquareAtLeastAny F k ↔ ∃ (i : Fin m) (j : Fin n), HasNatSubsquareAtLeast F i j k := by
  constructor
  · rintro ⟨r₀, c₀, hF⟩
    refine ⟨⟨r₀.1 + k - 1, by omega⟩, ⟨c₀.1 + k - 1, by omega⟩,
      by dsimp; omega, by dsimp; omega, fun dr dc ↦ ?_⟩
    convert hF dr dc using 2 <;> exact Fin.ext (by dsimp; omega)
  · rintro ⟨i, j, hh, hw, hF⟩
    exact ⟨⟨i.1 + 1 - k, by omega⟩, ⟨j.1 + 1 - k, by omega⟩, fun dr dc ↦ hF dr dc⟩

/-- Exact equivalence for **Proposition 1**: a $k \times k$ submatrix in `depthFreqAt M d`
ending at $(i, j)$ has all entries $\ge k$ iff $M$ contains a contiguous $k \times k \times k$
subcube of `true` entries terminating at $(d, i, j)$. -/
theorem hasNatSubsquareAtLeast_depthFreqAt_iff {ℓ m n : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ) :
    HasNatSubsquareAtLeast (depthFreqAt M d) i j k ↔ HasCubeOfOnesEndingAt M d i j k := by
  cases k with
  | zero =>
    exact ⟨fun _ ↦ hasCubeOfOnesEndingAt_zero M d i j,
      fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _, fun dr ↦ dr.elim0⟩⟩
  | succ k' =>
    constructor
    · rintro ⟨hh, hw, hF⟩
      have h0 := (le_depthFreqAt_iff M d _ _ (k' + 1)).mp
        (hF ⟨0, Nat.zero_lt_succ k'⟩ ⟨0, Nat.zero_lt_succ k'⟩)
      refine ⟨h0.1, hh, hw, fun dd dr dc ↦ ?_⟩
      exact ((le_depthFreqAt_iff M d _ _ (k' + 1)).mp (hF dr dc)).2 dd
    · rintro ⟨hd, hh, hw, hM⟩
      refine ⟨hh, hw, fun dr dc ↦ ?_⟩
      exact (le_depthFreqAt_iff M d _ _ (k' + 1)).mpr ⟨hd, fun dd ↦ hM dd dr dc⟩

/-- **Proposition 1 (Geometric Structure Detection Criterion)**: at depth $d$, any $k \times k$
submatrix in $f_1^{(d)}$ ending at $(i, j)$ with all entries $\ge k$ confirms a $k \times k \times
k$ subcube of `true` entries terminating at $(d, i, j)$. -/
theorem prop_geometric_structure_detection {ℓ m n : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ)
    (hSub : HasNatSubsquareAtLeast (depthFreqAt M d) i j k) :
    HasCubeOfOnesEndingAt M d i j k :=
  (hasNatSubsquareAtLeast_depthFreqAt_iff M d i j k).mp hSub

/-- Global unanchored equivalence for **Proposition 1** ($0 < k$): $M$ has a $k \times k \times k$
subcube of ones iff some depth layer $d \in \mathrm{Fin}\,\ell$ has a $k \times k$ submatrix in
`depthFreqAt M d` with all entries $\ge k$. -/
theorem hasCubeOfOnes_iff_exists_depthFreqAt {ℓ m n k : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (hk : 0 < k) :
    HasCubeOfOnes M k ↔ ∃ d : Fin ℓ, HasNatSubsquareAtLeastAny (depthFreqAt M d) k := by
  rw [hasCubeOfOnes_iff_exists_endingAt M hk]
  constructor
  · rintro ⟨d, i, j, hCube⟩
    refine ⟨d, (hasNatSubsquareAtLeastAny_iff_exists_endingAt (depthFreqAt M d) hk).mpr ?_⟩
    exact ⟨i, j, (hasNatSubsquareAtLeast_depthFreqAt_iff M d i j k).mpr hCube⟩
  · rintro ⟨d, hAny⟩
    obtain ⟨i, j, hSub⟩ :=
      (hasNatSubsquareAtLeastAny_iff_exists_endingAt (depthFreqAt M d) hk).mp hAny
    exact ⟨d, i, j, prop_geometric_structure_detection M d i j k hSub⟩

/-- Binary thresholding of an integer frequency matrix $F \in \mathbb{N}^{m \times n}$ at level
$k$: entry $(i, j)$ is `true` iff $k \le F_{i, j}$. -/
@[expose] def thresholdSlice {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) :
    Matrix (Fin m) (Fin n) Bool :=
  _root_.Matrix.of fun i j ↦ decide (k ≤ F i j)

@[simp, grind =]
lemma thresholdSlice_apply {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ) (k : ℕ)
    (i : Fin m) (j : Fin n) :
    thresholdSlice F k i j = decide (k ≤ F i j) := rfl

/-- Exact equivalence between 2D `HasSquareEndingAt` on `thresholdSlice F k` and
`HasNatSubsquareAtLeast F i j k`. -/
theorem hasSquareEndingAt_thresholdSlice_iff {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) (k : ℕ) :
    HasSquareEndingAt (thresholdSlice F k) i j k ↔ HasNatSubsquareAtLeast F i j k := by
  simp [hasSquareEndingAt_def, hasRectOfOnesEndingAt_def, hasNatSubsquareAtLeast_def]

/-- Exact equivalence between 2D `HasSquareOfOnes` on `thresholdSlice F k` and
`HasNatSubsquareAtLeastAny F k`. -/
theorem hasSquareOfOnes_thresholdSlice_iff {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℕ) (k : ℕ) :
    HasSquareOfOnes (thresholdSlice F k) k ↔ HasNatSubsquareAtLeastAny F k := by
  simp [hasSquareOfOnes_def, hasNatSubsquareAtLeastAny_def]

/-- **Remark 1 (Dimensional Reduction — Fixed Depth Corner)**: detecting a $k \times k \times k$
cube ending at $(d, i, j)$ reduces to detecting a 2D $k \times k$ square of ones ending at
$(i, j)$ in the binary threshold matrix `thresholdSlice (depthFreqAt M d) k`. -/
theorem dimensional_reduction_endingAt_iff {ℓ m n : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (d : Fin ℓ) (i : Fin m) (j : Fin n) (k : ℕ) :
    HasSquareEndingAt (thresholdSlice (depthFreqAt M d) k) i j k ↔
      HasCubeOfOnesEndingAt M d i j k :=
  (hasSquareEndingAt_thresholdSlice_iff (depthFreqAt M d) i j k).trans
    (hasNatSubsquareAtLeast_depthFreqAt_iff M d i j k)

/-- **Remark 1 (Dimensional Reduction via Algorithm 1 Side Length)**: for every $0 < k$, $M$
contains a $k \times k \times k$ cube of ones iff some depth layer $d \in \mathrm{Fin}\,\ell$
yields `maximalSquareSideAlg (thresholdSlice (depthFreqAt M d) k) ≥ k`. -/
theorem dimensional_reduction_iff {ℓ m n k : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (hk : 0 < k) :
    HasCubeOfOnes M k ↔
      ∃ d : Fin ℓ, k ≤ maximalSquareSideAlg (thresholdSlice (depthFreqAt M d) k) := by
  rw [hasCubeOfOnes_iff_exists_depthFreqAt M hk]
  constructor
  · rintro ⟨d, hAny⟩
    refine ⟨d, ?_⟩
    rw [maximalSquareSideAlg_eq_maxSquareSide, le_maxSquareSide_iff,
      hasSquareOfOnes_thresholdSlice_iff]
    exact hAny
  · rintro ⟨d, hAlg⟩
    refine ⟨d, ?_⟩
    rw [maximalSquareSideAlg_eq_maxSquareSide, le_maxSquareSide_iff,
      hasSquareOfOnes_thresholdSlice_iff] at hAlg
    exact hAlg

private lemma le_iff_sq_le_sq {a b : ℕ} : a ≤ b ↔ a * a ≤ b * b := by
  constructor
  · intro hab
    exact Nat.mul_le_mul hab hab
  · intro hsq
    by_contra hlt
    have hgt : b < a := Nat.lt_of_not_ge hlt
    have hpos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le b) hgt
    have h1 : b * b ≤ b * a := Nat.mul_le_mul_left b (Nat.le_of_lt hgt)
    have h2 : b * a < a * a := Nat.mul_lt_mul_of_pos_right hgt hpos
    omega

/-- **Remark 1 (Dimensional Reduction via Oracle Algorithm 1 Area)**: for every $0 < k$, $M$
contains a $k \times k \times k$ cube of ones iff the oracle algorithm `Matrix.freqSquareAlg`
returns area at least $k^2$ on `thresholdSlice (depthFreqAt M d) k` for some depth layer $d$. -/
theorem dimensional_reduction_freqSquareAlg_iff {ℓ m n k : ℕ}
    (M : Fin ℓ → Matrix (Fin m) (Fin n) Bool) (hk : 0 < k) :
    HasCubeOfOnes M k ↔
      ∃ d : Fin ℓ,
        k * k ≤ (freqSquareAlg m n).run (matrixOracle (thresholdSlice (depthFreqAt M d) k)) := by
  rw [dimensional_reduction_iff M hk]
  constructor
  · rintro ⟨d, hle⟩
    refine ⟨d, ?_⟩
    rw [run_freqSquareAlg, maximalSquareAreaAlg_def]
    exact le_iff_sq_le_sq.mp hle
  · rintro ⟨d, hle⟩
    refine ⟨d, ?_⟩
    rw [run_freqSquareAlg, maximalSquareAreaAlg_def] at hle
    exact le_iff_sq_le_sq.mpr hle

/-- **Example 1**: concrete $3 \times 3$ depth-frequency matrix (Eq. (3)). -/
@[expose] def exampleFreqMatrix : Matrix (Fin 3) (Fin 3) ℕ :=
  _root_.Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 3
    | 0, 1 => 3
    | 0, 2 => 1
    | 1, 0 => 2
    | 1, 1 => 3
    | 1, 2 => 1
    | 2, 0 => 3
    | 2, 1 => 2
    | _, _ => 0

/-- **Example 1**: concrete $3 \times 3 \times 3$ binary 3D tensor realizing
`Matrix.exampleFreqMatrix` at depth layer $d = 2$. -/
@[expose] def exampleCubeTensor : Fin 3 → Matrix (Fin 3) (Fin 3) Bool :=
  fun d ↦ _root_.Matrix.of fun i j ↦
    match d.1, i.1, j.1 with
    | 0, 0, 0 => true
    | 0, 0, 1 => true
    | 0, 1, 1 => true
    | 0, 2, 0 => true
    | 1, 0, 0 => true
    | 1, 0, 1 => true
    | 1, 1, 0 => true
    | 1, 1, 1 => true
    | 1, 2, 0 => true
    | 1, 2, 1 => true
    | 2, 0, 0 => true
    | 2, 0, 1 => true
    | 2, 0, 2 => true
    | 2, 1, 0 => true
    | 2, 1, 1 => true
    | 2, 1, 2 => true
    | 2, 2, 0 => true
    | 2, 2, 1 => true
    | _, _, _ => false

/-- At depth $d = 2$, `depthFreqAt exampleCubeTensor` reproduces Eq. (3) (`exampleFreqMatrix`). -/
theorem depthFreqAt_exampleCubeTensor :
    depthFreqAt exampleCubeTensor 2 = exampleFreqMatrix := by
  decide

/-- The top-left $2 \times 2$ submatrix of `exampleFreqMatrix` (Eq. (4), spanning rows 0–1 and
columns 0–1) has all entries $\ge 2$. -/
theorem exampleFreqMatrix_subsquare_2x2 :
    HasNatSubsquareAtLeast exampleFreqMatrix 1 1 2 := by
  decide

/-- **Example 1**: applying Proposition 1 confirms a $2 \times 2 \times 2$ cube of `true` entries
in `exampleCubeTensor` terminating at $(2, 1, 1)$. -/
theorem exampleCubeTensor_has_cube_2x2x2 :
    HasCubeOfOnesEndingAt exampleCubeTensor 2 1 1 2 :=
  prop_geometric_structure_detection exampleCubeTensor 2 1 1 2
    (by simpa [depthFreqAt_exampleCubeTensor] using exampleFreqMatrix_subsquare_2x2)

/-- `exampleCubeTensor` contains no $3 \times 3 \times 3$ cube of ones. -/
theorem exampleCubeTensor_not_has_cube_3x3x3 :
    ¬ HasCubeOfOnes exampleCubeTensor 3 := by
  decide

/-- Remark 1 witness for `exampleCubeTensor`: the 2D single-pass frequency algorithm finds side
length at least $2$ on the depth-2 slice thresholded at $2$. -/
theorem exampleCubeTensor_dimensional_reduction_2 :
    2 ≤ maximalSquareSideAlg (thresholdSlice (depthFreqAt exampleCubeTensor 2) 2) := by
  decide

end ThreeDimensionalAnalysis

section Figure1AndEdgeCases

/-- The $5 \times 5$ binary matrix depicted in Figure 1
(`algorithm_visualization_corrected.png`). -/
@[expose]
def fig1Matrix : Matrix (Fin 5) (Fin 5) Bool :=
  _root_.Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => false
    | 1, 1 => false
    | 3, 1 => false
    | 3, 4 => false
    | 4, 3 => false
    | 4, 4 => false
    | _, _ => true

/-- **Figure 1 (Step 2, After Row 0)**: `freq = [1, 0, 1, 1, 1]`, `foundMaxWidth = 1`,
`checkMaxSideLength = 2`, and `counter = 0`. -/
theorem fig1Matrix_row0_trace :
    (∀ j : Fin 5,
      (runRowsPrefix fig1Matrix 1 (by omega)).freq j =
        match j.1 with | 0 => 1 | 1 => 0 | _ => 1) ∧
    (runRowsPrefix fig1Matrix 1 (by omega)).foundMaxWidth = 1 ∧
    (runRowsPrefix fig1Matrix 1 (by omega)).checkMaxSideLength = 2 ∧
    (runRowsPrefix fig1Matrix 1 (by omega)).counter = 0 := by
  decide

/-- **Figure 1 (Step 3, After Row 1)**: `freq = [2, 0, 2, 2, 2]`, `foundMaxWidth = 2`,
`checkMaxSideLength = 3`, and `counter = 0`. -/
theorem fig1Matrix_row1_trace :
    (∀ j : Fin 5,
      (runRowsPrefix fig1Matrix 2 (by omega)).freq j =
        match j.1 with | 0 => 2 | 1 => 0 | _ => 2) ∧
    (runRowsPrefix fig1Matrix 2 (by omega)).foundMaxWidth = 2 ∧
    (runRowsPrefix fig1Matrix 2 (by omega)).checkMaxSideLength = 3 ∧
    (runRowsPrefix fig1Matrix 2 (by omega)).counter = 0 := by
  decide

/-- **Figure 1 (Step 4, After Row 2)**: `freq = [3, 1, 3, 3, 3]`, `foundMaxWidth = 3`,
`checkMaxSideLength = 4`, and `counter = 0`. -/
theorem fig1Matrix_row2_trace :
    (∀ j : Fin 5,
      (runRowsPrefix fig1Matrix 3 (by omega)).freq j =
        match j.1 with | 0 => 3 | 1 => 1 | _ => 3) ∧
    (runRowsPrefix fig1Matrix 3 (by omega)).foundMaxWidth = 3 ∧
    (runRowsPrefix fig1Matrix 3 (by omega)).checkMaxSideLength = 4 ∧
    (runRowsPrefix fig1Matrix 3 (by omega)).counter = 0 := by
  decide

/-- **Figure 1 (Final Result)**: maximal $3 \times 3$ square (area $9$) ending at $(2, 4)$,
verified jointly across `maximalSquareSideAlg`, `maximalSquareAreaAlg`, `maxSquareSide`,
`maxSquareArea`, `stdDPMaxArea`, and `freqSquareAlg`. -/
theorem fig1Matrix_final :
    HasSquareEndingAt fig1Matrix 2 4 3 ∧
    maximalSquareSideAlg fig1Matrix = 3 ∧
    maximalSquareAreaAlg fig1Matrix = 9 ∧
    maxSquareSide fig1Matrix = 3 ∧
    maxSquareArea fig1Matrix = 9 ∧
    stdDPMaxArea fig1Matrix = 9 ∧
    (freqSquareAlg 5 5).run (matrixOracle fig1Matrix) = 9 := by
  have hSq : HasSquareEndingAt fig1Matrix 2 4 3 := by decide
  have hSideAlg : maximalSquareSideAlg fig1Matrix = 3 := by decide
  have hAreaAlg : maximalSquareAreaAlg fig1Matrix = 9 := by
    rw [maximalSquareAreaAlg_def, hSideAlg]
  have hSide : maxSquareSide fig1Matrix = 3 := by
    rw [← maximalSquareSideAlg_eq_maxSquareSide, hSideAlg]
  have hArea : maxSquareArea fig1Matrix = 9 := by
    rw [← maximalSquareAreaAlg_eq_maxSquareArea, hAreaAlg]
  have hDP : stdDPMaxArea fig1Matrix = 9 := by
    rw [← maximalSquareAreaAlg_eq_stdDPMaxArea, hAreaAlg]
  have hAlg : (freqSquareAlg 5 5).run (matrixOracle fig1Matrix) = 9 := by
    rw [run_freqSquareAlg, hAreaAlg]
  exact ⟨hSq, hSideAlg, hAreaAlg, hSide, hArea, hDP, hAlg⟩

/-- Binary matrix with all entries `true` (all-ones matrix). -/
@[expose]
def allOnesMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) Bool :=
  _root_.Matrix.of fun _ _ ↦ true

@[simp, grind =]
lemma allOnesMatrix_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    allOnesMatrix m n i j = true := rfl

/-- **Table II Edge Case (Empty)**: when $m = 0$ or $n = 0$, both `maximalSquareAreaAlg` and
`freqSquareAlg` return `0` in `m + n + 4` initialization/outer-loop steps and `0` queries. -/
theorem edgeCase_empty {m n : ℕ} (h0 : m = 0 ∨ n = 0) (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareAreaAlg M = 0 ∧
    maxSquareArea M = 0 ∧
    (freqSquareAlg m n).run (matrixOracle M) = 0 ∧
    (freqSquareAlg m n).steps (matrixOracle M) = m + n + 4 ∧
    (freqSquareAlg m n).queries (matrixOracle M) = 0 := by
  have hSide : maxSquareSide M = 0 := by
    have hmin := maxSquareSide_le_min M
    rcases h0 with rfl | rfl
    · exact Nat.eq_zero_of_le_zero (hmin.trans (Nat.min_le_left _ _))
    · exact Nat.eq_zero_of_le_zero (hmin.trans (Nat.min_le_right _ _))
  have hArea : maxSquareArea M = 0 := by simp [maxSquareArea_def, hSide]
  have hAreaAlg : maximalSquareAreaAlg M = 0 := by
    rw [maximalSquareAreaAlg_eq_maxSquareArea, hArea]
  have hRun : (freqSquareAlg m n).run (matrixOracle M) = 0 := by
    rw [run_freqSquareAlg, hAreaAlg]
  have hSteps : (freqSquareAlg m n).steps (matrixOracle M) = m + n + 4 := by
    rw [freqSquareAlg_def, _root_.QueryComplexity.OracleAlg.steps_addCost,
      _root_.QueryComplexity.OracleAlg.steps_mapWithCost]
    rcases h0 with rfl | rfl
    · simp [_root_.QueryComplexity.OracleAlg.foldFin_zero]
    · have hsum : (_root_.QueryComplexity.OracleAlg.foldFin m (freqSquareRowAlg m 0)
          (initFreqSquareState 0)).steps (matrixOracle M) = m := by
        rw [_root_.QueryComplexity.OracleAlg.steps_foldFin_eq_sum]
        simp [steps_freqSquareRowAlg_zero]
      rw [hsum]
      omega
  have hQueries : (freqSquareAlg m n).queries (matrixOracle M) = 0 := by
    rw [queries_freqSquareAlg]
    rcases h0 with rfl | rfl <;> simp
  exact ⟨hAreaAlg, hArea, hRun, hSteps, hQueries⟩

/-- **Table II Edge Case (All 0s)**: both `maximalSquareAreaAlg` and `stdDPMaxArea` return `0`. -/
theorem edgeCase_allZeros (m n : ℕ) :
    maximalSquareAreaAlg (allZeroMatrix m n) = 0 ∧
    stdDPMaxArea (allZeroMatrix m n) = 0 ∧
    maximalSquareAreaAlg (allZeroMatrix m n) = stdDPMaxArea (allZeroMatrix m n) := by
  have hArea : maxSquareArea (allZeroMatrix m n) = 0 := maxSquareArea_allZeroMatrix m n
  refine ⟨?_, ?_, ?_⟩
  · rw [maximalSquareAreaAlg_eq_maxSquareArea, hArea]
  · rw [stdDPMaxArea_eq_maxSquareArea, hArea]
  · exact maximalSquareAreaAlg_eq_stdDPMaxArea _

/-- Maximal square side length of `Matrix.allOnesMatrix m n` equals $\min(m, n)$. -/
theorem maxSquareSide_allOnesMatrix (m n : ℕ) :
    maxSquareSide (allOnesMatrix m n) = min m n := by
  apply le_antisymm (maxSquareSide_le_min _)
  rw [le_maxSquareSide_iff, hasSquareOfOnes_iff_nat]
  exact ⟨0, 0, by omega, by omega, fun _ _ _ _ ↦ rfl⟩

/-- **Table II Edge Case (All 1s)**: both `maximalSquareAreaAlg` and `stdDPMaxArea` return
$\min(m, n)^2$. -/
theorem edgeCase_allOnes (m n : ℕ) :
    maximalSquareAreaAlg (allOnesMatrix m n) = min m n * min m n ∧
    stdDPMaxArea (allOnesMatrix m n) = min m n * min m n ∧
    maximalSquareAreaAlg (allOnesMatrix m n) = stdDPMaxArea (allOnesMatrix m n) := by
  have hArea : maxSquareArea (allOnesMatrix m n) = min m n * min m n := by
    rw [maxSquareArea_def, maxSquareSide_allOnesMatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [maximalSquareAreaAlg_eq_maxSquareArea, hArea]
  · rw [stdDPMaxArea_eq_maxSquareArea, hArea]
  · exact maximalSquareAreaAlg_eq_stdDPMaxArea _

/-- Every $1 \times n$ binary matrix has maximal square side length at most $1$. -/
theorem maxSquareSide_singleRow_le {n : ℕ} (M : Matrix (Fin 1) (Fin n) Bool) :
    maxSquareSide M ≤ 1 :=
  (maxSquareSide_le_min M).trans (Nat.min_le_left 1 n)

/-- Every $m \times 1$ binary matrix has maximal square side length at most $1$. -/
theorem maxSquareSide_singleCol_le {m : ℕ} (M : Matrix (Fin m) (Fin 1) Bool) :
    maxSquareSide M ≤ 1 :=
  (maxSquareSide_le_min M).trans (Nat.min_le_right m 1)

/-- **Table II Edge Case (Single Row)**: on a $1 \times n$ binary matrix, `maximalSquareAreaAlg M`
and `stdDPMaxArea M` both equal `1` if any cell is `true` and `0` otherwise. -/
theorem edgeCase_singleRow {n : ℕ} (M : Matrix (Fin 1) (Fin n) Bool) :
    maximalSquareAreaAlg M = (if ∃ j : Fin n, M 0 j = true then 1 else 0) ∧
    maximalSquareAreaAlg M = stdDPMaxArea M := by
  classical
  have hSide : maxSquareSide M = if ∃ j : Fin n, M 0 j = true then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨j, hj⟩ := hex
      have h1 : 1 ≤ maxSquareSide M := by
        rw [le_maxSquareSide_iff, hasSquareOfOnes_iff_exists_endingAt _ Nat.zero_lt_one]
        exact ⟨0, j, (hasSquareEndingAt_one_iff M 0 j).mpr hj⟩
      exact le_antisymm (maxSquareSide_singleRow_le M) h1
    · by_contra hne
      have hpos : 0 < maxSquareSide M := Nat.pos_of_ne_zero hne
      obtain ⟨i, j, hSq⟩ :=
        (hasSquareOfOnes_iff_exists_endingAt M Nat.zero_lt_one).mp
          ((le_maxSquareSide_iff M).mp hpos)
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact hex ⟨j, (hasSquareEndingAt_one_iff M 0 j).mp hSq⟩
  have hArea : maxSquareArea M = if ∃ j : Fin n, M 0 j = true then 1 else 0 := by
    rw [maxSquareArea_def, hSide]
    split_ifs <;> rfl
  exact ⟨by rw [maximalSquareAreaAlg_eq_maxSquareArea, hArea],
    maximalSquareAreaAlg_eq_stdDPMaxArea M⟩

/-- **Table II Edge Case (Single Col)**: on an $m \times 1$ binary matrix, `maximalSquareAreaAlg M`
and `stdDPMaxArea M` both equal `1` if any cell is `true` and `0` otherwise. -/
theorem edgeCase_singleCol {m : ℕ} (M : Matrix (Fin m) (Fin 1) Bool) :
    maximalSquareAreaAlg M = (if ∃ i : Fin m, M i 0 = true then 1 else 0) ∧
    maximalSquareAreaAlg M = stdDPMaxArea M := by
  classical
  have hSide : maxSquareSide M = if ∃ i : Fin m, M i 0 = true then 1 else 0 := by
    split_ifs with hex
    · obtain ⟨i, hi⟩ := hex
      have h1 : 1 ≤ maxSquareSide M := by
        rw [le_maxSquareSide_iff, hasSquareOfOnes_iff_exists_endingAt _ Nat.zero_lt_one]
        exact ⟨i, 0, (hasSquareEndingAt_one_iff M i 0).mpr hi⟩
      exact le_antisymm (maxSquareSide_singleCol_le M) h1
    · by_contra hne
      have hpos : 0 < maxSquareSide M := Nat.pos_of_ne_zero hne
      obtain ⟨i, j, hSq⟩ :=
        (hasSquareOfOnes_iff_exists_endingAt M Nat.zero_lt_one).mp
          ((le_maxSquareSide_iff M).mp hpos)
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      exact hex ⟨i, (hasSquareEndingAt_one_iff M i 0).mp hSq⟩
  have hArea : maxSquareArea M = if ∃ i : Fin m, M i 0 = true then 1 else 0 := by
    rw [maxSquareArea_def, hSide]
    split_ifs <;> rfl
  exact ⟨by rw [maximalSquareAreaAlg_eq_maxSquareArea, hArea],
    maximalSquareAreaAlg_eq_stdDPMaxArea M⟩

end Figure1AndEdgeCases

end Matrix

end Papers.arxiv_2503_18974
