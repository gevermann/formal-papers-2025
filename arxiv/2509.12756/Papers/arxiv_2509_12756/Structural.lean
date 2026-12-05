module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, Mohammed L. Nadji, "The
   Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to
   Integer Sequences", arXiv:2509.12756, https://arxiv.org/abs/2509.12756. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12756.Defs

/-!
# Section 3: Structural Properties of Power Contamination on Grids

This module formalizes Section 3 (`\label{sec:structural}`, `main.tex:972-2154`) of El-Mehdi Mehiri
and Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited: Optimality,
Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`), under standard Lean axioms.

## Main declarations

- **Local forcing patterns**:
  `obs_rule_a_b_three_by_three`, `isPowerContaminatingSet_diag_three_by_three`,
  `isPowerContaminatingSet_antiDiag_three_by_three`, `obs_rule_c_three_by_one`,
  `obs_rule_d_one_by_three`, `obs_rule_eh_two_by_two`,
  `isPowerContaminatingSet_diag_two_by_two`, `isPowerContaminatingSet_antiDiag_two_by_two`,
  `rectBlock_three_by_three_subset_closure`, `rectBlock_two_by_two_subset_closure`.
- **Consecutive clean-column and clean-row obstructions**:
  `isPowerContamClosed_compl_consecutive_cols`, `clean_consecutive_cols_remain_clean`,
  `not_contaminating_of_consecutive_clean_cols`, `not_contaminating_of_consecutive_clean_rows`.
- **Rectangular stability, rectangular hole filling, and boundary constraints**:
  `isPowerContamClosed_rectBlock`, `isPowerContamClosed_of_isRectangle`,
  `powerContamStep_eq_self_of_isRectangle`, `powerContamClosure_eq_self_of_isRectangle`,
  `rectBlock_subset_closure_of_outer_sides`, `rect_complement_contaminated_of_outer_sides`,
  `rect_complement_contaminated_of_two_outer_sides`, `not_contaminating_of_empty_boundary`,
  `boundary_nonempty_of_isPowerContaminatingSet`.
- **Constructive propagation mechanisms**:
  `isPowerContaminatingSet_mainDiagonal`, `col_subset_closure_of_adj_col_full`,
  `col_subset_closure_of_prev_col_full`, `col_subset_closure_of_next_col_full`,
  `isPowerContaminatingSet_zigZagPath`.

## Source correspondence

- Observation 1 (`\label{obse:observations}`, `main.tex:984-991`):
  `obs_rule_a_b_three_by_three` (part A), `obs_rule_c_three_by_one` and
  `obs_rule_d_one_by_three` (part B), `obs_rule_eh_two_by_two` (part C).
- Lemma 1 (`\label{lem:no-two-empty}`, `main.tex:997-1003`):
  `clean_consecutive_cols_remain_clean`, `not_contaminating_of_consecutive_clean_cols`,
  `not_contaminating_of_consecutive_clean_rows`.
- Proposition 1 (`\label{prop:rectangular-boundary}`, `main.tex:1171-1225`):
  `isPowerContamClosed_of_isRectangle` and `powerContamClosure_eq_self_of_isRectangle` (part A),
  `rect_complement_contaminated_of_two_outer_sides` and
  `rect_complement_contaminated_of_outer_sides` (part B),
  `not_contaminating_of_empty_boundary` (part C).
- Corollary 1 (`\label{coro:boundary}`, `main.tex:1356-1359`):
  `boundary_nonempty_of_isPowerContaminatingSet`.
- Lemma 2 (`\label{lem:diagonal-square}`, `main.tex:1366-1376`):
  `isPowerContaminatingSet_mainDiagonal`.
- Lemma 3 (`\label{lem:full-column-propagation}`, `main.tex:1781-1799`):
  `col_subset_closure_of_prev_col_full`, `col_subset_closure_of_adj_col_full`.
- Lemma 4 (`\label{lem:zigzag-full}`, `main.tex:1800-1822`):
  `isPowerContaminatingSet_zigZagPath` (with explicit hypothesis `n ≤ m` ensuring that the
  zig-zag path visits the first `n × n` square diagonal and reaches the bottom row).
-/

public section

namespace Papers.arxiv_2509_12756

open Combinatorics.Grid

/-! ### 1. Local Forcing Configurations (Observation 1) -/

private lemma pair_coe_finset {α : Type*} [DecidableEq α] (a b : α) :
    (({a, b} : Finset α) : Set α) = ({a, b} : Set α) := by
  simp

/-- The main-diagonal corner pair $\{(0, 0), (2, 2)\}$ contaminates the $3 \times 3$ grid. -/
theorem isPowerContaminatingSet_diag_three_by_three :
    IsPowerContaminatingSet ({((0 : Fin 3), (0 : Fin 3)), (2, 2)} : Set (Fin 3 × Fin 3)) := by
  rw [← pair_coe_finset, ← isPowerContaminatingFinset_iff_coe, ← gridContaminatesBool_finset_iff]
  decide

/-- The anti-diagonal corner pair $\{(2, 0), (0, 2)\}$ contaminates the $3 \times 3$ grid. -/
theorem isPowerContaminatingSet_antiDiag_three_by_three :
    IsPowerContaminatingSet ({((2 : Fin 3), (0 : Fin 3)), (0, 2)} : Set (Fin 3 × Fin 3)) := by
  rw [← pair_coe_finset, ← isPowerContaminatingFinset_iff_coe, ← gridContaminatesBool_finset_iff]
  decide

/-- Two cells positioned as opposite diagonal neighbors around a center cell $u$ in
$\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ contaminate the entire $3 \times 3$ grid. -/
theorem obs_rule_a_b_three_by_three {u v w : Fin 3 × Fin 3}
    (h : ((v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
        (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) ∨
      ((v.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
        (w.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1)) :
    IsPowerContaminatingSet ({v, w} : Set (Fin 3 × Fin 3)) := by
  have hu1 := u.1.isLt; have hu2 := u.2.isLt
  have hv1 := v.1.isLt; have hv2 := v.2.isLt
  have hw1 := w.1.isLt; have hw2 := w.2.isLt
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have hv : v = (0, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    have hw : w = (2, 2) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    rw [hv, hw]
    exact isPowerContaminatingSet_diag_three_by_three
  · have hv : v = (2, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    have hw : w = (0, 2) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    rw [hv, hw]
    exact isPowerContaminatingSet_antiDiag_three_by_three

/-- The vertical endpoint pair $\{(0, 0), (2, 0)\}$ contaminates the $3 \times 1$ grid. -/
theorem isPowerContaminatingSet_endpoints_three_by_one :
    IsPowerContaminatingSet ({((0 : Fin 3), (0 : Fin 1)), (2, 0)} : Set (Fin 3 × Fin 1)) := by
  rw [← pair_coe_finset, ← isPowerContaminatingFinset_iff_coe, ← gridContaminatesBool_finset_iff]
  decide

/-- Two cells positioned as vertical neighbors above and below $u$ in
$\mathrm{Fin}\,3 \times \mathrm{Fin}\,1$ contaminate the entire $3 \times 1$ grid. -/
theorem obs_rule_c_three_by_one {u v w : Fin 3 × Fin 1}
    (h : (v.1 : ℤ) = (u.1 : ℤ) - 1 ∧ (v.2 : ℤ) = (u.2 : ℤ) ∧
      (w.1 : ℤ) = (u.1 : ℤ) + 1 ∧ (w.2 : ℤ) = (u.2 : ℤ)) :
    IsPowerContaminatingSet ({v, w} : Set (Fin 3 × Fin 1)) := by
  have hu1 := u.1.isLt; have hv1 := v.1.isLt; have hw1 := w.1.isLt
  rcases h with ⟨h1, _, h3, _⟩
  have hv : v = (0, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
  have hw : w = (2, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
  rw [hv, hw]
  exact isPowerContaminatingSet_endpoints_three_by_one

/-- The horizontal endpoint pair $\{(0, 0), (0, 2)\}$ contaminates the $1 \times 3$ grid. -/
theorem isPowerContaminatingSet_endpoints_one_by_three :
    IsPowerContaminatingSet ({((0 : Fin 1), (0 : Fin 3)), (0, 2)} : Set (Fin 1 × Fin 3)) := by
  rw [← pair_coe_finset, ← isPowerContaminatingFinset_iff_coe, ← gridContaminatesBool_finset_iff]
  decide

/-- Two cells positioned as horizontal neighbors left and right of $u$ in
$\mathrm{Fin}\,1 \times \mathrm{Fin}\,3$ contaminate the entire $1 \times 3$ grid. -/
theorem obs_rule_d_one_by_three {u v w : Fin 1 × Fin 3}
    (h : (v.1 : ℤ) = (u.1 : ℤ) ∧ (v.2 : ℤ) = (u.2 : ℤ) - 1 ∧
      (w.1 : ℤ) = (u.1 : ℤ) ∧ (w.2 : ℤ) = (u.2 : ℤ) + 1) :
    IsPowerContaminatingSet ({v, w} : Set (Fin 1 × Fin 3)) := by
  have hu2 := u.2.isLt; have hv2 := v.2.isLt; have hw2 := w.2.isLt
  rcases h with ⟨_, h2, _, h4⟩
  have hv : v = (0, 0) := Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))
  have hw : w = (0, 2) := Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))
  rw [hv, hw]
  exact isPowerContaminatingSet_endpoints_one_by_three

/-- The main-diagonal pair $\{(0, 0), (1, 1)\}$ contaminates the $2 \times 2$ grid. -/
theorem isPowerContaminatingSet_diag_two_by_two :
    IsPowerContaminatingSet ({((0 : Fin 2), (0 : Fin 2)), (1, 1)} : Set (Fin 2 × Fin 2)) := by
  rw [← pair_coe_finset, ← isPowerContaminatingFinset_iff_coe, ← gridContaminatesBool_finset_iff]
  decide

/-- The anti-diagonal pair $\{(1, 0), (0, 1)\}$ contaminates the $2 \times 2$ grid. -/
theorem isPowerContaminatingSet_antiDiag_two_by_two :
    IsPowerContaminatingSet ({((1 : Fin 2), (0 : Fin 2)), (0, 1)} : Set (Fin 2 × Fin 2)) := by
  rw [← pair_coe_finset, ← isPowerContaminatingFinset_iff_coe, ← gridContaminatesBool_finset_iff]
  decide

/-- Any two cells positioned according to an elementary contamination rule around $u$ in
$\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ contaminate the entire $2 \times 2$ grid. -/
theorem obs_rule_eh_two_by_two {u v w : Fin 2 × Fin 2} (h : IsPowerContamRulePair u v w) :
    IsPowerContaminatingSet ({v, w} : Set (Fin 2 × Fin 2)) := by
  have hu1 := u.1.isLt; have hu2 := u.2.isLt
  have hv1 := v.1.isLt; have hv2 := v.2.isLt
  have hw1 := w.1.isLt; have hw2 := w.2.isLt
  rw [isPowerContamRulePair_def] at h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · omega
  · omega
  · omega
  · omega
  · have hv : v = (1, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    have hw : w = (0, 1) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    rw [hv, hw]; exact isPowerContaminatingSet_antiDiag_two_by_two
  · have hv : v = (0, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    have hw : w = (1, 1) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    rw [hv, hw]; exact isPowerContaminatingSet_diag_two_by_two
  · have hv : v = (1, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    have hw : w = (0, 1) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    rw [hv, hw]; exact isPowerContaminatingSet_antiDiag_two_by_two
  · have hv : v = (0, 0) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    have hw : w = (1, 1) := Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))
    rw [hv, hw]; exact isPowerContaminatingSet_diag_two_by_two

/-- If either pair of opposite corners of a $3 \times 3$ subgrid lies in
`powerContamClosure n m S`, then the entire $3 \times 3$ rectangular block lies in
`powerContamClosure n m S`. -/
theorem rectBlock_three_by_three_subset_closure {n m : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + 3 ≤ n) (hc : c₀ + 3 ≤ m) {S : Set (Fin n × Fin m)}
    (h : ((⟨r₀, by omega⟩, ⟨c₀, by omega⟩) ∈ powerContamClosure n m S ∧
        (⟨r₀ + 2, by omega⟩, ⟨c₀ + 2, by omega⟩) ∈ powerContamClosure n m S) ∨
      ((⟨r₀ + 2, by omega⟩, ⟨c₀, by omega⟩) ∈ powerContamClosure n m S ∧
        (⟨r₀, by omega⟩, ⟨c₀ + 2, by omega⟩) ∈ powerContamClosure n m S)) :
    rectBlock n m r₀ (r₀ + 2) c₀ (c₀ + 2) ⊆ powerContamClosure n m S := by
  have hrange : rectBlock n m r₀ (r₀ + 2) c₀ (c₀ + 2) ⊆
      Set.range (gridSubgridEmbed r₀ c₀ hr hc) := by
    intro u hu
    rw [mem_rectBlock] at hu
    refine ⟨(⟨u.1.val - r₀, by omega⟩, ⟨u.2.val - c₀, by omega⟩), ?_⟩
    ext <;> simp <;> omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine hrange.trans (range_subgridEmbed_subset_powerContamClosure r₀ c₀ hr hc
      isPowerContaminatingSet_diag_three_by_three ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · convert h1 <;> simp
    · convert h2 <;> simp
  · refine hrange.trans (range_subgridEmbed_subset_powerContamClosure r₀ c₀ hr hc
      isPowerContaminatingSet_antiDiag_three_by_three ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · convert h1 <;> simp
    · convert h2 <;> simp

/-- If either diagonal pair of a $2 \times 2$ subgrid lies in `powerContamClosure n m S`, then the
entire $2 \times 2$ rectangular block lies in `powerContamClosure n m S`. -/
theorem rectBlock_two_by_two_subset_closure {n m : ℕ} (r₀ c₀ : ℕ)
    (hr : r₀ + 2 ≤ n) (hc : c₀ + 2 ≤ m) {S : Set (Fin n × Fin m)}
    (h : ((⟨r₀, by omega⟩, ⟨c₀, by omega⟩) ∈ powerContamClosure n m S ∧
        (⟨r₀ + 1, by omega⟩, ⟨c₀ + 1, by omega⟩) ∈ powerContamClosure n m S) ∨
      ((⟨r₀ + 1, by omega⟩, ⟨c₀, by omega⟩) ∈ powerContamClosure n m S ∧
        (⟨r₀, by omega⟩, ⟨c₀ + 1, by omega⟩) ∈ powerContamClosure n m S)) :
    rectBlock n m r₀ (r₀ + 1) c₀ (c₀ + 1) ⊆ powerContamClosure n m S := by
  have hrange : rectBlock n m r₀ (r₀ + 1) c₀ (c₀ + 1) ⊆
      Set.range (gridSubgridEmbed r₀ c₀ hr hc) := by
    intro u hu
    rw [mem_rectBlock] at hu
    refine ⟨(⟨u.1.val - r₀, by omega⟩, ⟨u.2.val - c₀, by omega⟩), ?_⟩
    ext <;> simp <;> omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine hrange.trans (range_subgridEmbed_subset_powerContamClosure r₀ c₀ hr hc
      isPowerContaminatingSet_diag_two_by_two ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · convert h1 <;> simp
    · convert h2 <;> simp
  · refine hrange.trans (range_subgridEmbed_subset_powerContamClosure r₀ c₀ hr hc
      isPowerContaminatingSet_antiDiag_two_by_two ?_)
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · convert h1 <;> simp
    · convert h2 <;> simp

/-! ### 2. Consecutive Clean Columns and Rows (Lemma 1) -/

private lemma not_in_consecutive_cols_of_rulePair {n m j : ℕ} {u a b : Fin n × Fin m}
    (ha : a.2.val ≠ j ∧ a.2.val ≠ j + 1) (hb : b.2.val ≠ j ∧ b.2.val ≠ j + 1)
    (hr : IsPowerContamRulePair u a b) :
    u.2.val ≠ j ∧ u.2.val ≠ j + 1 := by
  rw [isPowerContamRulePair_def] at hr
  rcases hr with c | c | c | c | c | c | c | c <;> omega

/-- The complement of any two consecutive column indices $j$ and $j + 1$ is closed under power
contamination. -/
theorem isPowerContamClosed_compl_consecutive_cols (n m j : ℕ) :
    IsPowerContamClosed { u : Fin n × Fin m | u.2.val ≠ j ∧ u.2.val ≠ j + 1 } := by
  rw [isPowerContamClosed_def]
  intro u v w hv hw hth
  rcases isPowerThreatenedBy_iff_rulePair.mp hth with hr | hr
  · exact not_in_consecutive_cols_of_rulePair hv hw hr
  · exact not_in_consecutive_cols_of_rulePair hw hv hr

/-- Two consecutive clean columns remain clean throughout the power contamination closure. -/
theorem clean_consecutive_cols_remain_clean {n m j : ℕ} (hj : j + 1 < m)
    {S : Set (Fin n × Fin m)}
    (h₁ : IsCleanCol S ⟨j, by omega⟩) (h₂ : IsCleanCol S ⟨j + 1, hj⟩) :
    IsCleanCol (powerContamClosure n m S) ⟨j, by omega⟩ ∧
      IsCleanCol (powerContamClosure n m S) ⟨j + 1, hj⟩ := by
  rw [isCleanCol_iff] at h₁ h₂
  rw [isCleanCol_iff, isCleanCol_iff]
  have hsub : powerContamClosure n m S ⊆
      { u : Fin n × Fin m | u.2.val ≠ j ∧ u.2.val ≠ j + 1 } := by
    refine powerContamClosure_minimal (fun u hu ↦ ?_)
      (isPowerContamClosed_compl_consecutive_cols n m j)
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hj_eq : u.2 = ⟨j, by omega⟩ := Fin.ext heq
      exact h₁ u.1 (hj_eq ▸ hu)
    · have hj_eq : u.2 = ⟨j + 1, hj⟩ := Fin.ext heq
      exact h₂ u.1 (hj_eq ▸ hu)
  exact ⟨fun i hi ↦ (hsub hi).1 rfl, fun i hi ↦ (hsub hi).2 rfl⟩

/-- If an initial configuration $S$ on a grid with $n \ge 1$ has two consecutive clean columns,
then $S$ cannot fully contaminate the grid. -/
theorem not_contaminating_of_consecutive_clean_cols {n m j : ℕ} (hn : 1 ≤ n) (hj : j + 1 < m)
    {S : Set (Fin n × Fin m)}
    (h₁ : IsCleanCol S ⟨j, by omega⟩) (h₂ : IsCleanCol S ⟨j + 1, hj⟩) :
    ¬ IsPowerContaminatingSet S := by
  intro hS
  have hmem := isPowerContaminatingSet_iff_forall.mp hS (⟨0, by omega⟩, ⟨j, by omega⟩)
  exact isCleanCol_iff.mp (clean_consecutive_cols_remain_clean hj h₁ h₂).1 ⟨0, by omega⟩ hmem

/-- If an initial configuration $S$ on a grid with $m \ge 1$ has two consecutive empty rows, then
$S$ cannot fully contaminate the grid. -/
theorem not_contaminating_of_consecutive_clean_rows {n m i : ℕ} (hi : i + 1 < n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)}
    (h₁ : IsEmptyRow S ⟨i, by omega⟩) (h₂ : IsEmptyRow S ⟨i + 1, hi⟩) :
    ¬ IsPowerContaminatingSet S := by
  rw [isEmptyRow_iff] at h₁ h₂
  rw [← isPowerContaminatingSet_image_swap]
  refine not_contaminating_of_consecutive_clean_cols hm hi ?_ ?_
  · rw [isCleanCol_iff]
    rintro j ⟨u, hu, heq⟩
    have hu1 : u.1 = ⟨i, by omega⟩ := (Prod.mk.inj heq).2
    exact h₁ u.2 (hu1 ▸ hu)
  · rw [isCleanCol_iff]
    rintro j ⟨u, hu, heq⟩
    have hu1 : u.1 = ⟨i + 1, hi⟩ := (Prod.mk.inj heq).2
    exact h₂ u.2 (hu1 ▸ hu)

/-! ### 3. Rectangular Blocks and Boundary Constraints (Proposition 1 and Corollary 1) -/

/-- Every rectangular block $R[a, b; c, d]$ is closed under power contamination. -/
theorem isPowerContamClosed_rectBlock (n m a b c d : ℕ) :
    IsPowerContamClosed (rectBlock n m a b c d) := by
  rw [isPowerContamClosed_def]
  intro u v w hv hw hth
  rw [mem_rectBlock] at hv hw ⊢
  obtain ⟨hb1, hb2, hb3, hb4⟩ := isPowerThreatenedBy_bounding_box hth
  omega

/-- If $X$ forms a rectangle, then $X$ is closed under power contamination and no further cell can
be contaminated. -/
theorem isPowerContamClosed_of_isRectangle {n m : ℕ} {X : Set (Fin n × Fin m)}
    (hX : IsRectangle X) : IsPowerContamClosed X := by
  rcases (isRectangle_def X).mp hX with ⟨a, b, c, d, _, _, _, _, rfl⟩
  exact isPowerContamClosed_rectBlock n m a b c d

/-- A rectangular configuration is a fixed point of `powerContamStep`. -/
theorem powerContamStep_eq_self_of_isRectangle {n m : ℕ} {X : Set (Fin n × Fin m)}
    (hX : IsRectangle X) : powerContamStep X = X :=
  powerContamStep_eq_self_iff.mpr (isPowerContamClosed_of_isRectangle hX)

/-- The power contamination closure of a rectangle equals the rectangle itself. -/
theorem powerContamClosure_eq_self_of_isRectangle {n m : ℕ} {X : Set (Fin n × Fin m)}
    (hX : IsRectangle X) : powerContamClosure n m X = X :=
  powerContamClosure_eq_self_of_closed (isPowerContamClosed_of_isRectangle hX)

private lemma mem_closure_of_vn_neighbors {n m : ℕ} {S : Set (Fin n × Fin m)}
    {u v w : Fin n × Fin m} (hv : v ∈ powerContamClosure n m S)
    (hw : w ∈ powerContamClosure n m S) (hne : v ≠ w)
    (hduv : rectGridDist u v = 1) (hduw : rectGridDist u w = 1) :
    u ∈ powerContamClosure n m S :=
  mem_powerContamClosure_of_threatened hv hw
    ((isPowerThreatenedBy_def u v w).mpr
      ⟨hne, Or.inl ⟨mem_vonNeumannNeighborhood.mpr hduv, mem_vonNeumannNeighborhood.mpr hduw⟩⟩)

/-- If two adjacent outer sides (one horizontal and one vertical) of `rectBlock n m a b c d` lie in
$X$, then the entire rectangular block lies in `powerContamClosure n m X`. -/
theorem rectBlock_subset_closure_of_outer_sides {n m a b c d : ℕ} {X : Set (Fin n × Fin m)}
    (hHoriz : (∃ ha : 0 < a ∧ a ≤ n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
        (⟨a - 1, by omega⟩, j) ∈ X) ∨
      (∃ hb' : b + 1 < n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
        (⟨b + 1, hb'⟩, j) ∈ X))
    (hVert : (∃ hc : 0 < c ∧ c ≤ m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
        (i, ⟨c - 1, by omega⟩) ∈ X) ∨
      (∃ hd' : d + 1 < m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
        (i, ⟨d + 1, hd'⟩) ∈ X)) :
    rectBlock n m a b c d ⊆ powerContamClosure n m X := by
  let rowDist : Bool → ℕ → ℕ := fun isTop i ↦ if isTop then i - a else b - i
  let colDist : Bool → ℕ → ℕ := fun isLeft j ↦ if isLeft then j - c else d - j
  obtain ⟨isTop, hRowStep⟩ : ∃ isTop : Bool, ∀ (i : Fin n) (j : Fin m),
      a ≤ i.val → i.val ≤ b → c ≤ j.val → j.val ≤ d →
      ∃ i' : Fin n, ((i : ℤ) - i').natAbs = 1 ∧
        ((i', j) ∈ X ∨ (a ≤ i'.val ∧ i'.val ≤ b ∧ rowDist isTop i'.val < rowDist isTop i.val)) := by
    rcases hHoriz with ⟨ha, htop⟩ | ⟨hb', hbot⟩
    · refine ⟨true, fun i j hai hib hcj hjd ↦ ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩⟩
      by_cases hia : i.val = a
      · refine Or.inl ?_
        have hidx : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨a - 1, by omega⟩ :=
          Fin.ext (by simp [hia])
        rw [hidx]
        exact htop j hcj hjd
      · exact Or.inr ⟨by simp; omega, by simp; omega, by simp [rowDist]; omega⟩
    · refine ⟨false, fun i j hai hib hcj hjd ↦ ⟨⟨i.val + 1, by omega⟩, by simp, ?_⟩⟩
      by_cases hib_eq : i.val = b
      · refine Or.inl ?_
        have hidx : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨b + 1, hb'⟩ :=
          Fin.ext (by simp [hib_eq])
        rw [hidx]
        exact hbot j hcj hjd
      · exact Or.inr ⟨by simp; omega, by simp; omega, by simp [rowDist]; omega⟩
  obtain ⟨isLeft, hColStep⟩ : ∃ isLeft : Bool, ∀ (i : Fin n) (j : Fin m),
      a ≤ i.val → i.val ≤ b → c ≤ j.val → j.val ≤ d →
      ∃ j' : Fin m, ((j : ℤ) - j').natAbs = 1 ∧
        ((i, j') ∈ X ∨
          (c ≤ j'.val ∧ j'.val ≤ d ∧ colDist isLeft j'.val < colDist isLeft j.val)) := by
    rcases hVert with ⟨hc, hleft⟩ | ⟨hd', hright⟩
    · refine ⟨true, fun i j hai hib hcj hjd ↦ ⟨⟨j.val - 1, by omega⟩, by simp; omega, ?_⟩⟩
      by_cases hjc : j.val = c
      · refine Or.inl ?_
        have hidx : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨c - 1, by omega⟩ :=
          Fin.ext (by simp [hjc])
        rw [hidx]
        exact hleft i hai hib
      · exact Or.inr ⟨by simp; omega, by simp; omega, by simp [colDist]; omega⟩
    · refine ⟨false, fun i j hai hib hcj hjd ↦ ⟨⟨j.val + 1, by omega⟩, by simp, ?_⟩⟩
      by_cases hjd_eq : j.val = d
      · refine Or.inl ?_
        have hidx : (⟨j.val + 1, by omega⟩ : Fin m) = ⟨d + 1, hd'⟩ :=
          Fin.ext (by simp [hjd_eq])
        rw [hidx]
        exact hright i hai hib
      · exact Or.inr ⟨by simp; omega, by simp; omega, by simp [colDist]; omega⟩
  have hind : ∀ δ : ℕ, ∀ u : Fin n × Fin m, u ∈ rectBlock n m a b c d →
      rowDist isTop u.1.val + colDist isLeft u.2.val ≤ δ →
      u ∈ powerContamClosure n m X := by
    intro δ
    induction δ with
    | zero =>
      intro ⟨i, j⟩ hu hδ
      dsimp only at hδ
      rw [mem_rectBlock] at hu
      dsimp only at hu
      obtain ⟨i', hi'd, hi'c⟩ := hRowStep i j hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
      obtain ⟨j', hj'd, hj'c⟩ := hColStep i j hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
      have hv : (i', j) ∈ powerContamClosure n m X := by
        rcases hi'c with hx | ⟨_, _, hlt⟩
        · exact subset_powerContamClosure X hx
        · omega
      have hw : (i, j') ∈ powerContamClosure n m X := by
        rcases hj'c with hx | ⟨_, _, hlt⟩
        · exact subset_powerContamClosure X hx
        · omega
      refine mem_closure_of_vn_neighbors hv hw (fun heq ↦ ?_) ?_ ?_
      · have : (i'.val : ℤ) = i.val := by rw [(Prod.mk.inj heq).1]
        omega
      · rw [rectGridDist_def]; simp [hi'd]
      · rw [rectGridDist_def]; simp [hj'd]
    | succ δ ih =>
      intro ⟨i, j⟩ hu hδ
      dsimp only at hδ
      by_cases hle : rowDist isTop i.val + colDist isLeft j.val ≤ δ
      · exact ih (i, j) hu hle
      · rw [mem_rectBlock] at hu
        dsimp only at hu
        obtain ⟨i', hi'd, hi'c⟩ := hRowStep i j hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
        obtain ⟨j', hj'd, hj'c⟩ := hColStep i j hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
        have hv : (i', j) ∈ powerContamClosure n m X := by
          rcases hi'c with hx | ⟨ha', hb', hlt⟩
          · exact subset_powerContamClosure X hx
          · exact ih (i', j) (mem_rectBlock.mpr ⟨ha', hb', hu.2.2.1, hu.2.2.2⟩)
              (by dsimp only; omega)
        have hw : (i, j') ∈ powerContamClosure n m X := by
          rcases hj'c with hx | ⟨hc', hd', hlt⟩
          · exact subset_powerContamClosure X hx
          · exact ih (i, j') (mem_rectBlock.mpr ⟨hu.1, hu.2.1, hc', hd'⟩)
              (by dsimp only; omega)
        refine mem_closure_of_vn_neighbors hv hw (fun heq ↦ ?_) ?_ ?_
        · have : (i'.val : ℤ) = i.val := by rw [(Prod.mk.inj heq).1]
          omega
        · rw [rectGridDist_def]; simp [hi'd]
        · rw [rectGridDist_def]; simp [hj'd]
  exact fun u hu ↦ hind (rowDist isTop u.1.val + colDist isLeft u.2.val) u hu le_rfl

/-- If the uncontaminated set $\mathrm{Set.univ} \setminus X$ forms a rectangular block
`rectBlock n m a b c d` and two adjacent outer sides (one horizontal and one vertical) of this
rectangle lie in $X$, then the contamination process continues until the entire grid is
contaminated. -/
theorem rect_complement_contaminated_of_outer_sides {n m a b c d : ℕ} {X : Set (Fin n × Fin m)}
    (hcomp : Set.univ \ X = rectBlock n m a b c d)
    (hHoriz : (∃ ha : 0 < a ∧ a ≤ n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
        (⟨a - 1, by omega⟩, j) ∈ X) ∨
      (∃ hb' : b + 1 < n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
        (⟨b + 1, hb'⟩, j) ∈ X))
    (hVert : (∃ hc : 0 < c ∧ c ≤ m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
        (i, ⟨c - 1, by omega⟩) ∈ X) ∨
      (∃ hd' : d + 1 < m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
        (i, ⟨d + 1, hd'⟩) ∈ X)) :
    IsPowerContaminatingSet X := by
  rw [isPowerContaminatingSet_iff_forall]
  intro u
  by_cases hu : u ∈ X
  · exact subset_powerContamClosure X hu
  · have hrect : u ∈ rectBlock n m a b c d := by
      rw [← hcomp]; exact ⟨Set.mem_univ u, hu⟩
    exact rectBlock_subset_closure_of_outer_sides hHoriz hVert hrect

/-- If the complement $\mathrm{Set.univ} \setminus X$ equals `rectBlock n m a b c d` and $X$
satisfies `HasTwoContaminatedOuterSides X a b c d`, then $X$ contaminates the entire grid. -/
theorem rect_complement_contaminated_of_two_outer_sides {n m a b c d : ℕ}
    {X : Set (Fin n × Fin m)} (hcomp : Set.univ \ X = rectBlock n m a b c d)
    (houter : HasTwoContaminatedOuterSides X a b c d) :
    IsPowerContaminatingSet X := by
  rcases (hasTwoContaminatedOuterSides_def X a b c d).mp houter with ⟨hHoriz, hVert⟩
  exact rect_complement_contaminated_of_outer_sides hcomp hHoriz hVert

/-- The complement of a boundary row is closed under power contamination. -/
theorem isPowerContamClosed_compl_boundaryRow {n m : ℕ} {i : Fin n} (hi : IsBoundaryRow i) :
    IsPowerContamClosed { u : Fin n × Fin m | u.1 ≠ i } := by
  rw [isPowerContamClosed_def]
  intro u v w hv hw hth heq
  obtain ⟨hb1, hb2, _, _⟩ := isPowerThreatenedBy_bounding_box hth
  have hv1 : v.1.val ≠ i.val := fun h ↦ hv (Fin.ext h)
  have hw1 : w.1.val ≠ i.val := fun h ↦ hw (Fin.ext h)
  have hvlt := v.1.isLt; have hwlt := w.1.isLt
  have hu1 : u.1.val = i.val := congrArg Fin.val heq
  rcases isBoundaryRow_iff.mp hi with hi0 | hin <;> omega

/-- The complement of a boundary column is closed under power contamination. -/
theorem isPowerContamClosed_compl_boundaryCol {n m : ℕ} {j : Fin m} (hj : IsBoundaryCol j) :
    IsPowerContamClosed { u : Fin n × Fin m | u.2 ≠ j } := by
  rw [isPowerContamClosed_def]
  intro u v w hv hw hth heq
  obtain ⟨_, _, hb3, hb4⟩ := isPowerThreatenedBy_bounding_box hth
  have hv2 : v.2.val ≠ j.val := fun h ↦ hv (Fin.ext h)
  have hw2 : w.2.val ≠ j.val := fun h ↦ hw (Fin.ext h)
  have hvlt := v.2.isLt; have hwlt := w.2.isLt
  have hu2 : u.2.val = j.val := congrArg Fin.val heq
  rcases isBoundaryCol_iff.mp hj with hj0 | hjm <;> omega

/-- An initially empty boundary row remains empty throughout the power contamination closure. -/
theorem empty_boundaryRow_remains_empty {n m : ℕ} {S : Set (Fin n × Fin m)} {i : Fin n}
    (hi : IsBoundaryRow i) (hempty : IsEmptyRow S i) :
    IsEmptyRow (powerContamClosure n m S) i := by
  rw [isEmptyRow_iff] at hempty ⊢
  have hsub : powerContamClosure n m S ⊆ { u : Fin n × Fin m | u.1 ≠ i } :=
    powerContamClosure_minimal (fun u hu heq ↦ hempty u.2 (heq ▸ hu))
      (isPowerContamClosed_compl_boundaryRow hi)
  exact fun j hj ↦ hsub hj rfl

/-- An initially clean boundary column remains clean throughout the power contamination closure. -/
theorem clean_boundaryCol_remains_clean {n m : ℕ} {S : Set (Fin n × Fin m)} {j : Fin m}
    (hj : IsBoundaryCol j) (hclean : IsCleanCol S j) :
    IsCleanCol (powerContamClosure n m S) j := by
  rw [isCleanCol_iff] at hclean ⊢
  have hsub : powerContamClosure n m S ⊆ { u : Fin n × Fin m | u.2 ≠ j } :=
    powerContamClosure_minimal (fun u hu heq ↦ hclean u.1 (heq ▸ hu))
      (isPowerContamClosed_compl_boundaryCol hj)
  exact fun i hi ↦ hsub hi rfl

/-- If some boundary row or some boundary column of a nonempty grid contains no cell of $S$, then
$S$ does not fully contaminate the grid. -/
theorem not_contaminating_of_empty_boundary {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)}
    (h : (∃ i : Fin n, IsBoundaryRow i ∧ IsEmptyRow S i) ∨
      (∃ j : Fin m, IsBoundaryCol j ∧ IsCleanCol S j)) :
    ¬ IsPowerContaminatingSet S := by
  intro hS
  rcases h with ⟨i, hi, hempty⟩ | ⟨j, hj, hclean⟩
  · have hmem := isPowerContaminatingSet_iff_forall.mp hS (i, ⟨0, by omega⟩)
    exact isEmptyRow_iff.mp (empty_boundaryRow_remains_empty hi hempty) ⟨0, by omega⟩ hmem
  · have hmem := isPowerContaminatingSet_iff_forall.mp hS (⟨0, by omega⟩, j)
    exact isCleanCol_iff.mp (clean_boundaryCol_remains_clean hj hclean) ⟨0, by omega⟩ hmem

/-- Every boundary row and every boundary column of a nonempty grid must contain at least one cell
of any power contaminating set $S$. -/
theorem boundary_nonempty_of_isPowerContaminatingSet {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {S : Set (Fin n × Fin m)} (hS : IsPowerContaminatingSet S) :
    (∀ i : Fin n, IsBoundaryRow i → IsNonemptyRow S i) ∧
      (∀ j : Fin m, IsBoundaryCol j → IsNonemptyCol S j) := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · by_contra hne
    rw [not_isNonemptyRow_iff] at hne
    exact not_contaminating_of_empty_boundary hn hm (Or.inl ⟨i, hi, hne⟩) hS
  · by_contra hne
    rw [not_isNonemptyCol_iff] at hne
    exact not_contaminating_of_empty_boundary hn hm (Or.inr ⟨j, hj, hne⟩) hS

/-! ### 4. Main Diagonal, Full-Column Propagation, and Zig-Zag Path (Lemmas 2, 3, and 4) -/

/-- The main diagonal $\{(i, i) \mid i \in \mathrm{Fin}\,m\}$ contaminates the entire square grid
$\mathrm{Fin}\,m \times \mathrm{Fin}\,m$. -/
theorem isPowerContaminatingSet_mainDiagonal (m : ℕ) :
    IsPowerContaminatingSet (mainDiagonal m) := by
  rw [isPowerContaminatingSet_iff_forall]
  have hind : ∀ d : ℕ, ∀ u : Fin m × Fin m, ((u.1 : ℤ) - u.2).natAbs ≤ d →
      u ∈ powerContamClosure m m (mainDiagonal m) := by
    intro d
    induction d with
    | zero =>
      intro ⟨i, j⟩ hd
      dsimp only at hd
      refine subset_powerContamClosure (mainDiagonal m) ?_
      rw [mem_mainDiagonal]
      exact Fin.ext (by dsimp only; omega)
    | succ d ih =>
      intro ⟨i, j⟩ hd
      dsimp only at hd
      by_cases hle : ((i : ℤ) - j).natAbs ≤ d
      · exact ih (i, j) hle
      · have hi := i.isLt; have hj := j.isLt
        by_cases hlt : i.val < j.val
        · let v : Fin m × Fin m := (⟨i.val + 1, by omega⟩, j)
          let w : Fin m × Fin m := (i, ⟨j.val - 1, by omega⟩)
          have hv : v ∈ powerContamClosure m m (mainDiagonal m) := ih v (by simp [v]; omega)
          have hw : w ∈ powerContamClosure m m (mainDiagonal m) := ih w (by simp [w]; omega)
          refine mem_closure_of_vn_neighbors hv hw (fun heq ↦ ?_) ?_ ?_
          · have : i.val + 1 = i.val := congrArg (fun p ↦ p.1.val) heq
            omega
          · rw [rectGridDist_def]; simp [v]
          · rw [rectGridDist_def]; simp [w]; omega
        · let v : Fin m × Fin m := (⟨i.val - 1, by omega⟩, j)
          let w : Fin m × Fin m := (i, ⟨j.val + 1, by omega⟩)
          have hv : v ∈ powerContamClosure m m (mainDiagonal m) := ih v (by simp [v]; omega)
          have hw : w ∈ powerContamClosure m m (mainDiagonal m) := ih w (by simp [w]; omega)
          refine mem_closure_of_vn_neighbors hv hw (fun heq ↦ ?_) ?_ ?_
          · have : i.val - 1 = i.val := congrArg (fun p ↦ p.1.val) heq
            omega
          · rw [rectGridDist_def]; simp [v]; omega
          · rw [rectGridDist_def]; simp [w]
  exact fun u ↦ hind ((u.1 : ℤ) - u.2).natAbs u le_rfl

/-- If column $j$ is completely contained in `powerContamClosure n m S` and an adjacent column $j'$
(`|j - j'| = 1`) contains at least one cell of `powerContamClosure n m S`, then column $j'$ is
completely contained in `powerContamClosure n m S`. -/
theorem col_subset_closure_of_adj_col_full {n m : ℕ} {S : Set (Fin n × Fin m)}
    {j j' : Fin m} (hadj : ((j : ℤ) - j').natAbs = 1)
    (hfull : ∀ i : Fin n, (i, j) ∈ powerContamClosure n m S)
    (hcell : ∃ r : Fin n, (r, j') ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, j') ∈ powerContamClosure n m S := by
  obtain ⟨r, hr⟩ := hcell
  have hind : ∀ k : ℕ, ∀ i : Fin n, ((i : ℤ) - r).natAbs ≤ k →
      (i, j') ∈ powerContamClosure n m S := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hir : i = r := Fin.ext (by omega)
      exact hir ▸ hr
    | succ k ih =>
      intro i hk
      by_cases hle : ((i : ℤ) - r).natAbs ≤ k
      · exact ih i hle
      · have hi := i.isLt; have hrlt := r.isLt
        by_cases hlt : i.val < r.val
        · let i' : Fin n := ⟨i.val + 1, by omega⟩
          have hw : (i', j') ∈ powerContamClosure n m S := ih i' (by simp [i']; omega)
          refine mem_closure_of_vn_neighbors (hfull i) hw (fun heq ↦ ?_) ?_ ?_
          · have : i.val = i.val + 1 := congrArg (fun p ↦ p.1.val) heq
            omega
          · rw [rectGridDist_def]; dsimp only; omega
          · rw [rectGridDist_def]; simp [i']
        · let i' : Fin n := ⟨i.val - 1, by omega⟩
          have hw : (i', j') ∈ powerContamClosure n m S := ih i' (by simp [i']; omega)
          refine mem_closure_of_vn_neighbors (hfull i) hw (fun heq ↦ ?_) ?_ ?_
          · have : i.val = i.val - 1 := congrArg (fun p ↦ p.1.val) heq
            omega
          · rw [rectGridDist_def]; dsimp only; omega
          · rw [rectGridDist_def]; simp [i']; omega
  exact fun i ↦ hind ((i : ℤ) - r).natAbs i le_rfl

/-- Rightward full-column propagation: if column $j$ (`j + 1 < m`) is fully contaminated and column
$j + 1$ contains at least one contaminated cell, then column $j + 1$ becomes fully contaminated. -/
theorem col_subset_closure_of_prev_col_full {n m j : ℕ} (hj : j + 1 < m)
    {S : Set (Fin n × Fin m)}
    (hfull : ∀ i : Fin n, (i, ⟨j, by omega⟩) ∈ powerContamClosure n m S)
    (hcell : ∃ r : Fin n, (r, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S :=
  col_subset_closure_of_adj_col_full (j := ⟨j, by omega⟩) (j' := ⟨j + 1, hj⟩)
    (by simp) hfull hcell

/-- Leftward full-column propagation: if column $j + 1$ (`j + 1 < m`) is fully contaminated and
column $j$ contains at least one contaminated cell, then column $j$ becomes fully contaminated. -/
theorem col_subset_closure_of_next_col_full {n m j : ℕ} (hj : j + 1 < m)
    {S : Set (Fin n × Fin m)}
    (hfull : ∀ i : Fin n, (i, ⟨j + 1, hj⟩) ∈ powerContamClosure n m S)
    (hcell : ∃ r : Fin n, (r, ⟨j, by omega⟩) ∈ powerContamClosure n m S) :
    ∀ i : Fin n, (i, ⟨j, by omega⟩) ∈ powerContamClosure n m S :=
  col_subset_closure_of_adj_col_full (j := ⟨j + 1, hj⟩) (j' := ⟨j, by omega⟩)
    (by simp) hfull hcell

/-- Whenever $1 \le n \le m$, the zig-zag path `zigZagPath n m hn` contaminates the entire
$n \times m$ grid. -/
theorem isPowerContaminatingSet_zigZagPath {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    IsPowerContaminatingSet (zigZagPath n m hn) := by
  have hn0 : 0 + n ≤ n := by omega
  have hm0 : 0 + n ≤ m := by omega
  have hsq : Set.range (gridSubgridEmbed (n := n) (m := m) (n' := n) (m' := n) 0 0 hn0 hm0) ⊆
      powerContamClosure n m (zigZagPath n m hn) := by
    refine range_subgridEmbed_subset_powerContamClosure 0 0 hn0 hm0
      (isPowerContaminatingSet_mainDiagonal n) ?_
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    rw [mem_mainDiagonal] at hij
    dsimp only at hij
    subst hij
    refine subset_powerContamClosure _ ?_
    rw [mem_zigZagPath]
    exact Fin.ext (by simp [zigZagRowVal_of_lt hn i.isLt])
  have hfirst : ∀ (j : ℕ) (hj : j < n) (i : Fin n),
      (i, ⟨j, by omega⟩) ∈ powerContamClosure n m (zigZagPath n m hn) := by
    intro j hj i
    refine hsq ⟨(i, ⟨j, hj⟩), ?_⟩
    ext <;> simp
  have hright : ∀ (k : ℕ) (hk : n - 1 + k < m) (i : Fin n),
      (i, ⟨n - 1 + k, hk⟩) ∈ powerContamClosure n m (zigZagPath n m hn) := by
    intro k
    induction k with
    | zero =>
      intro hk i
      simpa using hfirst (n - 1) (by omega) i
    | succ k ih =>
      intro hk i
      have hprev : ∀ r : Fin n,
          (r, ⟨n - 1 + k, by omega⟩) ∈ powerContamClosure n m (zigZagPath n m hn) :=
        ih (by omega)
      have hcell : ∃ r : Fin n,
          (r, ⟨n - 1 + k + 1, hk⟩) ∈ powerContamClosure n m (zigZagPath n m hn) :=
        ⟨zigZagRow n hn (n - 1 + k + 1),
          subset_powerContamClosure _ (by rw [mem_zigZagPath])⟩
      exact col_subset_closure_of_prev_col_full hk hprev hcell i
  rw [isPowerContaminatingSet_iff_forall]
  rintro ⟨i, j⟩
  by_cases hj : j.val < n
  · exact hfirst j.val hj i
  · have hcol := hright (j.val - (n - 1)) (by omega) i
    convert hcol using 2
    exact Fin.ext (by simp; omega)

end Papers.arxiv_2509_12756
