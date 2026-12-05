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

public import Papers.arxiv_2507_22981.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.HookContent

/-!
# Dimension Formula for Young Diagram Pairs

This module formalizes Section 4.1 of *An $N$-independent tensor decomposition for
$\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl, and Bernanda
Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.YoungDiagramPair.pairDimension`: King's $N$-dependent rational
  dimension formula $D_{(\overline{\rho}, \sigma)}(N)$ expressed as a product over cells of
  $\sigma$ and $\rho$.
* `Papers.arxiv_2507_22981.YoungDiagramPair.pairDimension_bot_left` and
  `pairDimension_bot_right`: specialization to purely ordinary $(\emptyset, \sigma)$ and purely
  barred $(\overline{\rho}, \emptyset)$ pairs.
* `Papers.arxiv_2507_22981.YoungDiagramPair.pairDimension_eq_weylDimension` and
  `pairDimension_eq_weylDimension_toYoungDiagram`: equality with the Weyl dimension of
  `P.toDominantWeight N hN` and `P.toYoungDiagram N` for all $N \ge N_{\min}(P)$.
* `Papers.arxiv_2507_22981.YoungDiagramPair.pairDimension_example_four_five`: concrete check
  evaluating $D_{(\overline{(2, 1)}, (1, 1))}(N)$ at $N = 4$ (`60`) and $N = 5$ (`280`).

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`), Section 4.1 (eq. 4.3):
  `YoungDiagramPair.pairDimension`, `YoungDiagramPair.pairDimension_bot_left`,
  `YoungDiagramPair.pairDimension_bot_right`, `YoungDiagramPair.pairDimension_eq_weylDimension`,
  `YoungDiagramPair.pairDimension_eq_weylDimension_toYoungDiagram`,
  `YoungDiagramPair.pairDimension_example_four_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

namespace YoungDiagramPair

/-! ### Dimension formula for Young diagram pairs (Section 4.1) -/

/-- **King's rational dimension polynomial $D_{(\overline{\rho}, \sigma)}(N)$** (Section 4.1,
eq. 4.3, converted from the paper's 1-indexed coordinates $(i, j) \in \sigma$,
$(k, \ell) \in \rho$ to Mathlib's 0-indexed coordinates $(i, j) \in \sigma.\text{cells}$,
$(k, \ell) \in \rho.\text{cells}$):
$$D_{(\overline{\rho}, \sigma)}(N) =
  \left(\prod_{(i, j) \in \sigma}
    \frac{N - 1 - i - j + \sigma_i + \rho_j}{\sigma_i + \sigma'_j - i - j - 1}\right)
  \left(\prod_{(k, \ell) \in \rho}
    \frac{N + 1 + k + \ell - \sigma'_k - \rho'_\ell}{\rho_k + \rho'_\ell - k - \ell - 1}\right).$$
Note that for 0-indexed $(i, j) \in \sigma$, the denominator is `σ.hookLength (i, j)`, and
converting 1-indexed $(i_1, j_1) = (i + 1, j + 1)$ gives
$N + 1 - (i + 1) - (j + 1) + \sigma_i + \rho_j = N - 1 - i - j + \sigma_i + \rho_j$, and
$N - 1 + (k + 1) + (\ell + 1) - \sigma'_k - \rho'_\ell = N + 1 + k + \ell - \sigma'_k - \rho'_\ell$.
-/
noncomputable def pairDimension (P : YoungDiagramPair) (N : ℚ) : ℚ :=
  (∏ c ∈ P.ordinary.cells,
      (N - 1 - c.1 - c.2 + P.ordinary.rowLen c.1 + P.barred.rowLen c.2) /
        (P.ordinary.hookLength c : ℚ)) *
    (∏ c ∈ P.barred.cells,
      (N + 1 + c.1 + c.2 - P.ordinary.colLen c.1 - P.barred.colLen c.2) /
        (P.barred.hookLength c : ℚ))

theorem pairDimension_def (P : YoungDiagramPair) (N : ℚ) :
    P.pairDimension N =
      (∏ c ∈ P.ordinary.cells,
          (N - 1 - c.1 - c.2 + P.ordinary.rowLen c.1 + P.barred.rowLen c.2) /
            (P.ordinary.hookLength c : ℚ)) *
        (∏ c ∈ P.barred.cells,
          (N + 1 + c.1 + c.2 - P.ordinary.colLen c.1 - P.barred.colLen c.2) /
            (P.barred.hookLength c : ℚ)) := by
  rfl

@[simp]
theorem pairDimension_trivial (N : ℚ) : trivial.pairDimension N = 1 := by
  simp [pairDimension_def]

/-- When $\rho = \emptyset$, `pairDimension` reduces to the ordinary hook-content formula
$\prod_{(i, j) \in \sigma} \frac{N + j - i}{h_\sigma(i, j)}$ via the row-reversal permutation
$j \mapsto \sigma_i - 1 - j$ in each row $i$. -/
theorem pairDimension_bot_left (σ : YoungDiagram) (N : ℚ) :
    (⟨⊥, σ⟩ : YoungDiagramPair).pairDimension N =
      ∏ c ∈ σ.cells, (N + c.2 - c.1) / (σ.hookLength c : ℚ) := by
  rw [pairDimension_def]
  simp only [YoungDiagram.cells_bot, prod_empty, mul_one, YoungDiagram.rowLen_bot, Nat.cast_zero,
    add_zero]
  rw [prod_div_distrib, prod_div_distrib]
  congr 1
  rw [σ.prod_cells_eq_prod_range le_rfl, σ.prod_cells_eq_prod_range le_rfl]
  refine prod_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj' : j < σ.rowLen i := mem_range.mp hj
  have h1 : 1 ≤ σ.rowLen i := by omega
  have h2 : j ≤ σ.rowLen i - 1 := by omega
  rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
  ring

/-- For a purely barred pair $(\overline{\rho}, \emptyset)$ and $N \ge \ell(\rho)$,
`pairDimension` equals the Weyl dimension of $\overline{\rho}$ (and of $\rho$). -/
theorem pairDimension_bot_right {N : ℕ} (ρ : YoungDiagram) (hN : ρ.colLen 0 ≤ N) :
    (⟨ρ, ⊥⟩ : YoungDiagramPair).pairDimension (N : ℚ) =
      (weylDimension (weightOfShape N ρ) : ℚ) := by
  rw [weylDimension_weightOfShape_eq_prod_div hN, pairDimension_def]
  simp only [YoungDiagram.cells_bot, prod_empty, one_mul, YoungDiagram.colLen_bot, Nat.cast_zero,
    sub_zero]
  rw [prod_div_distrib, prod_div_distrib]
  have htr : ∀ f : ℕ × ℕ → ℚ, ∏ c ∈ ρ.cells, f c = ∏ c ∈ ρ.transpose.cells, f c.swap := by
    intro f
    refine Finset.prod_bij (fun c _ ↦ c.swap) ?_ ?_ ?_ ?_
    · intro c hc; simpa using hc
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro b hb; exact ⟨b.swap, by simpa using hb, Prod.swap_swap b⟩
    · intro _ _; rfl
  congr 1
  rw [htr, htr, ρ.transpose.prod_cells_eq_prod_range le_rfl,
    ρ.transpose.prod_cells_eq_prod_range le_rfl]
  refine prod_congr rfl fun l _ ↦ ?_
  simp only [Prod.swap_prod_mk, YoungDiagram.rowLen_transpose]
  conv_lhs => rw [← prod_range_reflect]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk' : k < ρ.colLen l := mem_range.mp hk
  have h1 : 1 ≤ ρ.colLen l := by omega
  have h2 : k ≤ ρ.colLen l - 1 := by omega
  rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
  ring

private theorem prod_row_telescope_ord (R : ℚ) (L a : ℕ) :
    (∏ j ∈ range L, (R + j)) * (∏ j ∈ range a, (R + L + j)) =
      (∏ j ∈ range L, (R + a + j)) * (∏ j ∈ range a, (R + j)) := by
  have h1 : (∏ j ∈ range L, (R + j)) * (∏ j ∈ range a, (R + L + j)) =
      ∏ j ∈ range (L + a), (R + j) := by
    rw [prod_range_add]
    congr 1; refine prod_congr rfl fun j _ ↦ ?_; push_cast; ring
  have h2 : (∏ j ∈ range a, (R + j)) * (∏ j ∈ range L, (R + a + j)) =
      ∏ j ∈ range (a + L), (R + j) := by
    rw [prod_range_add]
    congr 1; refine prod_congr rfl fun j _ ↦ ?_; push_cast; ring
  rw [h1, mul_comm, h2, Nat.add_comm]

/-- Lattice boundary-walk partition of a Young diagram `σ`: for `σ.colLen 0 ≤ M` and any column
cutoff `k₀`, the shifted row lengths `σ_i + M - 1 - i` for `σ'_{k₀} ≤ i < M` together with the
shifted column complements `M + k - σ'_k` for `0 ≤ k < k₀` are pairwise distinct and partition
`{0, …, M + k₀ - σ'_{k₀} - 1}`. -/
private theorem image_boundary_walk_union {σ : YoungDiagram} {M : ℕ} (hM : σ.colLen 0 ≤ M)
    (k₀ : ℕ) :
    ((Ico (σ.colLen k₀) M).image fun i ↦ σ.rowLen i + (M - 1 - i)) ∪
      ((range k₀).image fun k ↦ M + k - σ.colLen k) =
      range (M + k₀ - σ.colLen k₀) := by
  have hcol_le : ∀ k, σ.colLen k ≤ M := fun k ↦ (σ.colLen_anti 0 k (Nat.zero_le _)).trans hM
  have hrow_le_k₀ : ∀ i ≥ σ.colLen k₀, σ.rowLen i ≤ k₀ := fun i hi ↦
    not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr
      (by rw [YoungDiagram.mem_iff_lt_colLen]; omega))
  have hinj1 : Set.InjOn (fun i ↦ σ.rowLen i + (M - 1 - i)) ↑(Ico (σ.colLen k₀) M) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [coe_Ico, Set.mem_Ico] at hi₁ hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := σ.rowLen_anti i₁ i₂ hlt.le; dsimp only at heq; omega
    · rfl
    · have := σ.rowLen_anti i₂ i₁ hgt.le; dsimp only at heq; omega
  have hinj2 : Set.InjOn (fun k ↦ M + k - σ.colLen k) ↑(range k₀) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [coe_range, Set.mem_Iio] at hk₁ hk₂
    have hc1 := hcol_le k₁
    have hc2 := hcol_le k₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have := σ.colLen_anti k₁ k₂ hlt.le; dsimp only at heq; omega
    · rfl
    · have := σ.colLen_anti k₂ k₁ hgt.le; dsimp only at heq; omega
  have hdisj : Disjoint ((Ico (σ.colLen k₀) M).image fun i ↦ σ.rowLen i + (M - 1 - i))
      ((range k₀).image fun k ↦ M + k - σ.colLen k) := by
    simp only [disjoint_left, mem_image, mem_Ico, mem_range]
    rintro m ⟨i, ⟨hi_ge, hi_lt⟩, rfl⟩ ⟨k, hk, heq⟩
    have hc := hcol_le k
    by_cases hmem : (i, k) ∈ σ
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    · have := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hmem)
      have := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hmem)
      omega
  refine eq_of_subset_of_card_le ?_ ?_
  · intro m hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      obtain ⟨hi_ge, hi_lt⟩ := mem_Ico.mp hi
      have hr := hrow_le_k₀ i hi_ge
      exact mem_range.mpr (by omega)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
      have hk' : k < k₀ := mem_range.mp hk
      have hc := σ.colLen_anti k k₀ hk'.le
      have hc0 := hcol_le k
      exact mem_range.mpr (by omega)
  · have hc0 := hcol_le k₀
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj1, card_image_of_injOn hinj2,
      Nat.card_Ico, card_range, card_range]
    omega

/-- Multiplicative boundary-walk telescoping identity for adding a corner at row `k₀` to `ρ`. -/
private theorem prod_boundary_walk_shift {σ : YoungDiagram} {M : ℕ} (hM : σ.colLen 0 ≤ M)
    (k₀ : ℕ) (Y : ℚ) :
    (Y - M) * (∏ i ∈ Ico (σ.colLen k₀) M, (Y - i + σ.rowLen i)) *
        (∏ k ∈ range k₀, (Y + 1 + k - σ.colLen k)) =
      (∏ i ∈ Ico (σ.colLen k₀) M, (Y - 1 - i + σ.rowLen i)) *
        (∏ k ∈ range (k₀ + 1), (Y + k - σ.colLen k)) := by
  have hcol_le : ∀ k, σ.colLen k ≤ M := fun k ↦ (σ.colLen_anti 0 k (Nat.zero_le _)).trans hM
  have hinj1 : Set.InjOn (fun i ↦ σ.rowLen i + (M - 1 - i)) ↑(Ico (σ.colLen k₀) M) := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [coe_Ico, Set.mem_Ico] at hi₁ hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := σ.rowLen_anti i₁ i₂ hlt.le; dsimp only at heq; omega
    · rfl
    · have := σ.rowLen_anti i₂ i₁ hgt.le; dsimp only at heq; omega
  have hinj2 : Set.InjOn (fun k ↦ M + k - σ.colLen k) ↑(range k₀) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [coe_range, Set.mem_Iio] at hk₁ hk₂
    have hc1 := hcol_le k₁
    have hc2 := hcol_le k₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have := σ.colLen_anti k₁ k₂ hlt.le; dsimp only at heq; omega
    · rfl
    · have := σ.colLen_anti k₂ k₁ hgt.le; dsimp only at heq; omega
  have hdisj : Disjoint ((Ico (σ.colLen k₀) M).image fun i ↦ σ.rowLen i + (M - 1 - i))
      ((range k₀).image fun k ↦ M + k - σ.colLen k) := by
    simp only [disjoint_left, mem_image, mem_Ico, mem_range]
    rintro m ⟨i, ⟨hi_ge, hi_lt⟩, rfl⟩ ⟨k, hk, heq⟩
    have hc := hcol_le k
    by_cases hmem : (i, k) ∈ σ
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    · have := not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hmem)
      have := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hmem)
      omega
  set L := M + k₀ - σ.colLen k₀
  have hpart := image_boundary_walk_union hM k₀
  have hprod_S : ∀ Z : ℚ,
      (∏ i ∈ Ico (σ.colLen k₀) M, (Z - i + σ.rowLen i)) *
        (∏ k ∈ range k₀, (Z + 1 + k - σ.colLen k)) =
      ∏ m ∈ range L, (Z - M + 1 + m) := by
    intro Z
    rw [← hpart, prod_union hdisj, prod_image hinj1, prod_image hinj2]
    refine congrArg₂ _ (prod_congr rfl fun i hi ↦ ?_) (prod_congr rfl fun k _ ↦ ?_)
    · obtain ⟨_, hi_lt⟩ := mem_Ico.mp hi
      have h1 : 1 ≤ M := by omega
      have h2 : i ≤ M - 1 := by omega
      push_cast [Nat.cast_sub h2, Nat.cast_sub h1]
      ring
    · have hc := hcol_le k
      have hsub : σ.colLen k ≤ M + k := by omega
      push_cast [Nat.cast_sub hsub]
      ring
  have htel : (Y - M) * (∏ m ∈ range L, (Y - M + 1 + m)) =
      (∏ m ∈ range L, ((Y - 1) - M + 1 + m)) * (Y + k₀ - σ.colLen k₀) := by
    have hL1 : (Y - M) * (∏ m ∈ range L, (Y - M + 1 + m)) =
        ∏ m ∈ range (L + 1), (Y - M + m) := by
      rw [mul_comm, Nat.add_comm L 1, prod_range_add, prod_range_one]
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine prod_congr rfl fun m _ ↦ ?_
      ring
    have hL2 : (∏ m ∈ range L, ((Y - 1) - M + 1 + m)) * (Y + k₀ - σ.colLen k₀) =
        ∏ m ∈ range (L + 1), (Y - M + m) := by
      have hc0 := hcol_le k₀
      have hsub : σ.colLen k₀ ≤ M + k₀ := by omega
      rw [prod_range_succ]
      refine congrArg₂ _ (prod_congr rfl fun m _ ↦ by ring) ?_
      dsimp [L]
      rw [Nat.cast_sub hsub]
      push_cast; ring
    rw [hL1, hL2]
  calc
    (Y - M) * (∏ i ∈ Ico (σ.colLen k₀) M, (Y - i + σ.rowLen i)) *
        (∏ k ∈ range k₀, (Y + 1 + k - σ.colLen k))
      = (Y - M) * ((∏ i ∈ Ico (σ.colLen k₀) M, (Y - i + σ.rowLen i)) *
          (∏ k ∈ range k₀, (Y + 1 + k - σ.colLen k))) := by ring
    _ = (Y - M) * (∏ m ∈ range L, (Y - M + 1 + m)) := by rw [hprod_S Y]
    _ = (∏ m ∈ range L, ((Y - 1) - M + 1 + m)) * (Y + k₀ - σ.colLen k₀) := htel
    _ = ((∏ i ∈ Ico (σ.colLen k₀) M, ((Y - 1) - i + σ.rowLen i)) *
          (∏ k ∈ range k₀, ((Y - 1) + 1 + k - σ.colLen k))) * (Y + k₀ - σ.colLen k₀) := by
        rw [← hprod_S (Y - 1)]
    _ = (∏ i ∈ Ico (σ.colLen k₀) M, (Y - 1 - i + σ.rowLen i)) *
          ((∏ k ∈ range k₀, (Y + k - σ.colLen k)) * (Y + k₀ - σ.colLen k₀)) := by
        have h1 : (∏ i ∈ Ico (σ.colLen k₀) M, ((Y - 1) - i + σ.rowLen i)) =
            ∏ i ∈ Ico (σ.colLen k₀) M, (Y - 1 - i + σ.rowLen i) :=
          prod_congr rfl fun _ _ ↦ by ring
        have h2 : (∏ k ∈ range k₀, ((Y - 1) + 1 + k - σ.colLen k)) =
            ∏ k ∈ range k₀, (Y + k - σ.colLen k) :=
          prod_congr rfl fun _ _ ↦ by ring
        rw [h1, h2, mul_assoc]
    _ = (∏ i ∈ Ico (σ.colLen k₀) M, (Y - 1 - i + σ.rowLen i)) *
          (∏ k ∈ range (k₀ + 1), (Y + k - σ.colLen k)) := by
        rw [prod_range_succ]

/-- Core polynomial cross-term identity underlying King's dimension formula: for any `M ≥ ℓ(σ)`
and `q ≥ ℓ(ρ)` with `N = M + q`, the mixed `(M × q)` Weyl numerator factors reorganize into the
ordinary-hook and barred-hook shifted content products. -/
private theorem prod_cross_pair_identity (σ ρ : YoungDiagram) {M q : ℕ}
    (hM : σ.colLen 0 ≤ M) (hq : ρ.colLen 0 ≤ q) :
    (∏ c ∈ σ.cells, ((M : ℚ) + c.2 - c.1)) *
      (∏ c ∈ ρ.cells, ((q : ℚ) + c.2 - c.1)) *
      (∏ i ∈ range M, ∏ k ∈ range q,
        ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ.rowLen k)) =
    (∏ c ∈ σ.cells,
        ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ.rowLen c.2)) *
      (∏ c ∈ ρ.cells,
        ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ.colLen c.2)) *
      (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) := by
  suffices hgen : ∀ n : ℕ, ∀ ρ : YoungDiagram, ρ.card = n → ρ.colLen 0 ≤ q →
      (∏ c ∈ σ.cells, ((M : ℚ) + c.2 - c.1)) *
        (∏ c ∈ ρ.cells, ((q : ℚ) + c.2 - c.1)) *
        (∏ i ∈ range M, ∏ k ∈ range q,
          ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ.rowLen k)) =
      (∏ c ∈ σ.cells,
          ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ.rowLen c.2)) *
        (∏ c ∈ ρ.cells,
          ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ.colLen c.2)) *
        (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) from
    hgen ρ.card ρ rfl hq
  intro n
  induction n with
  | zero =>
    intro ρ hcard _
    have hρ : ρ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hcard)
    subst hρ
    simp only [YoungDiagram.cells_bot, prod_empty, mul_one, YoungDiagram.rowLen_bot, Nat.cast_zero,
      add_zero]
    rw [σ.prod_cells_eq_prod_range hM, σ.prod_cells_eq_prod_range hM,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hrev_ord :
        (∏ j ∈ range (σ.rowLen i), ((M + q : ℚ) - 1 - i - j + σ.rowLen i)) =
        ∏ j ∈ range (σ.rowLen i), ((M : ℚ) - i + q + j) := by
      conv_lhs => rw [← prod_range_reflect]
      refine prod_congr rfl fun j hj ↦ ?_
      have hj' : j < σ.rowLen i := mem_range.mp hj
      have h1 : 1 ≤ σ.rowLen i := by omega
      have h2 : j ≤ σ.rowLen i - 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]; ring
    have hrev_q1 :
        (∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k + σ.rowLen i)) =
        ∏ k ∈ range q, ((M : ℚ) - i + σ.rowLen i + k) := by
      conv_lhs => rw [← prod_range_reflect]
      refine prod_congr rfl fun k hk ↦ ?_
      have hk' : k < q := mem_range.mp hk
      have h1 : 1 ≤ q := by omega
      have h2 : k ≤ q - 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]; ring
    have hrev_q2 :
        (∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) =
        ∏ k ∈ range q, ((M : ℚ) - i + k) := by
      conv_lhs => rw [← prod_range_reflect]
      refine prod_congr rfl fun k hk ↦ ?_
      have hk' : k < q := mem_range.mp hk
      have h1 : 1 ≤ q := by omega
      have h2 : k ≤ q - 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]; ring
    dsimp only
    rw [hrev_ord, hrev_q1, hrev_q2]
    have htel := prod_row_telescope_ord ((M : ℚ) - i) (σ.rowLen i) q
    refine (congrArg₂ _ (prod_congr rfl fun _ _ ↦ by ring)
      (prod_congr rfl fun _ _ ↦ by ring)).trans
      (htel.trans (congrArg₂ _ (prod_congr rfl fun _ _ ↦ by ring)
        (prod_congr rfl fun _ _ ↦ by ring)))
  | succ n ih =>
    intro ρ hcard hq_ρ
    obtain ⟨⟨k₀, l₀⟩, hcorner⟩ := ρ.exists_isCorner (by omega)
    set ρ' := ρ.erase (k₀, l₀)
    have hcard' : ρ'.card = n := by have hc := hcorner.card_erase; dsimp only [ρ']; omega
    have hq_ρ' : ρ'.colLen 0 ≤ q := (YoungDiagram.colLen_le_of_le (ρ.erase_le _) 0).trans hq_ρ
    have hk₀_lt : k₀ < q := (hcorner.fst_lt_colLen_zero).trans_le hq_ρ
    have hrow_k₀ : ρ.rowLen k₀ = l₀ + 1 := by simpa using hcorner.rowLen_eq_snd_add_one
    have hcol_l₀ : ρ.colLen l₀ = k₀ + 1 := by simpa using hcorner.colLen_eq_fst_add_one
    have hrow_erase : ∀ k, ρ'.rowLen k = if k₀ = k then l₀ else ρ.rowLen k := by
      intro k
      have hr := hcorner.rowLen_erase (i := k); dsimp only at hr; rw [hr]
      split_ifs with hk
      · subst hk; omega
      · rfl
    have hcol_erase : ∀ l, ρ'.colLen l = if l₀ = l then k₀ else ρ.colLen l := by
      intro l
      have hc := hcorner.colLen_erase (j := l); dsimp only at hc; rw [hc]
      split_ifs with hl
      · subst hl; omega
      · rfl
    have hcells : ρ.cells = insert (k₀, l₀) ρ'.cells := by
      rw [hcorner.cells_erase, Finset.insert_erase hcorner.mem]
    have hnotmem : (k₀, l₀) ∉ ρ'.cells := YoungDiagram.notMem_erase
    have hρ_num :
        (∏ c ∈ ρ.cells, ((q : ℚ) + c.2 - c.1)) =
        (∏ c ∈ ρ'.cells, ((q : ℚ) + c.2 - c.1)) * ((q : ℚ) + l₀ - k₀) := by
      rw [hcells, prod_insert hnotmem, mul_comm]
    have hcross_step :
        (∏ i ∈ range M, ∏ k ∈ range q,
          ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ.rowLen k)) *
        (∏ i ∈ range M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) =
        (∏ i ∈ range M, ∏ k ∈ range q,
          ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ'.rowLen k)) *
        (∏ i ∈ range M, ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← prod_erase_mul _ _ (mem_range.mpr hk₀_lt)]
      conv_rhs => rw [← prod_erase_mul (range q) _ (mem_range.mpr hk₀_lt)]
      have heq_rest :
          (∏ k ∈ (range q).erase k₀,
            ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ.rowLen k)) =
          ∏ k ∈ (range q).erase k₀,
            ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ'.rowLen k) := by
        refine prod_congr rfl fun k hk ↦ ?_
        have hne : k₀ ≠ k := (mem_erase.mp hk).1.symm
        rw [hrow_erase, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [heq_rest, hrow_k₀, hrow_erase, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      push_cast; ring
    have hcol_k₀_le : σ.colLen k₀ ≤ M := (σ.colLen_anti 0 k₀ (Nat.zero_le _)).trans hM
    have htr : ∀ (μ : YoungDiagram) (f : ℕ × ℕ → ℚ),
        ∏ c ∈ μ.cells, f c = ∏ c ∈ μ.transpose.cells, f c.swap := by
      intro μ f
      refine Finset.prod_bij (fun c _ ↦ c.swap) (fun c hc ↦ by simpa using hc)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun b hb ↦ ⟨b.swap, by simpa using hb, Prod.swap_swap b⟩) (fun _ _ ↦ rfl)
    have hord_step :
        (∏ c ∈ σ.cells,
          ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ.rowLen c.2)) *
        (∏ i ∈ range (σ.colLen k₀),
          ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) =
        (∏ c ∈ σ.cells,
          ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ'.rowLen c.2)) *
        (∏ i ∈ range (σ.colLen k₀),
          ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) := by
      rw [htr σ, htr σ]
      set K := max (σ.transpose.colLen 0) (k₀ + 1)
      have hK_le : σ.transpose.colLen 0 ≤ K := le_max_left _ _
      have hk₀_K : k₀ ∈ range K :=
        mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _))
      have hsplit_σ : ∀ (g : ℕ → ℕ → ℚ),
          (∏ c ∈ σ.transpose.cells, g c.swap.1 c.swap.2) =
            (∏ i ∈ range (σ.colLen k₀), g i k₀) *
              ∏ j ∈ (range K).erase k₀, ∏ i ∈ range (σ.colLen j), g i j := by
        intro g
        rw [σ.transpose.prod_cells_eq_prod_range hK_le, ← prod_erase_mul _ _ hk₀_K]
        simp only [Prod.swap_prod_mk, YoungDiagram.rowLen_transpose]
        ring
      rw [hsplit_σ (fun i j ↦ (M + q : ℚ) - 1 - i - j + σ.rowLen i + ρ.rowLen j),
        hsplit_σ (fun i j ↦ (M + q : ℚ) - 1 - i - j + σ.rowLen i + ρ'.rowLen j)]
      have heq_cols :
          (∏ j ∈ (range K).erase k₀, ∏ i ∈ range (σ.colLen j),
            ((M + q : ℚ) - 1 - i - j + σ.rowLen i + ρ.rowLen j)) =
          ∏ j ∈ (range K).erase k₀, ∏ i ∈ range (σ.colLen j),
            ((M + q : ℚ) - 1 - i - j + σ.rowLen i + ρ'.rowLen j) := by
        refine prod_congr rfl fun j hj ↦ prod_congr rfl fun i _ ↦ ?_
        have hne : k₀ ≠ j := (mem_erase.mp hj).1.symm
        rw [hrow_erase, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [heq_cols, hrow_k₀, hrow_erase, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have h1 : (∏ x ∈ range (σ.colLen k₀),
          ((M + q : ℚ) - 1 - x - k₀ + σ.rowLen x + ↑(l₀ + 1))) =
          ∏ x ∈ range (σ.colLen k₀), ((M + q : ℚ) - x - k₀ + σ.rowLen x + l₀) :=
        prod_congr rfl fun _ _ ↦ by push_cast; ring
      rw [h1]; ring
    have hbar_step :
        (∏ c ∈ ρ.cells,
          ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ.colLen c.2)) *
        (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀)) =
        (∏ c ∈ ρ'.cells,
          ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ'.colLen c.2)) *
        (∏ k ∈ range (k₀ + 1), ((M + q : ℚ) + k + l₀ - σ.colLen k - k₀)) := by
      rw [htr ρ, htr ρ']
      set L := max (ρ.transpose.colLen 0) (l₀ + 1)
      have hL_ρ : ρ.transpose.colLen 0 ≤ L := le_max_left _ _
      have hL_ρ' : ρ'.transpose.colLen 0 ≤ L :=
        (YoungDiagram.colLen_le_of_le (YoungDiagram.transpose_mono (ρ.erase_le _)) 0).trans hL_ρ
      rw [ρ.transpose.prod_cells_eq_prod_range hL_ρ, ρ'.transpose.prod_cells_eq_prod_range hL_ρ']
      have hl₀_L : l₀ ∈ range L :=
        mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self l₀) (le_max_right _ _))
      rw [← prod_erase_mul _ _ hl₀_L]
      conv_rhs => rw [← prod_erase_mul (range L) _ hl₀_L]
      simp only [Prod.swap_prod_mk, YoungDiagram.rowLen_transpose]
      have heq_cols :
          (∏ l ∈ (range L).erase l₀, ∏ k ∈ range (ρ.colLen l),
            ((M + q : ℚ) + 1 + k + l - σ.colLen k - ρ.colLen l)) =
          ∏ l ∈ (range L).erase l₀, ∏ k ∈ range (ρ'.colLen l),
            ((M + q : ℚ) + 1 + k + l - σ.colLen k - ρ'.colLen l) := by
        refine prod_congr rfl fun l hl ↦ ?_
        have hne : l₀ ≠ l := (mem_erase.mp hl).1.symm
        rw [hcol_erase, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      rw [heq_cols, hcol_l₀, hcol_erase, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have h1 : (∏ k ∈ range (k₀ + 1),
          ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - ↑(k₀ + 1))) =
          ∏ k ∈ range (k₀ + 1), ((M + q : ℚ) + k + l₀ - σ.colLen k - k₀) :=
        prod_congr rfl fun _ _ ↦ by push_cast; ring
      rw [h1]; ring
    have hnz_cross :
        (∏ i ∈ range M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
      have hi' : i < M := mem_range.mp hi
      have hlt : (i : ℚ) + k₀ + 1 < (M : ℚ) + q := by
        have : i + k₀ + 1 < M + q := by omega
        exact_mod_cast this
      have hge0 : (0 : ℚ) ≤ (σ.rowLen i : ℚ) + l₀ := by positivity
      exact ne_of_gt (by linarith)
    have hnz_bar :
        (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      have hk' : k < k₀ := mem_range.mp hk
      have hc : σ.colLen k ≤ M := (σ.colLen_anti 0 k (Nat.zero_le _)).trans hM
      have hle : (σ.colLen k : ℚ) + k₀ ≤ (M : ℚ) + q := by
        have : σ.colLen k + k₀ ≤ M + q := by omega
        exact_mod_cast this
      have hge0 : (0 : ℚ) ≤ (k : ℚ) + l₀ := by positivity
      exact ne_of_gt (by linarith)
    have hih := ih ρ' hcard' hq_ρ'
    have hsplit_M1 :
        (∏ i ∈ range M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) =
        (∏ i ∈ range (σ.colLen k₀), ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) *
        (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) := by
      rw [← prod_range_mul_prod_Ico _ hcol_k₀_le]
    have hsplit_M2 :
        (∏ i ∈ range M, ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) =
        (∏ i ∈ range (σ.colLen k₀), ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) *
        (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) := by
      rw [← prod_range_mul_prod_Ico _ hcol_k₀_le]
    have hwalk := prod_boundary_walk_shift hM k₀ ((M + q : ℚ) + l₀ - k₀)
    have hwalk' :
        ((q : ℚ) + l₀ - k₀) *
          (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) *
          (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀)) =
        (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) *
          (∏ k ∈ range (k₀ + 1), ((M + q : ℚ) + k + l₀ - σ.colLen k - k₀)) := by
      refine (congrArg₂ _ (congrArg₂ _ (by ring)
        (prod_congr rfl fun _ _ ↦ by ring))
        (prod_congr rfl fun _ _ ↦ by ring)).trans
        (hwalk.trans (congrArg₂ _ (prod_congr rfl fun _ _ ↦ by ring)
          (prod_congr rfl fun _ _ ↦ by ring)))
    apply mul_right_cancel₀ (mul_ne_zero hnz_cross hnz_bar)
    calc
      (∏ c ∈ σ.cells, ((M : ℚ) + c.2 - c.1)) *
          (∏ c ∈ ρ.cells, ((q : ℚ) + c.2 - c.1)) *
          (∏ i ∈ range M, ∏ k ∈ range q,
            ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ.rowLen k)) *
          ((∏ i ∈ range M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) *
            (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀)))
        = (∏ c ∈ σ.cells, ((M : ℚ) + c.2 - c.1)) *
          (∏ c ∈ ρ'.cells, ((q : ℚ) + c.2 - c.1)) *
          ((∏ i ∈ range M, ∏ k ∈ range q,
              ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ.rowLen k)) *
            (∏ i ∈ range M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀))) *
          (((q : ℚ) + l₀ - k₀) *
            (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀))) := by
          rw [hρ_num]; ring
      _ = (∏ c ∈ σ.cells, ((M : ℚ) + c.2 - c.1)) *
          (∏ c ∈ ρ'.cells, ((q : ℚ) + c.2 - c.1)) *
          (∏ i ∈ range M, ∏ k ∈ range q,
            ((M + q : ℚ) - 1 - i - k + σ.rowLen i + ρ'.rowLen k)) *
          ((∏ i ∈ range (σ.colLen k₀), ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) *
            (((q : ℚ) + l₀ - k₀) *
              (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) *
              (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀)))) := by
          rw [hcross_step, hsplit_M2]; ring
      _ = ((∏ c ∈ σ.cells,
              ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ'.rowLen c.2)) *
            (∏ c ∈ ρ'.cells,
              ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ'.colLen c.2)) *
            (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k))) *
          ((∏ i ∈ range (σ.colLen k₀), ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀)) *
            ((∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) *
              (∏ k ∈ range (k₀ + 1), ((M + q : ℚ) + k + l₀ - σ.colLen k - k₀)))) := by
          rw [hih, hwalk']
      _ = ((∏ c ∈ σ.cells,
              ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ'.rowLen c.2)) *
            (∏ i ∈ range (σ.colLen k₀), ((M + q : ℚ) - i - k₀ + σ.rowLen i + l₀))) *
          ((∏ c ∈ ρ'.cells,
              ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ'.colLen c.2)) *
            (∏ k ∈ range (k₀ + 1), ((M + q : ℚ) + k + l₀ - σ.colLen k - k₀))) *
          (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) *
          (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) := by
          ring
      _ = ((∏ c ∈ σ.cells,
              ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ.rowLen c.2)) *
            (∏ i ∈ range (σ.colLen k₀), ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀))) *
          ((∏ c ∈ ρ.cells,
              ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ.colLen c.2)) *
            (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀))) *
          (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) *
          (∏ i ∈ Ico (σ.colLen k₀) M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) := by
          rw [← hord_step, ← hbar_step]
      _ = (∏ c ∈ σ.cells,
              ((M + q : ℚ) - 1 - c.1 - c.2 + σ.rowLen c.1 + ρ.rowLen c.2)) *
            (∏ c ∈ ρ.cells,
              ((M + q : ℚ) + 1 + c.1 + c.2 - σ.colLen c.1 - ρ.colLen c.2)) *
            (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) *
            ((∏ i ∈ range M, ((M + q : ℚ) - 1 - i - k₀ + σ.rowLen i + l₀)) *
              (∏ k ∈ range k₀, ((M + q : ℚ) + 1 + k + l₀ - σ.colLen k - k₀))) := by
          rw [hsplit_M1]; ring

private theorem weylDimension_eq_prod_range_Ico {n : ℕ} (l : DominantWeight n) :
    (weylDimension l : ℚ) =
      ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n,
        ((if hi : i < n then (l.1 ⟨i, hi⟩ : ℚ) else 0) -
          (if hj : j < n then (l.1 ⟨j, hj⟩ : ℚ) else 0) + ((j : ℚ) - i)) / ((j : ℚ) - i) := by
  rw [weylDimension_eq_prod_prod_div, ← Fin.prod_univ_eq_prod_range
    (fun i ↦ ∏ j ∈ Ico (i + 1) n,
      ((if hi : i < n then (l.1 ⟨i, hi⟩ : ℚ) else 0) -
        (if hj : j < n then (l.1 ⟨j, hj⟩ : ℚ) else 0) + ((j : ℚ) - i)) / ((j : ℚ) - i)) n]
  refine prod_congr rfl fun i _ ↦ ?_
  have himg : (Ioi i).image Fin.val = Ico ((i : ℕ) + 1) n := by
    ext m
    simp only [mem_image, mem_Ioi, mem_Ico, Fin.lt_def]
    exact ⟨fun ⟨j, hj, hjm⟩ ↦ hjm ▸ ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2⟩, h1, rfl⟩⟩
  rw [← himg, prod_image (fun a _ b _ h ↦ Fin.ext h)]
  refine prod_congr rfl fun j _ ↦ ?_
  simp [i.isLt, j.isLt]

/-- Splitting `weylDimension_eq_prod_prod_div` on `P.toDominantWeight (M + q) hN` across the top
`M` indices and the reversed bottom `q` indices expresses `weylDimension` as the product of the
ordinary `GL(M)` Weyl dimension of `σ`, the `GL(q)` Weyl dimension of `ρ`, and the `(M × q)`
cross-root ratio. -/
private theorem weylDimension_toDominantWeight_split {P : YoungDiagramPair} {M q : ℕ}
    (hM : P.ordinary.colLen 0 ≤ M) (hq : P.barred.colLen 0 ≤ q) :
    (weylDimension (P.toDominantWeight (M + q)
        (by rw [minRank_def]; omega)) : ℚ) =
      (weylDimension (weightOfShape M P.ordinary) : ℚ) *
      (weylDimension (weightOfShape q P.barred) : ℚ) *
      (∏ i ∈ range M, ∏ k ∈ range q,
        (((M + q : ℚ) - 1 - i - k + P.ordinary.rowLen i + P.barred.rowLen k) /
          ((M + q : ℚ) - 1 - i - k))) := by
  have hN : P.minRank ≤ M + q := by rw [minRank_def]; omega
  rw [weylDimension_eq_prod_range_Ico (P.toDominantWeight (M + q) hN),
    weylDimension_eq_prod_range_Ico (weightOfShape M P.ordinary),
    weylDimension_eq_prod_range_Ico (weightOfShape q P.barred),
    ← prod_range_mul_prod_Ico _ (Nat.le_add_right M q)]
  have htop :
      (∏ i ∈ range M, ∏ j ∈ Ico (i + 1) (M + q),
        ((if hi : i < M + q then ((P.toDominantWeight (M + q) hN).1 ⟨i, hi⟩ : ℚ) else 0) -
          (if hj : j < M + q then ((P.toDominantWeight (M + q) hN).1 ⟨j, hj⟩ : ℚ) else 0) +
          ((j : ℚ) - i)) / ((j : ℚ) - i)) =
      (∏ i ∈ range M, ∏ j ∈ Ico (i + 1) M,
        ((if hi : i < M then ((weightOfShape M P.ordinary).1 ⟨i, hi⟩ : ℚ) else 0) -
          (if hj : j < M then ((weightOfShape M P.ordinary).1 ⟨j, hj⟩ : ℚ) else 0) +
          ((j : ℚ) - i)) / ((j : ℚ) - i)) *
      (∏ i ∈ range M, ∏ k ∈ range q,
        (((M + q : ℚ) - 1 - i - k + P.ordinary.rowLen i + P.barred.rowLen k) /
          ((M + q : ℚ) - 1 - i - k))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' : i < M := mem_range.mp hi
    have hi_N : i < M + q := by omega
    rw [← prod_Ico_consecutive _ (by omega : i + 1 ≤ M) (Nat.le_add_right M q)]
    refine congrArg₂ _ (prod_congr rfl fun j hj ↦ ?_) ?_
    · obtain ⟨_, hj_M⟩ := mem_Ico.mp hj
      have hj_N : j < M + q := by omega
      simp only [hi_N, hj_N, hi', hj_M, ↓reduceDIte, toDominantWeight_apply, weightOfShape_apply]
      rw [P.barred.rowLen_eq_zero_of_colLen_le (by omega : P.barred.colLen 0 ≤ M + q - 1 - i),
        P.barred.rowLen_eq_zero_of_colLen_le (by omega : P.barred.colLen 0 ≤ M + q - 1 - j)]
      simp
    · have heq_Ico : Ico M (M + q) = (range q).image (fun k ↦ M + (q - 1 - k)) := by
        ext j
        simp only [mem_Ico, mem_image, mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M + q - 1 - j, by omega, by omega⟩,
          fun ⟨k, hk, hjk⟩ ↦ hjk ▸ ⟨by omega, by omega⟩⟩
      rw [heq_Ico, prod_image (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [coe_range, Set.mem_Iio] at hk₁ hk₂; omega)]
      refine prod_congr rfl fun k hk ↦ ?_
      have hk' : k < q := mem_range.mp hk
      have hj_N : M + (q - 1 - k) < M + q := by omega
      simp only [hi_N, hj_N, ↓reduceDIte, toDominantWeight_apply]
      have hb_i : P.barred.rowLen (M + q - 1 - i) = 0 :=
        P.barred.rowLen_eq_zero_of_colLen_le (by omega)
      have ho_j : P.ordinary.rowLen (M + (q - 1 - k)) = 0 :=
        P.ordinary.rowLen_eq_zero_of_colLen_le (by omega)
      have hrev_k : M + q - 1 - (M + (q - 1 - k)) = k := by omega
      have h1 : 1 ≤ q := by omega
      have h2 : k ≤ q - 1 := by omega
      rw [hb_i, ho_j, hrev_k]
      push_cast [Nat.cast_sub h2, Nat.cast_sub h1]
      ring
  have hbot :
      (∏ i ∈ Ico M (M + q), ∏ j ∈ Ico (i + 1) (M + q),
        ((if hi : i < M + q then ((P.toDominantWeight (M + q) hN).1 ⟨i, hi⟩ : ℚ) else 0) -
          (if hj : j < M + q then ((P.toDominantWeight (M + q) hN).1 ⟨j, hj⟩ : ℚ) else 0) +
          ((j : ℚ) - i)) / ((j : ℚ) - i)) =
      ∏ k ∈ range q, ∏ l ∈ Ico (k + 1) q,
        ((if hk : k < q then ((weightOfShape q P.barred).1 ⟨k, hk⟩ : ℚ) else 0) -
          (if hl : l < q then ((weightOfShape q P.barred).1 ⟨l, hl⟩ : ℚ) else 0) +
          ((l : ℚ) - k)) / ((l : ℚ) - k) := by
    have heq_outer : Ico M (M + q) = (range q).image (fun l ↦ M + (q - 1 - l)) := by
      ext i
      simp only [mem_Ico, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M + q - 1 - i, by omega, by omega⟩,
        fun ⟨l, hl, hil⟩ ↦ hil ▸ ⟨by omega, by omega⟩⟩
    rw [heq_outer, prod_image (fun l₁ hl₁ l₂ hl₂ h ↦ by
      simp only [coe_range, Set.mem_Iio] at hl₁ hl₂; omega)]
    have hinner : ∀ l ∈ range q,
        (∏ j ∈ Ico (M + (q - 1 - l) + 1) (M + q),
          ((if hi : M + (q - 1 - l) < M + q then
              ((P.toDominantWeight (M + q) hN).1 ⟨M + (q - 1 - l), hi⟩ : ℚ) else 0) -
            (if hj : j < M + q then ((P.toDominantWeight (M + q) hN).1 ⟨j, hj⟩ : ℚ) else 0) +
            ((j : ℚ) - (M + (q - 1 - l) : ℕ))) / ((j : ℚ) - (M + (q - 1 - l) : ℕ))) =
        ∏ k ∈ range l,
          ((if hk : k < q then ((weightOfShape q P.barred).1 ⟨k, hk⟩ : ℚ) else 0) -
            (if hl : l < q then ((weightOfShape q P.barred).1 ⟨l, hl⟩ : ℚ) else 0) +
            ((l : ℚ) - k)) / ((l : ℚ) - k) := by
      intro l hl
      have hl' : l < q := mem_range.mp hl
      have hi_N : M + (q - 1 - l) < M + q := by omega
      have heq_j : Ico (M + (q - 1 - l) + 1) (M + q) =
          (range l).image (fun k ↦ M + (q - 1 - k)) := by
        ext j
        simp only [mem_Ico, mem_image, mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨M + q - 1 - j, by omega, by omega⟩,
          fun ⟨k, hk, hjk⟩ ↦ hjk ▸ ⟨by omega, by omega⟩⟩
      rw [heq_j, prod_image (fun k₁ hk₁ k₂ hk₂ h ↦ by
        simp only [coe_range, Set.mem_Iio] at hk₁ hk₂; omega)]
      refine prod_congr rfl fun k hk ↦ ?_
      have hk_l : k < l := mem_range.mp hk
      have hk_q : k < q := lt_trans hk_l hl'
      have hj_N : M + (q - 1 - k) < M + q := by omega
      simp only [hi_N, hj_N, hk_q, hl', ↓reduceDIte, toDominantWeight_apply, weightOfShape_apply]
      have ho_l : P.ordinary.rowLen (M + (q - 1 - l)) = 0 :=
        P.ordinary.rowLen_eq_zero_of_colLen_le (by omega)
      have ho_k : P.ordinary.rowLen (M + (q - 1 - k)) = 0 :=
        P.ordinary.rowLen_eq_zero_of_colLen_le (by omega)
      have hr_l : M + q - 1 - (M + (q - 1 - l)) = l := by omega
      have hr_k : M + q - 1 - (M + (q - 1 - k)) = k := by omega
      have h1 : 1 ≤ q := by omega
      have h2l : l ≤ q - 1 := by omega
      have h2k : k ≤ q - 1 := by omega
      rw [ho_l, ho_k, hr_l, hr_k]
      push_cast [Nat.cast_sub h2l, Nat.cast_sub h2k, Nat.cast_sub h1]
      ring
    rw [prod_congr rfl hinner]
    set F : ℕ → ℕ → ℚ := fun k l ↦
      ((if hk : k < q then ((weightOfShape q P.barred).1 ⟨k, hk⟩ : ℚ) else 0) -
        (if hl : l < q then ((weightOfShape q P.barred).1 ⟨l, hl⟩ : ℚ) else 0) +
        ((l : ℚ) - k)) / ((l : ℚ) - k)
    have hL : (∏ l ∈ range q, ∏ k ∈ range l, F k l) =
        ∏ l ∈ range q, ∏ k ∈ range q, (if k < l then F k l else 1) := by
      refine prod_congr rfl fun l hl ↦ ?_
      have hl' : l < q := mem_range.mp hl
      have hsub : (range q).filter (· < l) = range l := by
        ext k; simp only [mem_filter, mem_range]; omega
      rw [← prod_filter, hsub]
    have hR : (∏ k ∈ range q, ∏ l ∈ Ico (k + 1) q, F k l) =
        ∏ k ∈ range q, ∏ l ∈ range q, (if k < l then F k l else 1) := by
      refine prod_congr rfl fun k hk ↦ ?_
      have hk' : k < q := mem_range.mp hk
      have hsub : (range q).filter (k < ·) = Ico (k + 1) q := by
        ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [← prod_filter, hsub]
    exact (hL.trans (prod_comm.trans hR.symm))
  rw [htop, hbot]
  ring

/-- **King's rational dimension formula for Young diagram pairs** (Section 4.1, eq. 4.3):
for every Young diagram pair $P = (\overline{\rho}, \sigma)$ and every $N \ge N_{\min}(P)$,
`P.pairDimension (N : ℚ)` equals the Weyl dimension of `P.toDominantWeight N hN` (and of the
fixed-$N$ ordinary Young diagram `P.toYoungDiagram N`). -/
theorem pairDimension_eq_weylDimension {N : ℕ} (P : YoungDiagramPair) (hN : P.minRank ≤ N) :
    P.pairDimension (N : ℚ) = (weylDimension (P.toDominantWeight N hN) : ℚ) := by
  have hmin : P.barred.colLen 0 + P.ordinary.colLen 0 ≤ N := by rwa [minRank_def] at hN
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + P.barred.colLen 0 :=
    ⟨N - P.barred.colLen 0, by omega⟩
  set q := P.barred.colLen 0
  have hM : P.ordinary.colLen 0 ≤ M := by omega
  have hq : P.barred.colLen 0 ≤ q := le_rfl
  rw [weylDimension_toDominantWeight_split hM hq,
    weylDimension_weightOfShape_eq_prod_div hM, weylDimension_weightOfShape_eq_prod_div hq,
    pairDimension_def]
  change _ = _
  rw [Nat.cast_add M q]
  simp only [prod_div_distrib]
  have hnz_ord_hook : (∏ c ∈ P.ordinary.cells, (P.ordinary.hookLength c : ℚ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (ne_of_gt P.ordinary.prod_hookLength_pos)
  have hnz_bar_hook : (∏ c ∈ P.barred.cells, (P.barred.hookLength c : ℚ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact Nat.cast_ne_zero.mpr (ne_of_gt P.barred.prod_hookLength_pos)
  have hnz_cross : (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    have hi' : i < M := mem_range.mp hi
    have hk' : k < q := mem_range.mp hk
    have hlt : (i : ℚ) + k + 1 < (M : ℚ) + q := by
      have : i + k + 1 < M + q := by omega
      exact_mod_cast this
    exact ne_of_gt (by linarith)
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hnz_ord_hook hnz_bar_hook)
      (mul_ne_zero (mul_ne_zero hnz_ord_hook hnz_bar_hook) hnz_cross)]
  have hid := prod_cross_pair_identity P.ordinary P.barred hM hq
  calc
    (∏ x ∈ P.ordinary.cells,
        ((M + q : ℚ) - 1 - x.1 - x.2 + P.ordinary.rowLen x.1 + P.barred.rowLen x.2)) *
      (∏ x ∈ P.barred.cells,
        ((M + q : ℚ) + 1 + x.1 + x.2 - P.ordinary.colLen x.1 - P.barred.colLen x.2)) *
      ((∏ x ∈ P.ordinary.cells, (P.ordinary.hookLength x : ℚ)) *
        (∏ x ∈ P.barred.cells, (P.barred.hookLength x : ℚ)) *
        (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k)))
      = ((∏ x ∈ P.ordinary.cells,
            ((M + q : ℚ) - 1 - x.1 - x.2 + P.ordinary.rowLen x.1 + P.barred.rowLen x.2)) *
          (∏ x ∈ P.barred.cells,
            ((M + q : ℚ) + 1 + x.1 + x.2 - P.ordinary.colLen x.1 - P.barred.colLen x.2)) *
          (∏ i ∈ range M, ∏ k ∈ range q, ((M + q : ℚ) - 1 - i - k))) *
        ((∏ x ∈ P.ordinary.cells, (P.ordinary.hookLength x : ℚ)) *
          (∏ x ∈ P.barred.cells, (P.barred.hookLength x : ℚ))) := by ring
    _ = ((∏ c ∈ P.ordinary.cells, ((M : ℚ) + c.2 - c.1)) *
          (∏ c ∈ P.barred.cells, ((q : ℚ) + c.2 - c.1)) *
          (∏ i ∈ range M, ∏ k ∈ range q,
            ((M + q : ℚ) - 1 - i - k + P.ordinary.rowLen i + P.barred.rowLen k))) *
        ((∏ x ∈ P.ordinary.cells, (P.ordinary.hookLength x : ℚ)) *
          (∏ x ∈ P.barred.cells, (P.barred.hookLength x : ℚ))) := by rw [← hid]
    _ = (∏ x ∈ P.ordinary.cells, ((M : ℚ) + x.2 - x.1)) *
          (∏ x ∈ P.barred.cells, ((q : ℚ) + x.2 - x.1)) *
          (∏ i ∈ range M, ∏ k ∈ range q,
            ((M + q : ℚ) - 1 - i - k + P.ordinary.rowLen i + P.barred.rowLen k)) *
          ((∏ x ∈ P.ordinary.cells, (P.ordinary.hookLength x : ℚ)) *
            (∏ x ∈ P.barred.cells, (P.barred.hookLength x : ℚ))) := by ring

/-- Corollary: for $N \ge N_{\min}(P)$, `P.pairDimension (N : ℚ)` also equals the Weyl dimension
of the fixed-$N$ ordinary Young diagram `P.toYoungDiagram N`. -/
theorem pairDimension_eq_weylDimension_toYoungDiagram {N : ℕ} (P : YoungDiagramPair)
    (hN : P.minRank ≤ N) :
    P.pairDimension (N : ℚ) = (weylDimension (weightOfShape N (P.toYoungDiagram N)) : ℚ) := by
  rw [pairDimension_eq_weylDimension P hN, weightOfShape_toYoungDiagram P hN, weylDimension_shift]

/-- Concrete check on $P = (\overline{(2, 1)}, (1, 1))$ from eqs. (4.1)–(4.2): at $N = 4$ and
$N = 5$, `P.pairDimension` evaluates to `60` and `280` respectively, matching the Weyl dimensions
of $(3, 3, 1)$ in $\mathrm{SU}(4)$ and $(3, 3, 2, 1)$ in $\mathrm{SU}(5)$. -/
theorem pairDimension_example_four_five :
    let ρ := YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let σ := YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let P : YoungDiagramPair := ⟨ρ, σ⟩
    P.pairDimension 4 = 60 ∧ P.pairDimension 5 = 280 := by
  dsimp only
  set ρ := YoungDiagram.ofRowLensFin ![2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set σ := YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hρ_cells : ρ.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, mem_insert, mem_singleton,
      Prod.mk.injEq]
    by_cases hi : i < 2
    · interval_cases i
      · have h0 : ρ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLensFin _ _ 0; rw [h0]; omega
      · have h1 : ρ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1; rw [h1]; omega
    · have hge : ρ.rowLen i = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
      rw [hge]; omega
  have hσ_cells : σ.cells = {(0, 0), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, mem_insert, mem_singleton,
      Prod.mk.injEq]
    by_cases hi : i < 2
    · interval_cases i
      · have h0 : σ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 0; rw [h0]; omega
      · have h1 : σ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1; rw [h1]; omega
    · have hge : σ.rowLen i = 0 := YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)
      rw [hge]; omega
  have hρ_r0 : ρ.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hρ_r1 : ρ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hσ_r0 : σ.rowLen 0 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 0
  have hσ_r1 : σ.rowLen 1 = 1 := YoungDiagram.rowLen_ofRowLensFin _ _ 1
  have hρ_c0 : ρ.colLen 0 = 2 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
  have hρ_c1 : ρ.colLen 1 = 1 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
  have hσ_c0 : σ.colLen 0 = 2 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
  have hσ_c1 : σ.colLen 1 = 0 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
  have hh_σ00 : σ.hookLength (0, 0) = 2 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    simp [hσ_r0, hσ_c0]
  have hh_σ10 : σ.hookLength (1, 0) = 1 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    simp [hσ_r1, hσ_c0]
  have hh_ρ00 : ρ.hookLength (0, 0) = 3 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    simp [hρ_r0, hρ_c0]
  have hh_ρ01 : ρ.hookLength (0, 1) = 1 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    simp [hρ_r0, hρ_c1]
  have hh_ρ10 : ρ.hookLength (1, 0) = 1 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    simp [hρ_r1, hρ_c0]
  have hno1 : (0, 0) ∉ ({(1, 0)} : Finset (ℕ × ℕ)) := by simp
  have hno2 : (0, 0) ∉ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by simp
  have hno3 : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ)) := by simp
  have h4 : (⟨ρ, σ⟩ : YoungDiagramPair).pairDimension 4 = 60 := by
    rw [pairDimension_def]
    dsimp only
    rw [hσ_cells, hρ_cells, prod_insert hno1, prod_singleton,
      prod_insert hno2, prod_insert hno3, prod_singleton]
    simp only [hρ_r0, hσ_r0, hσ_r1, hρ_c0, hρ_c1, hσ_c0, hσ_c1,
      hh_σ00, hh_σ10, hh_ρ00, hh_ρ01, hh_ρ10]
    push_cast
    norm_num
  have h5 : (⟨ρ, σ⟩ : YoungDiagramPair).pairDimension 5 = 280 := by
    rw [pairDimension_def]
    dsimp only
    rw [hσ_cells, hρ_cells, prod_insert hno1, prod_singleton,
      prod_insert hno2, prod_insert hno3, prod_singleton]
    simp only [hρ_r0, hσ_r0, hσ_r1, hρ_c0, hρ_c1, hσ_c0, hσ_c1,
      hh_σ00, hh_σ10, hh_ρ00, hh_ρ01, hh_ρ10]
    push_cast
    norm_num
  exact ⟨h4, h5⟩

end YoungDiagramPair

end Papers.arxiv_2507_22981
