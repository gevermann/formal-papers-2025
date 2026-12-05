module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Xuantai Wu, Jingjie Lv,
   Qinshan Zhang, Shu-Tao Xia, "Constructions of block MDS LDPC codes from punctured circulant
   matrices", arXiv:2511.22183 (v1), https://arxiv.org/abs/2511.22183. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_22183/README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2511_22183.ArrayCodes

/-!
# Tanner Graphs, Fossorier's Girth Criterion, Golomb Rulers, and Vandermonde/Moore Determinants

This module formalizes Sections 2.4–2.6 (together with Fossorier's rank bound from Section 1) of
Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan Zhang, and Shu-Tao Xia, *"Constructions of block MDS
LDPC codes from punctured circulant matrices"* (`arXiv:2511.22183v1`) under standard Lean axioms:

1. **LDPC codes, Tanner graphs, 4-cycle avoidance, Fossorier's rank bound, and Fossorier's girth
   criterion (Section 2.4)**:
   the bipartite Tanner graph (`tannerGraph`), 4-cycle freeness (`IsFourCycleFree`), equivalence
   with extended girth at least `6` (`six_le_egirth_tannerGraph_iff_isFourCycleFree`), cycle
   upper-bound and `ℕ`-girth transfer helpers (`egirth_tannerGraph_le_six_of_sixCycle`,
   `egirth_tannerGraph_le_eight_of_eightCycle`, `tannerGraph_girth_eq_of_egirth_eq_natCast`),
   preservation under submatrices and block puncturing (`IsFourCycleFree.submatrix`), CPM and CSM
   block matrices (`cpmBlockMatrix`, `csmBlockMatrix`), Fossorier's rank bound
   `rank H ≤ r N - r + 1` and the non-existence of block MDS CPM-QC array codes for `2 ≤ r ≤ n`
   (`rank_cpmBlockMatrix_le`, `not_isMDSArrayCode_cpmBlockMatrix`), and Fossorier's modular
   difference characterization of 4-cycle-free CSM-QC and CPM-QC parity-check matrices
   (`isFourCycleFree_csmBlockMatrix_iff`, `six_le_egirth_csmBlockMatrix_iff`,
   `isFourCycleFree_cpmBlockMatrix_iff`, `six_le_egirth_cpmBlockMatrix_iff`,
   `exists_cpmBlockMatrix_not_isFourCycleFree_vacuous_four_subset`).
2. **Golomb rulers (Section 2.5)**:
   classical and modular Golomb rulers defined via canonical `Set.IsAddSidon` (`IsGolombRuler`,
   `isGolombRuler_iff_pos_sub`, `IsModularGolombRuler`, `isModularGolombRuler_iff_sub_eq_sub`),
   modular embedding of classical Golomb rulers when `2 v < N`
   (`IsGolombRuler.isModularGolombRuler`), and verification of the 12-mark ruler `GR(12, 133)`
   (`example17_gr12_133_witness`).
3. **Vandermonde and Moore matrices (Section 2.6)**:
   rectangular Vandermonde and Frobenius Moore matrices (`rectVandermonde`,
   `det_rectVandermonde_self`, `rectMooreMatrix`), direction vectors (`IsDirectionVector`,
   `directionVectors`), and the direction-vector and nested hyperplane-product formulas for the
   Moore determinant (`det_frobeniusMooreMatrix_eq_prod_add`,
   `det_frobeniusMooreMatrix_eq_prod_sub`, `det_frobeniusMooreMatrix_eq_prod_directionVectors`).

## Main declarations

* `Papers.arxiv-2511.22183.tannerGraph`, `Papers.arxiv-2511.22183.IsFourCycleFree`,
  `Papers.arxiv-2511.22183.six_le_egirth_tannerGraph_iff_isFourCycleFree`,
  `Papers.arxiv-2511.22183.egirth_tannerGraph_le_six_of_sixCycle`,
  `Papers.arxiv-2511.22183.egirth_tannerGraph_le_eight_of_eightCycle`,
  `Papers.arxiv-2511.22183.tannerGraph_girth_eq_of_egirth_eq_natCast`,
  `Papers.arxiv-2511.22183.IsFourCycleFree.submatrix`
* `Papers.arxiv-2511.22183.cpmBlockMatrix`, `Papers.arxiv-2511.22183.csmBlockMatrix`,
  `Papers.arxiv-2511.22183.rank_cpmBlockMatrix_le`,
  `Papers.arxiv-2511.22183.not_isMDSArrayCode_cpmBlockMatrix`,
  `Papers.arxiv-2511.22183.isFourCycleFree_csmBlockMatrix_iff`,
  `Papers.arxiv-2511.22183.six_le_egirth_csmBlockMatrix_iff`,
  `Papers.arxiv-2511.22183.isFourCycleFree_cpmBlockMatrix_iff`,
  `Papers.arxiv-2511.22183.six_le_egirth_cpmBlockMatrix_iff`,
  `Papers.arxiv-2511.22183.exists_cpmBlockMatrix_not_isFourCycleFree_vacuous_four_subset`
* `Papers.arxiv-2511.22183.IsGolombRuler`, `Papers.arxiv-2511.22183.isGolombRuler_iff_pos_sub`,
  `Papers.arxiv-2511.22183.IsModularGolombRuler`,
  `Papers.arxiv-2511.22183.isModularGolombRuler_iff_sub_eq_sub`,
  `Papers.arxiv-2511.22183.IsGolombRuler.isModularGolombRuler`,
  `Papers.arxiv-2511.22183.example17_gr12_133_witness`
* `Papers.arxiv-2511.22183.rectVandermonde`, `Papers.arxiv-2511.22183.det_rectVandermonde_self`,
  `Papers.arxiv-2511.22183.rectMooreMatrix`, `Papers.arxiv-2511.22183.IsDirectionVector`,
  `Papers.arxiv-2511.22183.directionVectors`,
  `Papers.arxiv-2511.22183.det_frobeniusMooreMatrix_eq_prod_add`,
  `Papers.arxiv-2511.22183.det_frobeniusMooreMatrix_eq_prod_sub`,
  `Papers.arxiv-2511.22183.det_frobeniusMooreMatrix_eq_prod_directionVectors`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 178–190 and
  337–413:
  * Section 1 & Section 2.4 (LDPC codes): Eq. `\label{H1}` (Fossorier's rank bound),
    Eq. `\label{HH1}`, Eq. `\label{LDPCparitycheck}`, Theorem 4.
  * Section 2.5 (Golomb ruler): `IsGolombRuler`, `IsModularGolombRuler`, and Example 17 line 809
    `GR(12, 133)`.
  * Section 2.6 (Vandermonde matrix and Moore matrix): `rectVandermonde`, Eq. `\label{Moore}`,
    Eq. `\label{Mooredet1}`.

## Formalization Notes

* In Theorem 4 (`\label{FOS11}`, lines 377–383), the displayed condition is written with a set-size
  quantifier $\{f(i_1, j_1), f(i_2, j_1), f(i_3, j_2), f(i_2, j_2)\} \in \binom{\mathcal{M}_1}{4}$
  and a typo $i_3$ for $i_1$ on the right-hand side. Quantifying only over $4$-element subsets of
  the value set $\mathcal{M}_1 = \{f(i, j) \mid i \in [r], j \in [n]\}$ is vacuously satisfied
  whenever $|\mathcal{M}_1| < 4$ (for instance when all exponents $f(i, j)$ are $0$, where every
  $2 \times 2$ block submatrix contains $4$-cycles); see
  `exists_cpmBlockMatrix_not_isFourCycleFree_vacuous_four_subset`. The intended Fossorier
  condition (which the paper itself uses in the proofs of Theorem 9 and Theorem 6) quantifies over
  all pairs of distinct block rows $i_1 \neq i_2$ and distinct block columns $j_1 \neq j_2$ and
  requires $f(i_1, j_1) - f(i_2, j_1) \not\equiv f(i_1, j_2) - f(i_2, j_2) \pmod{N}$, formalized in
  `isFourCycleFree_csmBlockMatrix_iff`, `six_le_egirth_csmBlockMatrix_iff`,
  `isFourCycleFree_cpmBlockMatrix_iff`, and `six_le_egirth_cpmBlockMatrix_iff`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2511_22183

/-! ### 1. LDPC Codes, Tanner Graphs, 4-Cycles, Fossorier's Rank Bound, and Theorem 4 -/

section TannerGraphAndFourCycles

/-- The bipartite **Tanner graph** of a parity-check matrix $H : \mathrm{Matrix}\ \rho\ \kappa\ F$
on vertex set $\rho \oplus \kappa$ (check nodes $\mathrm{Sum.inl}\ i$ and variable nodes
$\mathrm{Sum.inr}\ j$), with an edge between check node $i$ and variable node $j$ if and only if
$H_{i, j} \neq 0$. -/
def tannerGraph {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) : SimpleGraph (ρ ⊕ κ) where
  Adj u v :=
    Sum.casesOn u
      (fun i ↦ Sum.casesOn v (fun _ ↦ False) (fun j ↦ H i j ≠ 0))
      (fun j ↦ Sum.casesOn v (fun i ↦ H i j ≠ 0) (fun _ ↦ False))
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

/-- Defining equation for `tannerGraph`. -/
theorem tannerGraph_def {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) :
    (tannerGraph H).Adj = fun u v ↦
      Sum.casesOn u
        (fun i ↦ Sum.casesOn v (fun _ ↦ False) (fun j ↦ H i j ≠ 0))
        (fun j ↦ Sum.casesOn v (fun i ↦ H i j ≠ 0) (fun _ ↦ False)) := rfl

/-- Adjacency between check node `Sum.inl i` and variable node `Sum.inr j` in `tannerGraph H`. -/
@[simp, grind =]
theorem tannerGraph_adj_inl_inr {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) (i : ρ) (j : κ) :
    (tannerGraph H).Adj (Sum.inl i) (Sum.inr j) ↔ H i j ≠ 0 := Iff.rfl

/-- Adjacency between variable node `Sum.inr j` and check node `Sum.inl i` in `tannerGraph H`. -/
@[simp, grind =]
theorem tannerGraph_adj_inr_inl {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) (j : κ) (i : ρ) :
    (tannerGraph H).Adj (Sum.inr j) (Sum.inl i) ↔ H i j ≠ 0 := Iff.rfl

/-- Two check nodes are never adjacent in `tannerGraph H`. -/
@[simp]
theorem not_tannerGraph_adj_inl_inl {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) (i₁ i₂ : ρ) :
    ¬ (tannerGraph H).Adj (Sum.inl i₁) (Sum.inl i₂) := id

/-- Two variable nodes are never adjacent in `tannerGraph H`. -/
@[simp]
theorem not_tannerGraph_adj_inr_inr {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) (j₁ j₂ : κ) :
    ¬ (tannerGraph H).Adj (Sum.inr j₁) (Sum.inr j₂) := id

/-- A parity-check matrix $H : \mathrm{Matrix}\ \rho\ \kappa\ F$ is **free of $4$-cycles**
(`IsFourCycleFree H`) if no two distinct rows $i_1 \neq i_2$ and two distinct columns $j_1 \neq j_2$
have all four entries $H_{i_1, j_1}, H_{i_1, j_2}, H_{i_2, j_1}, H_{i_2, j_2}$ nonzero. -/
def IsFourCycleFree {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) : Prop :=
  ∀ i₁ i₂ : ρ, ∀ j₁ j₂ : κ, i₁ ≠ i₂ → j₁ ≠ j₂ →
    ¬ (H i₁ j₁ ≠ 0 ∧ H i₁ j₂ ≠ 0 ∧ H i₂ j₁ ≠ 0 ∧ H i₂ j₂ ≠ 0)

/-- Defining equation for `IsFourCycleFree`. -/
theorem isFourCycleFree_def {ρ κ F : Type*} [Zero F] (H : Matrix ρ κ F) :
    IsFourCycleFree H ↔
      ∀ i₁ i₂ : ρ, ∀ j₁ j₂ : κ, i₁ ≠ i₂ → j₁ ≠ j₂ →
        ¬ (H i₁ j₁ ≠ 0 ∧ H i₁ j₂ ≠ 0 ∧ H i₂ j₁ ≠ 0 ∧ H i₂ j₂ ≠ 0) := Iff.rfl

/-- Unfolding `IsFourCycleFree`. -/
@[simp, grind =]
theorem isFourCycleFree_iff {ρ κ F : Type*} [Zero F] {H : Matrix ρ κ F} :
    IsFourCycleFree H ↔
      ∀ i₁ i₂ : ρ, ∀ j₁ j₂ : κ, i₁ ≠ i₂ → j₁ ≠ j₂ →
        ¬ (H i₁ j₁ ≠ 0 ∧ H i₁ j₂ ≠ 0 ∧ H i₂ j₁ ≠ 0 ∧ H i₂ j₂ ≠ 0) := Iff.rfl

/-- Taking a submatrix along injective row and column maps preserves `IsFourCycleFree`. -/
theorem IsFourCycleFree.submatrix {ρ κ ρ' κ' F : Type*} [Zero F] {H : Matrix ρ κ F}
    (hH : IsFourCycleFree H) {f : ρ' → ρ} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsFourCycleFree (H.submatrix f g) :=
  fun i₁ i₂ j₁ j₂ hi hj ↦ hH (f i₁) (f i₂) (g j₁) (g j₂) (hf.ne hi) (hg.ne hj)

private lemma tannerGraph_walk_isLeft_iff {ρ κ F : Type*} [Zero F] {H : Matrix ρ κ F}
    {u v : ρ ⊕ κ} (w : (tannerGraph H).Walk u v) :
    (u.isLeft = v.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    cases x <;> cases y
    · exact False.elim hxy
    · cases z.isLeft <;> simp
    · cases z.isLeft <;> simp
    · exact False.elim hxy

/-- **Tanner graph girth characterization of $4$-cycle freeness**: the Tanner graph of a
parity-check matrix $H$ has extended girth at least $6$ if and only if $H$ is free of $4$-cycles. -/
theorem six_le_egirth_tannerGraph_iff_isFourCycleFree {ρ κ F : Type*} [Zero F]
    (H : Matrix ρ κ F) :
    (6 : ℕ∞) ≤ (tannerGraph H).egirth ↔ IsFourCycleFree H := by
  rw [SimpleGraph.le_egirth]
  constructor
  · intro hg i₁ i₂ j₁ j₂ hi hj ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    have ha₁₁ : (tannerGraph H).Adj (Sum.inl i₁) (Sum.inr j₁) := h₁₁
    have ha₂₁ : (tannerGraph H).Adj (Sum.inr j₁) (Sum.inl i₂) := h₂₁
    have ha₂₂ : (tannerGraph H).Adj (Sum.inl i₂) (Sum.inr j₂) := h₂₂
    have ha₁₂ : (tannerGraph H).Adj (Sum.inr j₂) (Sum.inl i₁) := h₁₂
    let w : (tannerGraph H).Walk (Sum.inl i₁) (Sum.inl i₁) :=
      .cons ha₁₁ (.cons ha₂₁ (.cons ha₂₂ (.cons ha₁₂ .nil)))
    have hnodup_edges : w.edges.Nodup := by
      change [s(Sum.inl i₁, Sum.inr j₁), s(Sum.inr j₁, Sum.inl i₂),
        s(Sum.inl i₂, Sum.inr j₂), s(Sum.inr j₂, Sum.inl i₁)].Nodup
      simp [hi, hj, hi.symm]
    have hnodup_supp : w.support.tail.Nodup := by
      change [Sum.inr j₁, Sum.inl i₂, Sum.inr j₂, Sum.inl i₁].Nodup; simp [hj, hi.symm]
    have hcyc : w.IsCycle :=
      { edges_nodup := hnodup_edges, ne_nil := by dsimp only [w]; rintro ⟨⟩,
        support_nodup := hnodup_supp }
    have hle := hg (Sum.inl i₁) w hcyc
    change (6 : ℕ∞) ≤ (4 : ℕ∞) at hle; norm_cast at hle
  · intro h4 u w hw
    have heven : Even w.length := (tannerGraph_walk_isLeft_iff w).mp rfl
    have h3_le : 3 ≤ w.length := hw.three_le_length
    by_contra! hlt
    have hlt6 : w.length < 6 := by exact_mod_cast hlt
    obtain ⟨m, hm⟩ := heven
    have hlen4 : w.length = 4 := by omega
    rcases w with _ | @⟨_, v₁, _, ha1, _ | @⟨_, u₂, _, ha2, _ | @⟨_, v₂, _, ha3,
      _ | @⟨_, _, _, ha4, _ | _⟩⟩⟩⟩
    · simp at hlen4
    · simp at hlen4
    · simp at hlen4
    · simp at hlen4
    · have hsupp := hw.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsupp
      rcases hsupp with ⟨⟨-, hv₁v₂, -⟩, ⟨-, hu₂u⟩, -⟩
      rcases u with i₁ | j₁
      · rcases v₁ with i' | j₁
        · exact False.elim ha1
        · rcases u₂ with i₂ | j'
          · rcases v₂ with i'' | j₂
            · exact False.elim ha3
            · exact h4 i₁ i₂ j₁ j₂ (fun h ↦ hu₂u (by rw [h]))
                (fun h ↦ hv₁v₂ (by rw [h])) ⟨ha1, ha4, ha2, ha3⟩
          · exact False.elim ha2
      · rcases v₁ with i₁ | j'
        · rcases u₂ with i' | j₂
          · exact False.elim ha2
          · rcases v₂ with i₂ | j''
            · exact h4 i₁ i₂ j₁ j₂ (fun h ↦ hv₁v₂ (by rw [h]))
                (fun h ↦ hu₂u (by rw [h])) ⟨ha1, ha2, ha4, ha3⟩
            · exact False.elim ha3
        · exact False.elim ha1
    · exfalso; simp only [SimpleGraph.Walk.length_cons] at hlen4; omega

/-- If a parity-check matrix $H$ contains six nonzero entries forming an alternating $6$-cycle on
three pairwise distinct rows and three pairwise distinct columns, its Tanner graph has extended
girth at most $6$. -/
theorem egirth_tannerGraph_le_six_of_sixCycle {ρ κ F : Type*} [Zero F]
    (H : Matrix ρ κ F) {r₁ r₂ r₃ : ρ} {c₁ c₂ c₃ : κ}
    (hr12 : r₁ ≠ r₂) (hr23 : r₂ ≠ r₃) (hr31 : r₃ ≠ r₁)
    (hc12 : c₁ ≠ c₂) (hc23 : c₂ ≠ c₃) (hc31 : c₃ ≠ c₁)
    (h11 : H r₁ c₁ ≠ 0) (h21 : H r₂ c₁ ≠ 0) (h22 : H r₂ c₂ ≠ 0)
    (h32 : H r₃ c₂ ≠ 0) (h33 : H r₃ c₃ ≠ 0) (h13 : H r₁ c₃ ≠ 0) :
    (tannerGraph H).egirth ≤ 6 := by
  have ha1 : (tannerGraph H).Adj (Sum.inl r₁) (Sum.inr c₁) := h11
  have ha2 : (tannerGraph H).Adj (Sum.inr c₁) (Sum.inl r₂) := h21
  have ha3 : (tannerGraph H).Adj (Sum.inl r₂) (Sum.inr c₂) := h22
  have ha4 : (tannerGraph H).Adj (Sum.inr c₂) (Sum.inl r₃) := h32
  have ha5 : (tannerGraph H).Adj (Sum.inl r₃) (Sum.inr c₃) := h33
  have ha6 : (tannerGraph H).Adj (Sum.inr c₃) (Sum.inl r₁) := h13
  let w : (tannerGraph H).Walk (Sum.inl r₁) (Sum.inl r₁) :=
    .cons ha1 (.cons ha2 (.cons ha3 (.cons ha4 (.cons ha5 (.cons ha6 .nil)))))
  have hsupp : w.support.tail.Nodup := by
    change [Sum.inr c₁, Sum.inl r₂, Sum.inr c₂, Sum.inl r₃, Sum.inr c₃, Sum.inl r₁].Nodup
    simp [hr23, hr31, hc12, hc23, hr12.symm, hc31.symm]
  have hedges : w.edges.Nodup := by
    change [s(Sum.inl r₁, Sum.inr c₁), s(Sum.inr c₁, Sum.inl r₂), s(Sum.inl r₂, Sum.inr c₂),
      s(Sum.inr c₂, Sum.inl r₃), s(Sum.inl r₃, Sum.inr c₃), s(Sum.inr c₃, Sum.inl r₁)].Nodup
    simp [hr12, hr23, hr31, hc12, hc23, hr12.symm, hc31.symm]
  have hcyc : w.IsCycle :=
    { edges_nodup := hedges, ne_nil := by dsimp only [w]; rintro ⟨⟩, support_nodup := hsupp }
  exact hcyc.egirth_le_length

/-- If a parity-check matrix $H$ contains eight nonzero entries forming an alternating $8$-cycle on
four pairwise distinct rows and four pairwise distinct columns, its Tanner graph has extended girth
at most $8$. -/
theorem egirth_tannerGraph_le_eight_of_eightCycle {ρ κ F : Type*} [Zero F]
    (H : Matrix ρ κ F) {r₁ r₂ r₃ r₄ : ρ} {c₁ c₂ c₃ c₄ : κ}
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr14 : r₁ ≠ r₄)
    (hr23 : r₂ ≠ r₃) (hr24 : r₂ ≠ r₄) (hr34 : r₃ ≠ r₄)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc14 : c₁ ≠ c₄)
    (hc23 : c₂ ≠ c₃) (hc24 : c₂ ≠ c₄) (hc34 : c₃ ≠ c₄)
    (h11 : H r₁ c₁ ≠ 0) (h21 : H r₂ c₁ ≠ 0) (h22 : H r₂ c₂ ≠ 0) (h32 : H r₃ c₂ ≠ 0)
    (h33 : H r₃ c₃ ≠ 0) (h43 : H r₄ c₃ ≠ 0) (h44 : H r₄ c₄ ≠ 0) (h14 : H r₁ c₄ ≠ 0) :
    (tannerGraph H).egirth ≤ 8 := by
  have ha1 : (tannerGraph H).Adj (Sum.inl r₁) (Sum.inr c₁) := h11
  have ha2 : (tannerGraph H).Adj (Sum.inr c₁) (Sum.inl r₂) := h21
  have ha3 : (tannerGraph H).Adj (Sum.inl r₂) (Sum.inr c₂) := h22
  have ha4 : (tannerGraph H).Adj (Sum.inr c₂) (Sum.inl r₃) := h32
  have ha5 : (tannerGraph H).Adj (Sum.inl r₃) (Sum.inr c₃) := h33
  have ha6 : (tannerGraph H).Adj (Sum.inr c₃) (Sum.inl r₄) := h43
  have ha7 : (tannerGraph H).Adj (Sum.inl r₄) (Sum.inr c₄) := h44
  have ha8 : (tannerGraph H).Adj (Sum.inr c₄) (Sum.inl r₁) := h14
  let w : (tannerGraph H).Walk (Sum.inl r₁) (Sum.inl r₁) :=
    .cons ha1 (.cons ha2 (.cons ha3 (.cons ha4
      (.cons ha5 (.cons ha6 (.cons ha7 (.cons ha8 .nil)))))))
  have hsupp : w.support.tail.Nodup := by
    change [Sum.inr c₁, Sum.inl r₂, Sum.inr c₂, Sum.inl r₃,
      Sum.inr c₃, Sum.inl r₄, Sum.inr c₄, Sum.inl r₁].Nodup
    simp [hr23, hr24, hr34, hc12, hc13, hc14, hc23, hc24, hc34,
      hr12.symm, hr13.symm, hr14.symm]
  have hedges : w.edges.Nodup := by
    change [s(Sum.inl r₁, Sum.inr c₁), s(Sum.inr c₁, Sum.inl r₂),
      s(Sum.inl r₂, Sum.inr c₂), s(Sum.inr c₂, Sum.inl r₃),
      s(Sum.inl r₃, Sum.inr c₃), s(Sum.inr c₃, Sum.inl r₄),
      s(Sum.inl r₄, Sum.inr c₄), s(Sum.inr c₄, Sum.inl r₁)].Nodup
    simp [hr12, hr13, hr14, hr23, hr24, hr34, hc12, hc13, hc14, hc23, hc24, hc34,
      hr12.symm, hr13.symm, hr14.symm]
  have hcyc : w.IsCycle :=
    { edges_nodup := hedges, ne_nil := by dsimp only [w]; rintro ⟨⟩, support_nodup := hsupp }
  exact hcyc.egirth_le_length

/-- Whenever the Tanner graph of $H$ has finite extended girth $(k : \mathbb{N}_\infty)$, its
$\mathbb{N}$-valued girth `(tannerGraph H).girth` equals $k$. -/
theorem tannerGraph_girth_eq_of_egirth_eq_natCast {ρ κ F : Type*} [Zero F]
    {H : Matrix ρ κ F} {k : ℕ} (heg : (tannerGraph H).egirth = (k : ℕ∞)) :
    (tannerGraph H).girth = k := by
  let G := tannerGraph H
  have hna : ¬ G.IsAcyclic := fun h ↦ ENat.natCast_ne_top k (heg ▸ G.egirth_eq_top.mpr h)
  obtain ⟨_, w, hw, hg⟩ := G.exists_girth_eq_length.mpr hna
  exact le_antisymm
    (ENat.natCast_le_natCast.mp (heg ▸ G.natCast_girth_le_egirth))
    (hg ▸ ENat.natCast_le_natCast.mp (heg ▸ hw.egirth_le_length))

/-- The $r \times n$ grid of $N \times N$ circulant permutation matrices (CPMs)
$A_{i, j} = P_N^{f(i, j)}$ defined by an exponent matrix $f : \mathrm{Fin}\ r \to \mathrm{Fin}\ n
\to \mathbb{N}$. -/
def cpmBlockMatrix {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (f : Fin r → Fin n → ℕ) : Fin r → Fin n → Matrix (Fin N) (Fin N) R :=
  fun i j ↦ (circulantShiftMatrix N R) ^ (f i j)

/-- Defining equation for `cpmBlockMatrix`. -/
theorem cpmBlockMatrix_def {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (f : Fin r → Fin n → ℕ) :
    cpmBlockMatrix N R f = fun i j ↦ (circulantShiftMatrix N R) ^ (f i j) := rfl

/-- Evaluation of `cpmBlockMatrix`. -/
@[simp, grind =]
theorem cpmBlockMatrix_apply {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (f : Fin r → Fin n → ℕ) (i : Fin r) (j : Fin n) :
    cpmBlockMatrix N R f i j = (circulantShiftMatrix N R) ^ (f i j) := rfl

/-- The $r \times n$ grid of $N \times N$ circulant shift matrices (CSMs)
$A_{i, j} = s_{i, j} P_N^{f(i, j)}$ defined by a scaling matrix
$s : \mathrm{Fin}\ r \to \mathrm{Fin}\ n \to R$ and an exponent matrix
$f : \mathrm{Fin}\ r \to \mathrm{Fin}\ n \to \mathbb{N}$. -/
def csmBlockMatrix {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (s : Fin r → Fin n → R) (f : Fin r → Fin n → ℕ) : Fin r → Fin n → Matrix (Fin N) (Fin N) R :=
  fun i j ↦ s i j • (circulantShiftMatrix N R) ^ (f i j)

/-- Defining equation for `csmBlockMatrix`. -/
theorem csmBlockMatrix_def {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (s : Fin r → Fin n → R) (f : Fin r → Fin n → ℕ) :
    csmBlockMatrix N R s f = fun i j ↦ s i j • (circulantShiftMatrix N R) ^ (f i j) := rfl

/-- Evaluation of `csmBlockMatrix`. -/
@[simp, grind =]
theorem csmBlockMatrix_apply {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (s : Fin r → Fin n → R) (f : Fin r → Fin n → ℕ) (i : Fin r) (j : Fin n) :
    csmBlockMatrix N R s f i j = s i j • (circulantShiftMatrix N R) ^ (f i j) := rfl

/-- `cpmBlockMatrix N R f` is the special case of `csmBlockMatrix` with all scaling coefficients
equal to $1$. -/
@[simp]
theorem csmBlockMatrix_const_one {r n : ℕ} (N : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (f : Fin r → Fin n → ℕ) :
    csmBlockMatrix N R (fun _ _ ↦ (1 : R)) f = cpmBlockMatrix N R f := by
  ext i j a b; simp

private lemma sum_col_circulantShiftMatrix_pow {N : ℕ} [NeZero N] {R : Type*} [Semiring R]
    (m : ℕ) (b : Fin N) :
    ∑ a : Fin N, ((circulantShiftMatrix N R) ^ m) a b = 1 := by
  simp only [circulantShiftMatrix_pow, Matrix.rowCirculant_apply]
  rw [Finset.sum_eq_single (b - Fin.ofNat N m)]
  · simp
  · intro a _ ha
    exact Pi.single_eq_of_ne (M := fun _ ↦ R)
      (fun h ↦ ha (by rw [← h, sub_sub_cancel])) (1 : R)
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private def blockRowIndicator {r N : ℕ} (F : Type*) [Zero F] [One F] (i : Fin r) :
    Fin r × Fin N → F := fun p ↦ if p.1 = i then 1 else 0

private lemma transpose_cpmBlockMatrix_mulVec_blockRowIndicator
    {r n N : ℕ} [NeZero N] {F : Type*} [Semiring F]
    (f : Fin r → Fin n → ℕ) (i : Fin r) :
    (blockParityCheckMatrix (cpmBlockMatrix N F f))ᵀ *ᵥ blockRowIndicator F i =
      fun _ ↦ (1 : F) := by
  ext ⟨j, b⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockParityCheckMatrix_apply,
    cpmBlockMatrix_apply, blockRowIndicator, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [sum_col_circulantShiftMatrix_pow]
  · intro i' _ hi'; simp [hi']
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- **Fossorier's rank bound for CPM-QC parity-check matrices**: for $1 \le r$ and $N \ge 1$ over
any field $F$, the $r N \times n N$ block parity-check matrix $H$ of any CPM-QC code satisfies
$\mathrm{rank}(H) \le r N - r + 1$. -/
theorem rank_cpmBlockMatrix_le {r n N : ℕ} [NeZero N] {F : Type*} [Field F]
    (f : Fin r → Fin n → ℕ) (hr : 1 ≤ r) :
    (blockParityCheckMatrix (cpmBlockMatrix N F f)).rank ≤ r * N - r + 1 := by
  set H := blockParityCheckMatrix (cpmBlockMatrix N F f)
  let i₀ : Fin r := ⟨0, hr⟩
  let idx : Fin (r - 1) → Fin r := fun k ↦ ⟨k.1 + 1, by omega⟩
  let v : Fin (r - 1) → LinearMap.ker Hᵀ.mulVecLin := fun k ↦
    ⟨blockRowIndicator F (idx k) - blockRowIndicator F i₀, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        transpose_cpmBlockMatrix_mulVec_blockRowIndicator,
        transpose_cpmBlockMatrix_mulVec_blockRowIndicator, sub_self]⟩
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hval := congrFun (congrArg Subtype.val hc) (idx k, ⟨0, NeZero.pos N⟩)
    rw [Submodule.coe_sum, Submodule.coe_zero, Finset.sum_apply, Pi.zero_apply,
      Finset.sum_eq_single k] at hval
    · dsimp only [Submodule.coe_smul, Pi.smul_apply, v, Pi.sub_apply, blockRowIndicator,
        idx, i₀] at hval
      simpa [Fin.ext_iff] using hval
    · intro l _ hlk
      dsimp only [Submodule.coe_smul, Pi.smul_apply, v, Pi.sub_apply, blockRowIndicator, idx, i₀]
      have hne : (⟨k.1 + 1, by omega⟩ : Fin r) ≠ ⟨l.1 + 1, by omega⟩ := fun h ↦
        hlk.symm (Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp h)))
      have hne0 : (⟨k.1 + 1, by omega⟩ : Fin r) ≠ ⟨0, hr⟩ := fun h ↦
        Nat.succ_ne_zero k.1 (Fin.ext_iff.mp h)
      simp [hne, hne0]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hker_le : r - 1 ≤ Module.finrank F (LinearMap.ker Hᵀ.mulVecLin) := by
    simpa [Fintype.card_fin] using hv_li.fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrn
  have hrank : H.rank = Module.finrank F (LinearMap.range Hᵀ.mulVecLin) := by
    rw [← Matrix.rank_transpose]; rfl
  have hmul : r ≤ r * N := Nat.le_mul_of_pos_right r (NeZero.pos N)
  omega

/-- **Non-existence of block MDS CPM-QC array codes**: for $2 \le r \le n$ and $N \ge 1$ over any
field $F$ (in particular $F = \mathbb{F}_2$), no CPM-QC array code
`blockArrayCode (cpmBlockMatrix N F f)` is an $(n, n - r)$ MDS array code. -/
theorem not_isMDSArrayCode_cpmBlockMatrix {r n N : ℕ} [NeZero N] {F : Type*} [Field F]
    (f : Fin r → Fin n → ℕ) (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    ¬ TauCeti.IsMDSArrayCode (blockArrayCode (cpmBlockMatrix N F f)) (n - r) := by
  intro hmds
  have hdim := hmds.finrank_eq
  rw [blockArrayCode_def, TauCeti.finrank_arrayCheckedBy, Fintype.card_fin,
    Fintype.card_fin] at hdim
  have hrank := rank_cpmBlockMatrix_le (N := N) (F := F) f (by omega)
  have hsub : (n - r) * N = n * N - r * N := Nat.sub_mul n r N
  have hmul : r ≤ r * N := Nat.le_mul_of_pos_right r (NeZero.pos N)
  have hrnN : r * N ≤ n * N := Nat.mul_le_mul_right N hrn
  omega

private lemma fin_val_cast_zmod_add {N : ℕ} (u v : Fin N) :
    (((u + v : Fin N) : ℕ) : ZMod N) = ((u : ℕ) : ZMod N) + ((v : ℕ) : ZMod N) := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

private lemma fin_sub_eq_ofNat_iff_zmod {N : ℕ} [NeZero N] (a b : Fin N) (m : ℕ) :
    b - a = Fin.ofNat N m ↔ ((b : ℕ) : ZMod N) - ((a : ℕ) : ZMod N) = (m : ZMod N) := by
  have hsub : (((b - a : Fin N) : ℕ) : ZMod N) = ((b : ℕ) : ZMod N) - ((a : ℕ) : ZMod N) := by
    have hadd := fin_val_cast_zmod_add (b - a) a
    rw [sub_add_cancel] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have hm : (((Fin.ofNat N m : Fin N) : ℕ) : ZMod N) = (m : ZMod N) := ZMod.natCast_mod m N
  refine ⟨fun h ↦ by rw [← hsub, ← hm, h], fun h ↦ ?_⟩
  rw [← hsub, ← hm] at h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (b - a).is_lt, ZMod.val_natCast_of_lt (Fin.ofNat N m).is_lt] at hval
  exact Fin.ext hval

private lemma csmBlockMatrix_entry_ne_zero_iff {r n N : ℕ} [NeZero N] {F : Type*}
    [Semiring F] [NoZeroDivisors F] [Nontrivial F]
    {s : Fin r → Fin n → F} (hs : ∀ i j, s i j ≠ 0) (f : Fin r → Fin n → ℕ)
    (i : Fin r) (j : Fin n) (a b : Fin N) :
    blockParityCheckMatrix (csmBlockMatrix N F s f) (i, a) (j, b) ≠ 0 ↔
      ((b : ℕ) : ZMod N) - ((a : ℕ) : ZMod N) = (f i j : ZMod N) := by
  rw [blockParityCheckMatrix_apply, csmBlockMatrix_apply, Matrix.smul_apply,
    circulantShiftMatrix_pow, Matrix.rowCirculant_apply, smul_eq_mul,
    mul_ne_zero_iff, and_iff_right (hs i j), ne_eq, Pi.single_apply, ite_eq_right_iff,
    Classical.not_imp, and_iff_left one_ne_zero, fin_sub_eq_ofNat_iff_zmod]

/-- **Fossorier's $4$-cycle-free criterion for CSM-QC LDPC codes**: over any integral domain $F$,
when every scaling entry $s_{i, j}$ is nonzero, the block parity-check matrix
`blockParityCheckMatrix (csmBlockMatrix N F s f)` is free of $4$-cycles if and only if for all
distinct block rows $i_1 \neq i_2$ and distinct block columns $j_1 \neq j_2$,
$f(i_1, j_1) - f(i_2, j_1) \not\equiv f(i_1, j_2) - f(i_2, j_2) \pmod{N}$. -/
theorem isFourCycleFree_csmBlockMatrix_iff {r n N : ℕ} [NeZero N] {F : Type*}
    [CommRing F] [IsDomain F]
    {s : Fin r → Fin n → F} (hs : ∀ i j, s i j ≠ 0) (f : Fin r → Fin n → ℕ) :
    IsFourCycleFree (blockParityCheckMatrix (csmBlockMatrix N F s f)) ↔
      ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (f i₁ j₁ : ZMod N) - (f i₂ j₁ : ZMod N) ≠
          (f i₁ j₂ : ZMod N) - (f i₂ j₂ : ZMod N) := by
  let toFin : ZMod N → Fin N := fun z ↦ ⟨z.val, z.val_lt⟩
  have htoFin : ∀ z : ZMod N, ((toFin z : ℕ) : ZMod N) = z := ZMod.natCast_zmod_val
  have hinj : ∀ x y : Fin N, ((x : ℕ) : ZMod N) = ((y : ℕ) : ZMod N) → x = y := fun x y h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt x.is_lt, ZMod.val_natCast_of_lt y.is_lt] at hv
    exact Fin.ext hv
  constructor
  · intro h4 i₁ i₂ j₁ j₂ hi hj heq
    let a₁ : Fin N := toFin 0
    let b₁ : Fin N := toFin (f i₁ j₁ : ZMod N)
    let b₂ : Fin N := toFin (f i₁ j₂ : ZMod N)
    let a₂ : Fin N := toFin ((f i₁ j₁ : ZMod N) - (f i₂ j₁ : ZMod N))
    refine h4 (i₁, a₁) (i₂, a₂) (j₁, b₁) (j₂, b₂)
      (fun h ↦ hi (congrArg Prod.fst h)) (fun h ↦ hj (congrArg Prod.fst h)) ?_
    simp only [csmBlockMatrix_entry_ne_zero_iff hs, a₁, a₂, b₁, b₂, htoFin]
    refine ⟨by ring, by ring, by ring, ?_⟩
    linear_combination -heq
  · intro hdiff ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hp hq ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    rw [csmBlockMatrix_entry_ne_zero_iff hs] at h₁₁ h₁₂ h₂₁ h₂₂
    have hi : i₁ ≠ i₂ := fun hi_eq ↦ by
      subst hi_eq
      exact hp (Prod.ext rfl (hinj a₁ a₂ (by linear_combination h₂₁ - h₁₁)))
    have hj : j₁ ≠ j₂ := fun hj_eq ↦ by
      subst hj_eq
      exact hq (Prod.ext rfl (hinj b₁ b₂ (by linear_combination h₁₁ - h₁₂)))
    refine hdiff i₁ i₂ j₁ j₂ hi hj ?_
    linear_combination -h₁₁ + h₂₁ + h₁₂ - h₂₂

/-- **Fossorier's Tanner-graph girth criterion for CSM-QC LDPC codes**: when every scaling entry
$s_{i, j}$ is nonzero, the Tanner graph of `blockParityCheckMatrix (csmBlockMatrix N F s f)` has
extended girth at least $6$ if and only if for all $i_1 \neq i_2$ and $j_1 \neq j_2$,
$f(i_1, j_1) - f(i_2, j_1) \not\equiv f(i_1, j_2) - f(i_2, j_2) \pmod{N}$. -/
theorem six_le_egirth_csmBlockMatrix_iff {r n N : ℕ} [NeZero N] {F : Type*}
    [CommRing F] [IsDomain F]
    {s : Fin r → Fin n → F} (hs : ∀ i j, s i j ≠ 0) (f : Fin r → Fin n → ℕ) :
    (6 : ℕ∞) ≤ (tannerGraph (blockParityCheckMatrix (csmBlockMatrix N F s f))).egirth ↔
      ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (f i₁ j₁ : ZMod N) - (f i₂ j₁ : ZMod N) ≠
          (f i₁ j₂ : ZMod N) - (f i₂ j₂ : ZMod N) := by
  rw [six_le_egirth_tannerGraph_iff_isFourCycleFree, isFourCycleFree_csmBlockMatrix_iff hs]

/-- **Fossorier's $4$-cycle-free criterion for CPM-QC LDPC codes**: over any integral domain $F$,
the block parity-check matrix `blockParityCheckMatrix (cpmBlockMatrix N F f)` is free of $4$-cycles
if and only if for all $i_1 \neq i_2$ and $j_1 \neq j_2$,
$f(i_1, j_1) - f(i_2, j_1) \not\equiv f(i_1, j_2) - f(i_2, j_2) \pmod{N}$. -/
theorem isFourCycleFree_cpmBlockMatrix_iff {r n N : ℕ} [NeZero N] {F : Type*}
    [CommRing F] [IsDomain F] (f : Fin r → Fin n → ℕ) :
    IsFourCycleFree (blockParityCheckMatrix (cpmBlockMatrix N F f)) ↔
      ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (f i₁ j₁ : ZMod N) - (f i₂ j₁ : ZMod N) ≠
          (f i₁ j₂ : ZMod N) - (f i₂ j₂ : ZMod N) := by
  rw [← csmBlockMatrix_const_one]
  exact isFourCycleFree_csmBlockMatrix_iff (fun _ _ ↦ one_ne_zero) f

/-- **Fossorier's Tanner-graph girth criterion for CPM-QC LDPC codes**: over any integral domain
$F$, the Tanner graph of `blockParityCheckMatrix (cpmBlockMatrix N F f)` has extended girth at
least $6$ if and only if for all $i_1 \neq i_2$ and $j_1 \neq j_2$,
$f(i_1, j_1) - f(i_2, j_1) \not\equiv f(i_1, j_2) - f(i_2, j_2) \pmod{N}$. -/
theorem six_le_egirth_cpmBlockMatrix_iff {r n N : ℕ} [NeZero N] {F : Type*}
    [CommRing F] [IsDomain F] (f : Fin r → Fin n → ℕ) :
    (6 : ℕ∞) ≤ (tannerGraph (blockParityCheckMatrix (cpmBlockMatrix N F f))).egirth ↔
      ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (f i₁ j₁ : ZMod N) - (f i₂ j₁ : ZMod N) ≠
          (f i₁ j₂ : ZMod N) - (f i₂ j₂ : ZMod N) := by
  rw [six_le_egirth_tannerGraph_iff_isFourCycleFree, isFourCycleFree_cpmBlockMatrix_iff]

/-- Concrete counterexample on $N = 3$, $q = 2$ ($\gcd(3, 2) = 1$), $r = 2$, $n = 2$ showing that
quantifying Fossorier's $4$-cycle condition only over $4$-element subsets of the exponent value set
$\mathcal{M}_1 = \{f(i, j) \mid i \in \mathrm{Fin}\ r, j \in \mathrm{Fin}\ n\}$ holds vacuously
when $f \equiv 0$ (where $|\mathcal{M}_1| = 1 < 4$), whereas the CPM-QC parity-check matrix has
$4$-cycles. -/
theorem exists_cpmBlockMatrix_not_isFourCycleFree_vacuous_four_subset :
    ∃ f : Fin 2 → Fin 2 → ℕ,
      Nat.Coprime 3 (Fintype.card (ZMod 2)) ∧
      (∀ S : Finset ℕ,
        S ⊆ Finset.univ.image (fun p : Fin 2 × Fin 2 ↦ f p.1 p.2) →
        S.card ≠ 4) ∧
      ¬ IsFourCycleFree (blockParityCheckMatrix (cpmBlockMatrix 3 (ZMod 2) f)) := by
  refine ⟨fun _ _ ↦ 0, by decide, ?_, ?_⟩
  · intro S hS hcard
    have hle : S.card ≤ (Finset.univ.image (fun _ : Fin 2 × Fin 2 ↦ (0 : ℕ))).card :=
      Finset.card_le_card hS
    have himg : (Finset.univ.image (fun _ : Fin 2 × Fin 2 ↦ (0 : ℕ))).card = 1 := by decide
    omega
  · rw [isFourCycleFree_cpmBlockMatrix_iff]
    exact fun h ↦ h 0 1 0 1 (by decide) (by decide) rfl

end TannerGraphAndFourCycles

/-! ### 2. Golomb Rulers -/

section GolombRulers

/-- A finite set of natural numbers $s \subseteq \{0, 1, \dots, v\}$ is a **Golomb ruler**
$\mathrm{GR}(|s|, v)$ if every element of $s$ is at most $v$ and $s$ is an additive Sidon set in
$\mathbb{N}$ (`Set.IsAddSidon`). -/
def IsGolombRuler (s : Finset ℕ) (v : ℕ) : Prop :=
  (∀ a ∈ s, a ≤ v) ∧ Set.IsAddSidon (s : Set ℕ)

/-- Defining equation for `IsGolombRuler`. -/
theorem isGolombRuler_def (s : Finset ℕ) (v : ℕ) :
    IsGolombRuler s v ↔ (∀ a ∈ s, a ≤ v) ∧ Set.IsAddSidon (s : Set ℕ) := Iff.rfl

/-- Positive-difference characterization of `IsGolombRuler`: a finite set $s \subseteq \{0, \dots,
v\}$ is a Golomb ruler if and only if all positive pairwise differences $b - a$ ($a < b$ in $s$) are
distinct. -/
theorem isGolombRuler_iff_pos_sub {s : Finset ℕ} {v : ℕ} :
    IsGolombRuler s v ↔
      (∀ a ∈ s, a ≤ v) ∧
        ∀ a₁ ∈ s, ∀ b₁ ∈ s, ∀ a₂ ∈ s, ∀ b₂ ∈ s,
          a₁ < b₁ → a₂ < b₂ → b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  rw [isGolombRuler_def, Set.isAddSidon_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsid a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hlt₁ hlt₂ hdiff ↦ ?_,
    fun hsub a ha b hb c hc d hd habcd ↦ ?_⟩
  · rcases hsid hb₁ ha₂ hb₂ ha₁ (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
  · rcases lt_trichotomy a c with hac | rfl | hca
    · rcases lt_trichotomy a d with had | rfl | hda
      · obtain ⟨rfl, _⟩ := hsub a ha c hc d hd b hb hac (by omega) (by omega)
        exact False.elim (ne_of_lt had rfl)
      · exact Or.inr ⟨rfl, by omega⟩
      · obtain ⟨_, rfl⟩ := hsub d hd a ha b hb c hc hda (by omega) (by omega)
        exact False.elim (ne_of_lt hac rfl)
    · exact Or.inl ⟨rfl, by omega⟩
    · rcases lt_trichotomy a d with had | rfl | hda
      · obtain ⟨_, rfl⟩ := hsub c hc a ha b hb d hd hca (by omega) (by omega)
        exact False.elim (ne_of_lt had rfl)
      · exact Or.inr ⟨rfl, by omega⟩
      · obtain ⟨_, rfl⟩ := hsub c hc a ha b hb d hd hca (by omega) (by omega)
        exact False.elim (ne_of_gt hda rfl)

/-- A finite subset $s \subseteq \mathbb{Z}_N$ is an **$N$-modular Golomb ruler** if it is an
additive Sidon set in $\mathbb{Z}_N$ (`Set.IsAddSidon`). -/
def IsModularGolombRuler {N : ℕ} (s : Finset (ZMod N)) : Prop :=
  Set.IsAddSidon (s : Set (ZMod N))

/-- Defining equation for `IsModularGolombRuler`. -/
theorem isModularGolombRuler_def {N : ℕ} (s : Finset (ZMod N)) :
    IsModularGolombRuler s ↔ Set.IsAddSidon (s : Set (ZMod N)) := Iff.rfl

/-- Distinct nonzero modular-difference characterization of `IsModularGolombRuler`. -/
theorem isModularGolombRuler_iff_sub_eq_sub {N : ℕ} {s : Finset (ZMod N)} :
    IsModularGolombRuler s ↔
      ∀ a₁ ∈ s, ∀ b₁ ∈ s, ∀ a₂ ∈ s, ∀ b₂ ∈ s,
        a₁ ≠ b₁ → a₂ ≠ b₂ → a₁ - b₁ = a₂ - b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  rw [isModularGolombRuler_def, Set.isAddSidon_iff_sub_eq_sub]
  refine ⟨fun h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ _ hsub ↦ h ha₁ hb₁ ha₂ hb₂ hne₁ hsub,
    fun h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hsub ↦ ?_⟩
  have hne₂ : a₂ ≠ b₂ := fun heq ↦ hne₁ (sub_eq_zero.mp (hsub.trans (sub_eq_zero.mpr heq)))
  exact h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hsub

/-- Every classical Golomb ruler $s \subseteq \{0, \dots, v\}$ embeds as an $N$-modular Golomb ruler
in $\mathbb{Z}_N$ whenever $2 v < N$. -/
theorem IsGolombRuler.isModularGolombRuler {s : Finset ℕ} {v N : ℕ}
    (hgr : IsGolombRuler s v) (hvN : 2 * v < N) :
    IsModularGolombRuler (s.image (Nat.cast : ℕ → ZMod N)) := by
  have : NeZero N := ⟨by omega⟩
  rcases isGolombRuler_iff_pos_sub.mp hgr with ⟨hle, hinj⟩
  rw [isModularGolombRuler_iff_sub_eq_sub]
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hne₁ hne₂ hdiff
  rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hy₁ with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨b₂, hb₂, rfl⟩
  have ha₁v := hle a₁ ha₁; have hb₁v := hle b₁ hb₁
  have ha₂v := hle a₂ ha₂; have hb₂v := hle b₂ hb₂
  have hcast_eq : (((a₁ + b₂ : ℕ) : ZMod N)) = ((a₂ + b₁ : ℕ) : ZMod N) := by
    push_cast; linear_combination hdiff
  have hval_eq : a₁ + b₂ = a₂ + b₁ := by
    have hv := congrArg ZMod.val hcast_eq
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hab₁ : a₁ ≠ b₁ := fun h ↦ hne₁ (by rw [h])
  have hab₂ : a₂ ≠ b₂ := fun h ↦ hne₂ (by rw [h])
  rcases lt_or_gt_of_ne hab₁ with hlt₁ | hgt₁
  · have hlt₂ : a₂ < b₂ := by omega
    obtain ⟨rfl, rfl⟩ := hinj a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hlt₁ hlt₂ (by omega)
    exact ⟨rfl, rfl⟩
  · have hgt₂ : b₂ < a₂ := by omega
    obtain ⟨rfl, rfl⟩ := hinj b₁ hb₁ a₁ ha₁ b₂ hb₂ a₂ ha₂ hgt₁ hgt₂ (by omega)
    exact ⟨rfl, rfl⟩

private lemma isGolombRuler_of_isModularGolombRuler {s : Finset ℕ} {v N : ℕ}
    (hle : ∀ a ∈ s, a ≤ v) (hvN : v < N)
    (hmod : IsModularGolombRuler (s.image (Nat.cast : ℕ → ZMod N))) :
    IsGolombRuler s v := by
  have : NeZero N := ⟨by omega⟩
  rw [isGolombRuler_iff_pos_sub]
  rw [isModularGolombRuler_iff_sub_eq_sub] at hmod
  refine ⟨hle, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hlt₁ hlt₂ hdiff ↦ ?_⟩
  have hcast : ∀ {a b : ℕ}, a ∈ s → b ∈ s → (a : ZMod N) = (b : ZMod N) → a = b := by
    intro a b ha hb heq
    have haN : a < N := lt_of_le_of_lt (hle a ha) hvN
    have hbN : b < N := lt_of_le_of_lt (hle b hb) hvN
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hbN] using
      congrArg ZMod.val heq
  have hne₁ : (b₁ : ZMod N) ≠ (a₁ : ZMod N) := fun h ↦ ne_of_gt hlt₁ (hcast hb₁ ha₁ h)
  have hne₂ : (b₂ : ZMod N) ≠ (a₂ : ZMod N) := fun h ↦ ne_of_gt hlt₂ (hcast hb₂ ha₂ h)
  have hsub : (b₁ : ZMod N) - (a₁ : ZMod N) = (b₂ : ZMod N) - (a₂ : ZMod N) := by
    have h₁ : ((b₁ - a₁ : ℕ) : ZMod N) = (b₁ : ZMod N) - (a₁ : ZMod N) :=
      Nat.cast_sub (le_of_lt hlt₁)
    have h₂ : ((b₂ - a₂ : ℕ) : ZMod N) = (b₂ : ZMod N) - (a₂ : ZMod N) :=
      Nat.cast_sub (le_of_lt hlt₂)
    rw [← h₁, ← h₂, hdiff]
  obtain ⟨hb, ha⟩ := hmod _ (Finset.mem_image_of_mem _ hb₁) _ (Finset.mem_image_of_mem _ ha₁)
    _ (Finset.mem_image_of_mem _ hb₂) _ (Finset.mem_image_of_mem _ ha₂) hne₁ hne₂ hsub
  exact ⟨hcast ha₁ ha₂ ha, hcast hb₁ hb₂ hb⟩

private lemma isModularGolombRuler_of_nat_leftInv {m N : ℕ}
    (f : Fin m → ℕ) (hf : ∀ i, f i < N) (inv : ℕ → Fin m × Fin m)
    (hinv : ∀ i j : Fin m, i ≠ j → inv ((f i + N - f j) % N) = (i, j)) :
    IsModularGolombRuler (Finset.univ.image fun i ↦ (f i : ZMod N)) := by
  rw [isModularGolombRuler_iff_sub_eq_sub]
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdiff
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hb₁
  obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp ha₂
  obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb₂
  have hij₁ : i₁ ≠ j₁ := fun h ↦ hne₁ (congrArg (fun i ↦ (f i : ZMod N)) h)
  have hij₂ : i₂ ≠ j₂ := fun h ↦ hne₂ (congrArg (fun i ↦ (f i : ZMod N)) h)
  have hval : ∀ i j : Fin m, ((f i : ZMod N) - (f j : ZMod N)).val = (f i + N - f j) % N := by
    intro i j
    have hle : f j ≤ f i + N := le_trans (le_of_lt (hf j)) (Nat.le_add_left N (f i))
    have hcast : ((f i + N - f j : ℕ) : ZMod N) = (f i : ZMod N) - (f j : ZMod N) := by
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [← hcast, ZMod.val_natCast]
  have hp : (i₁, j₁) = (i₂, j₂) := by
    rw [← hinv i₁ j₁ hij₁, ← hinv i₂ j₂ hij₂, ← hval i₁ j₁, ← hval i₂ j₂, hdiff]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact ⟨rfl, rfl⟩

private def gr12MarksNat : Fin 12 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 12 | 4 => 20 | 5 => 38
  | 6 => 34 | 7 => 81 | 8 => 94 | 9 => 88 | 10 => 104 | 11 => 109

private def gr12DiffInv2D : ℕ → ℕ → Fin 12 × Fin 12
  | 0, 0 => (0, 0) | 0, 1 => (1, 0) | 0, 2 => (2, 1) | 0, 3 => (2, 0)
  | 0, 4 => (5, 6) | 0, 5 => (11, 10) | 0, 6 => (8, 9) | 0, 7 => (9, 7)
  | 0, 8 => (4, 3) | 0, 9 => (3, 2) | 0, 10 => (10, 8) | 0, 11 => (3, 1)
  | 1, 0 => (3, 0) | 1, 1 => (8, 7) | 1, 2 => (6, 4) | 1, 3 => (11, 8)
  | 1, 4 => (10, 9) | 1, 5 => (4, 2) | 1, 6 => (5, 4) | 1, 7 => (4, 1)
  | 1, 8 => (4, 0) | 1, 9 => (11, 9) | 1, 10 => (6, 3) | 1, 11 => (10, 7)
  | 2, 0 => (0, 11) | 2, 1 => (1, 11) | 2, 2 => (5, 3) | 2, 3 => (2, 11)
  | 2, 4 => (11, 7) | 2, 5 => (0, 10) | 2, 6 => (1, 10) | 2, 7 => (6, 2)
  | 2, 8 => (2, 10) | 2, 9 => (6, 1) | 2, 10 => (6, 0) | 2, 11 => (5, 2)
  | 3, 0 => (3, 11) | 3, 1 => (5, 1) | 3, 2 => (5, 0) | 3, 3 => (0, 8)
  | 3, 4 => (1, 8) | 3, 5 => (3, 10) | 3, 6 => (2, 8) | 3, 7 => (7, 5)
  | 3, 8 => (4, 11) | 3, 9 => (0, 9) | 3, 10 => (1, 9) | 3, 11 => (7, 6)
  | 4, 0 => (2, 9) | 4, 1 => (4, 10) | 4, 2 => (9, 5) | 4, 3 => (3, 8)
  | 4, 4 => (0, 7) | 4, 5 => (1, 7) | 4, 6 => (9, 6) | 4, 7 => (2, 7)
  | 4, 8 => (8, 5) | 4, 9 => (3, 9) | 4, 10 => (6, 11) | 4, 11 => (4, 8)
  | 5, 0 => (8, 6) | 5, 1 => (7, 4) | 5, 2 => (5, 11) | 5, 3 => (6, 10)
  | 5, 4 => (3, 7) | 5, 5 => (4, 9) | 5, 6 => (10, 5) | 5, 7 => (5, 10)
  | 5, 8 => (9, 4) | 5, 9 => (7, 3) | 5, 10 => (10, 6) | 5, 11 => (11, 5)
  | 6, 0 => (4, 7) | 6, 1 => (6, 8) | 6, 2 => (8, 4) | 6, 3 => (11, 6)
  | 6, 4 => (9, 3) | 6, 5 => (5, 8) | 6, 6 => (7, 2) | 6, 7 => (6, 9)
  | 6, 8 => (7, 1) | 6, 9 => (7, 0) | 6, 10 => (8, 3) | 6, 11 => (5, 9)
  | 7, 0 => (10, 4) | 7, 1 => (9, 2) | 7, 2 => (6, 7) | 7, 3 => (9, 1)
  | 7, 4 => (9, 0) | 7, 5 => (11, 4) | 7, 6 => (5, 7) | 7, 7 => (8, 2)
  | 7, 8 => (10, 3) | 7, 9 => (8, 1) | 7, 10 => (8, 0) | 7, 11 => (0, 5)
  | 8, 0 => (1, 5) | 8, 1 => (11, 3) | 8, 2 => (2, 5) | 8, 3 => (0, 6)
  | 8, 4 => (1, 6) | 8, 5 => (10, 2) | 8, 6 => (2, 6) | 8, 7 => (10, 1)
  | 8, 8 => (10, 0) | 8, 9 => (7, 11) | 8, 10 => (11, 2) | 8, 11 => (3, 5)
  | 9, 0 => (11, 1) | 9, 1 => (11, 0) | 9, 2 => (7, 10) | 9, 3 => (3, 6)
  | 9, 4 => (9, 11) | 9, 5 => (0, 4) | 9, 6 => (1, 4) | 9, 7 => (4, 5)
  | 9, 8 => (2, 4) | 9, 9 => (9, 10) | 9, 10 => (8, 11) | 9, 11 => (4, 6)
  | 10, 0 => (7, 8) | 10, 1 => (0, 3) | 10, 2 => (1, 3) | 10, 3 => (8, 10)
  | 10, 4 => (2, 3) | 10, 5 => (3, 4) | 10, 6 => (7, 9) | 10, 7 => (9, 8)
  | 10, 8 => (10, 11) | 10, 9 => (6, 5) | 10, 10 => (0, 2) | 10, 11 => (1, 2)
  | 11, 0 => (0, 1) | _, _ => (0, 0)

/-- Concrete verification of the $12$-mark ruler
$\{0, 1, 3, 12, 20, 38, 34, 81, 94, 88, 104, 109\}$: it is both a classical Golomb ruler
$\mathrm{GR}(12, 109)$ and an optimal $133$-modular Golomb ruler of cardinality $12$. -/
theorem example17_gr12_133_witness :
    let grNat : Finset ℕ := {0, 1, 3, 12, 20, 38, 34, 81, 94, 88, 104, 109}
    let grMod : Finset (ZMod 133) := {0, 1, 3, 12, 20, 38, 34, 81, 94, 88, 104, 109}
    grNat.card = 12 ∧ IsGolombRuler grNat 109 ∧
      grMod.card = 12 ∧ IsModularGolombRuler grMod := by
  intro grNat grMod
  have hmod_eq : grMod = Finset.univ.image (fun i ↦ (gr12MarksNat i : ZMod 133)) :=
    Finset.Subset.antisymm (by decide) (by decide)
  have hcast_eq : grNat.image (Nat.cast : ℕ → ZMod 133) = grMod :=
    Finset.Subset.antisymm (by decide) (by decide)
  have hmod : IsModularGolombRuler grMod := by
    rw [hmod_eq]
    exact isModularGolombRuler_of_nat_leftInv gr12MarksNat (by decide)
      (fun d ↦ gr12DiffInv2D (d / 12) (d % 12)) (by decide)
  refine ⟨by decide, isGolombRuler_of_isModularGolombRuler (N := 133) (by decide) (by omega) ?_,
    by decide, hmod⟩
  rwa [hcast_eq]

end GolombRulers

/-! ### 3. Vandermonde Matrices and Moore Matrices -/

section VandermondeAndMoore

/-- The $r \times m$ rectangular Vandermonde matrix $V(x_1, \dots, x_m; r) = (x_j^i)_{0 \le i < r,\,
0 \le j < m}$. -/
def rectVandermonde {R : Type*} [Semiring R] {m : ℕ} (x : Fin m → R) (r : ℕ) :
    Matrix (Fin r) (Fin m) R :=
  Matrix.of fun (i : Fin r) (j : Fin m) ↦ x j ^ (i : ℕ)

/-- Defining equation for `rectVandermonde`. -/
theorem rectVandermonde_def {R : Type*} [Semiring R] {m : ℕ} (x : Fin m → R) (r : ℕ) :
    rectVandermonde x r = Matrix.of fun (i : Fin r) (j : Fin m) ↦ x j ^ (i : ℕ) := rfl

/-- Entrywise evaluation of `rectVandermonde`. -/
@[simp, grind =]
theorem rectVandermonde_apply {R : Type*} [Semiring R] {m : ℕ} (x : Fin m → R) (r : ℕ)
    (i : Fin r) (j : Fin m) : rectVandermonde x r i j = x j ^ (i : ℕ) := rfl

/-- When $m = r$, `rectVandermonde x r` is the transpose of `Matrix.vandermonde x`. -/
theorem rectVandermonde_self_eq_transpose_vandermonde {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) : rectVandermonde x r = (Matrix.vandermonde x)ᵀ := rfl

/-- **Vandermonde determinant formula**: for any $x : \mathrm{Fin}\ r \to R$ over a commutative
ring $R$, $\det(V(x_1, \dots, x_r; r)) = \prod_{0 \le i < j < r} (x_j - x_i)$. -/
theorem det_rectVandermonde_self {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) :
    (rectVandermonde x r).det = ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [rectVandermonde_self_eq_transpose_vandermonde, Matrix.det_transpose, Matrix.det_vandermonde]

/-- The $r \times m$ rectangular $q$-Frobenius Moore matrix
$M(\alpha_1, \dots, \alpha_m; r) = (\alpha_j^{q^i})_{0 \le i < r,\, 0 \le j < m}$. -/
def rectMooreMatrix (q : ℕ) {R : Type*} [Semiring R] {m : ℕ} (α : Fin m → R) (r : ℕ) :
    Matrix (Fin r) (Fin m) R :=
  Matrix.of fun (i : Fin r) (j : Fin m) ↦ α j ^ (q ^ (i : ℕ))

/-- Defining equation for `rectMooreMatrix`. -/
theorem rectMooreMatrix_def (q : ℕ) {R : Type*} [Semiring R] {m : ℕ} (α : Fin m → R) (r : ℕ) :
    rectMooreMatrix q α r = Matrix.of fun (i : Fin r) (j : Fin m) ↦ α j ^ (q ^ (i : ℕ)) := rfl

/-- Entrywise evaluation of `rectMooreMatrix`. -/
@[simp, grind =]
theorem rectMooreMatrix_apply (q : ℕ) {R : Type*} [Semiring R] {m : ℕ} (α : Fin m → R) (r : ℕ)
    (i : Fin r) (j : Fin m) : rectMooreMatrix q α r i j = α j ^ (q ^ (i : ℕ)) := rfl

/-- When $m = r$, `rectMooreMatrix q α r` coincides with `Matrix.frobeniusMooreMatrix q α`. -/
@[simp]
theorem rectMooreMatrix_self (q : ℕ) {R : Type*} [Semiring R] {r : ℕ} (α : Fin r → R) :
    rectMooreMatrix q α r = Matrix.frobeniusMooreMatrix q α := rfl

/-- A vector $c \in F^r$ is a **direction vector** (in the sense of Moore's determinant formula)
if its last nonzero entry is equal to $1$, i.e., there exists $k \in \mathrm{Fin}\ r$ with
$c_k = 1$ and $c_j = 0$ for all $j > k$. -/
def IsDirectionVector {F : Type*} [Zero F] [One F] {r : ℕ} (c : Fin r → F) : Prop :=
  ∃ k : Fin r, c k = 1 ∧ ∀ j : Fin r, k < j → c j = 0

/-- Defining equation for `IsDirectionVector`. -/
theorem isDirectionVector_def {F : Type*} [Zero F] [One F] {r : ℕ} (c : Fin r → F) :
  IsDirectionVector c ↔ ∃ k : Fin r, c k = 1 ∧ ∀ j : Fin r, k < j → c j = 0 := Iff.rfl

/-- Decidability of `IsDirectionVector` over any type with decidable equality. -/
instance instDecidablePredIsDirectionVector {F : Type*} [Zero F] [One F] [DecidableEq F]
    {r : ℕ} : DecidablePred (IsDirectionVector (F := F) (r := r)) :=
  fun _ ↦ Fintype.decidableExistsFintype

/-- The finite set of all direction vectors in $F^r$ whose last nonzero coordinate equals $1$. -/
def directionVectors (F : Type*) [Fintype F] [DecidableEq F] [Zero F] [One F] (r : ℕ) :
    Finset (Fin r → F) := Finset.univ.filter IsDirectionVector

/-- Defining equation for `directionVectors`. -/
theorem directionVectors_def (F : Type*) [Fintype F] [DecidableEq F] [Zero F] [One F] (r : ℕ) :
    directionVectors F r = Finset.univ.filter IsDirectionVector := rfl

/-- Membership characterization for `directionVectors`. -/
@[simp, grind =]
theorem mem_directionVectors {F : Type*} [Fintype F] [DecidableEq F] [Zero F] [One F]
    {r : ℕ} {c : Fin r → F} :
    c ∈ directionVectors F r ↔ IsDirectionVector c := by simp [directionVectors]

private lemma map_frobeniusMooreDet {R S : Type*} [CommRing R] [CommRing S]
    {n : ℕ} (φ : R →+* S) (q : ℕ) (x : Fin n → R) :
    φ (Matrix.frobeniusMooreDet q x) = Matrix.frobeniusMooreDet q (fun j ↦ φ (x j)) := by
  rw [Matrix.frobeniusMooreDet_def, Matrix.frobeniusMooreDet_def]
  refine (RingHom.map_det φ (Matrix.frobeniusMooreMatrix q x)).trans ?_
  congr 1; ext i j; simp

/-- **Moore determinant nested product formula (addition form)**: over any finite field $F$ and
commutative $F$-algebra $R$, for any $\alpha : \mathrm{Fin}\ r \to R$,
$\det(M_{|F|, r}(\alpha)) =
\prod_{k=0}^{r-1} \prod_{v \in F^k} (\alpha_k + \sum_{j < k} v_j \alpha_j)$. -/
theorem det_frobeniusMooreMatrix_eq_prod_add
    {F R : Type*} [Field F] [Fintype F] [CommRing R] [Algebra F R] {r : ℕ}
    (α : Fin r → R) :
    (Matrix.frobeniusMooreMatrix (Fintype.card F) α).det =
      ∏ k : Fin r, ∏ v : Fin k → F,
        (α k + ∑ j : Fin k, v j • α (Fin.castLT j (j.is_lt.trans k.is_lt))) := by
  have hpoly := congrArg (MvPolynomial.aeval α) (MvPolynomial.mooreDetPoly_eq_prod F r)
  have hlhs : MvPolynomial.aeval α (MvPolynomial.mooreDetPoly F r) =
      (Matrix.frobeniusMooreMatrix (Fintype.card F) α).det := by
    change ((MvPolynomial.aeval α : MvPolynomial (Fin r) F →ₐ[F] R).toRingHom)
      (MvPolynomial.mooreDetPoly F r) = _
    rw [MvPolynomial.mooreDetPoly_def,
      map_frobeniusMooreDet ((MvPolynomial.aeval α : MvPolynomial (Fin r) F →ₐ[F] R).toRingHom),
      Matrix.frobeniusMooreDet_def]
    congr 1; ext j; simp
  rw [hlhs, map_prod] at hpoly
  refine hpoly.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp [map_add, map_sum, map_smul]

/-- **Moore determinant nested product formula (subtraction form)**: over any finite field $F$ and
commutative $F$-algebra $R$, for any $\alpha : \mathrm{Fin}\ r \to R$,
$\det(M_{|F|, r}(\alpha)) =
\prod_{k=0}^{r-1} \prod_{v \in F^k} (\alpha_k - \sum_{j < k} v_j \alpha_j)$. -/
theorem det_frobeniusMooreMatrix_eq_prod_sub
    {F R : Type*} [Field F] [Fintype F] [CommRing R] [Algebra F R] {r : ℕ}
    (α : Fin r → R) :
    (Matrix.frobeniusMooreMatrix (Fintype.card F) α).det =
      ∏ k : Fin r, ∏ v : Fin k → F,
        (α k - ∑ j : Fin k, v j • α (Fin.castLT j (j.is_lt.trans k.is_lt))) := by
  rw [det_frobeniusMooreMatrix_eq_prod_add]
  refine Finset.prod_congr rfl fun k _ ↦
    Fintype.prod_equiv (Equiv.neg (Fin k → F)) _ _ fun v ↦ ?_
  simp [Equiv.neg_apply, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

private def mkDirectionVector {F : Type*} [Zero F] [One F] {r : ℕ}
    (k : Fin r) (v : Fin k → F) : Fin r → F :=
  fun j ↦
    if hlt : (j : ℕ) < (k : ℕ) then v ⟨j, hlt⟩
    else if (j : ℕ) = (k : ℕ) then 1 else 0

private lemma isDirectionVector_mkDirectionVector {F : Type*} [Zero F] [One F] {r : ℕ}
    (k : Fin r) (v : Fin k → F) :
    IsDirectionVector (mkDirectionVector k v) := by
  refine ⟨k, by simp [mkDirectionVector], fun j hj ↦ ?_⟩
  have hnotlt : ¬ (j : ℕ) < (k : ℕ) := Nat.not_lt.mpr (le_of_lt hj)
  have hne : (j : ℕ) ≠ (k : ℕ) := ne_of_gt hj
  simp [mkDirectionVector, hnotlt, hne]

private lemma sum_mkDirectionVector_smul
    {F R : Type*} [Semiring F] [AddCommMonoid R] [Module F R] {r : ℕ}
    (k : Fin r) (v : Fin k → F) (α : Fin r → R) :
    ∑ j : Fin r, mkDirectionVector k v j • α j =
      α k + ∑ j : Fin k, v j • α (Fin.castLT j (j.is_lt.trans k.is_lt)) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk : mkDirectionVector k v k • α k = α k := by simp [mkDirectionVector]
  rw [hk]
  congr 1
  let s : Finset (Fin r) := (Finset.univ.erase k).filter fun j : Fin r ↦ (j : ℕ) < (k : ℕ)
  have hsum_s :
      ∑ j ∈ Finset.univ.erase k, mkDirectionVector k v j • α j =
        ∑ j ∈ s, mkDirectionVector k v j • α j := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjs ↦ ?_).symm
    have hnotlt : ¬ (j : ℕ) < (k : ℕ) := fun hlt ↦ hjs (Finset.mem_filter.mpr ⟨hj, hlt⟩)
    have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [mkDirectionVector, hnotlt, hne]
  rw [hsum_s]
  refine Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun b _ ↦ ⟨Fin.castLT b (b.is_lt.trans k.is_lt),
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt b.is_lt, Finset.mem_univ _⟩,
        b.is_lt⟩, rfl⟩)
    fun j hj ↦ ?_
  have hlt : (j : ℕ) < (k : ℕ) := (Finset.mem_filter.mp hj).2
  simp [mkDirectionVector, hlt]

/-- **Moore determinant direction-vector product formula**: over any finite field $F$ and
commutative $F$-algebra $R$, for any $\alpha : \mathrm{Fin}\ r \to R$,
$\det(M_{|F|, r}(\alpha)) =
\prod_{c \in \mathrm{directionVectors}(F, r)} \sum_{j=0}^{r-1} c_j \alpha_j$. -/
theorem det_frobeniusMooreMatrix_eq_prod_directionVectors
    {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [Algebra F R] {r : ℕ}
    (α : Fin r → R) :
    (Matrix.frobeniusMooreMatrix (Fintype.card F) α).det =
      ∏ c ∈ directionVectors F r, ∑ j : Fin r, c j • α j := by
  have hsigma :
      (∏ k : Fin r, ∏ v : Fin k → F,
        (α k + ∑ j : Fin k, v j • α (Fin.castLT j (j.is_lt.trans k.is_lt)))) =
      ∏ p ∈ (Finset.univ : Finset (Fin r)).sigma
        (fun k : Fin r ↦ (Finset.univ : Finset (Fin k → F))),
        (α p.1 + ∑ j : Fin p.1, p.2 j • α (Fin.castLT j (j.is_lt.trans p.1.is_lt))) :=
    (Finset.prod_sigma (Finset.univ : Finset (Fin r))
      (fun k : Fin r ↦ (Finset.univ : Finset (Fin k → F)))
      (fun p : (k : Fin r) × (Fin k → F) ↦
        α p.1 + ∑ j : Fin p.1, p.2 j • α (Fin.castLT j (j.is_lt.trans p.1.is_lt)))).symm
  rw [det_frobeniusMooreMatrix_eq_prod_add, hsigma]
  refine Finset.prod_bij (fun p _ ↦ mkDirectionVector p.1 p.2)
    (fun p _ ↦ mem_directionVectors.mpr (isDirectionVector_mkDirectionVector p.1 p.2))
    (fun p₁ _ p₂ _ h ↦ ?_) (fun c hc ↦ ?_)
    (fun p _ ↦ (sum_mkDirectionVector_smul p.1 p.2 α).symm)
  · have hk : p₁.1 = p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hval := congrFun h p₂.1
        have hnotlt : ¬ (p₂.1 : ℕ) < (p₁.1 : ℕ) := Nat.not_lt.mpr (le_of_lt hlt)
        simp [mkDirectionVector, hnotlt, Fin.val_ne_iff.mpr (ne_of_gt hlt)] at hval
      · have hval := congrFun h p₁.1
        have hnotlt : ¬ (p₁.1 : ℕ) < (p₂.1 : ℕ) := Nat.not_lt.mpr (le_of_lt hgt)
        simp [mkDirectionVector, hnotlt, Fin.val_ne_iff.mpr (ne_of_gt hgt)] at hval
    rcases p₁ with ⟨k₁, v₁⟩
    rcases p₂ with ⟨k₂, v₂⟩
    dsimp only at hk; subst hk
    refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    have hj := congrFun h (Fin.castLT j (j.is_lt.trans k₁.is_lt))
    simpa [mkDirectionVector, j.is_lt] using hj
  · obtain ⟨k, hk1, hk0⟩ := mem_directionVectors.mp hc
    refine ⟨⟨k, fun j ↦ c (Fin.castLT j (j.is_lt.trans k.is_lt))⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    ext j
    dsimp only [mkDirectionVector]
    split_ifs with hlt heq
    · rfl
    · rw [Fin.ext heq, hk1]
    · exact (hk0 j (lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm (Fin.val_ne_iff.mp heq)))).symm

end VandermondeAndMoore

end Papers.arxiv_2511_22183

end
