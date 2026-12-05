module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanja Rukavina, Vladimir D. Tonchev,
   "Symmetric 2-(35,17,8) designs with an automorphism of order 2", arXiv:2503.13722,
   https://arxiv.org/abs/2503.13722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SymmetricOrbitMatrix

/-!
# Order-2 Automorphism Orbit-Matrix Exclusion for Symmetric `2-(35, 17, 8)` Designs

Formalization of the orbit-matrix fixed-point restrictions for order-$2$ automorphisms of
symmetric $2$-$(35, 17, 8)$ designs in Section 2 of Rukavina and Tonchev
(`arXiv:2503.13722`, `main.tex`), under standard Lean axioms:

1. **Order-2 fixed-point parity and bounds**: for any nontrivial order-$2$ automorphism of a
   symmetric $2$-$(35, 17, 8)$ design, the fixed-point count $f$ is odd, satisfies $3 \le f \le 17$,
   and hence lies in $\{3, 5, 7, 9, 11, 13, 15, 17\}$.
2. **Involution orbit decomposition and orbit-matrix equations**: extraction of the canonical point
   and block orbits under $\langle g \rangle$, showing every orbit has length $1$ or $2$, matching
   fixed-point counts $f$ and $(v - f)/2$ non-fixed orbits of length $2$, together with the
   row-sum and inner-product orbit-matrix equations.
3. **Elimination of $f = 17$ and $f = 13$**:
   - For $f = 17$, every non-fixed block-orbit row has $a = 8$ fixed ones and all $9$ non-fixed
     entries equal to $1$, making even two distinct rows incompatible with the off-diagonal
     orbit-matrix equation.
   - For $f = 13$, every non-fixed block-orbit row has $n_1 = 9$, $a + 2 n_2 = 8$, and
     $n_0 + n_2 = 2$, yielding the three row types $(8, 0, 9, 2)$, $(6, 1, 9, 1)$, and
     $(4, 2, 9, 0)$. Any family of $m$ such rows satisfying the pairwise orbit-matrix equations
     satisfies $m \le 8$ (via centering, the $2$-element intersection star lemma for $m \ge 4$,
     and a $\mathbb{Z}$-quadratic form), excluding $m = 11$ and proving $f \in \{3, 5, 7, 9, 11,
     15\}$.
4. **Sharp $8 \times 24$ Type-2 realization**: an explicit `8 × 24` matrix of Type-2 rows
   satisfying the orbit-matrix inner-product equations and column-sum feasibility bounds, showing
   that $m = 8$ is best possible.

## Main declarations

- `Papers.«arxiv-2503.13722».fixed_point_bounds_and_parity_of_aut`,
  `Papers.«arxiv-2503.13722».fixed_point_bounds_and_parity`: order-$2$ fixed-point parity and
  bounds $3 \le f \le 17$.
- `Papers.«arxiv-2503.13722».involution_orbitMatrix_equations`: canonical orbit-matrix equations
  for an involution of a symmetric $(v, k, \lambda)$-BIBD.
- `Papers.«arxiv-2503.13722».nonFixedRow_counts_of_35_17_8`,
  `Papers.«arxiv-2503.13722».f17_nonFixedRow_all_one`,
  `Papers.«arxiv-2503.13722».f17_card_le_one_of_nonFixedRows`,
  `Papers.«arxiv-2503.13722».f13_nonFixedRow_three_types`,
  `Papers.«arxiv-2503.13722».card_le_eight_of_nonFixedRows_f13`: row classification and exact
  impossibility bounds for $f = 17$ and $f = 13$.
- `Papers.«arxiv-2503.13722».card_fixedPoints_ne_13_and_ne_17_of_aut`,
  `Papers.«arxiv-2503.13722».fixedPoints_in_allowed_set_of_aut`,
  `Papers.«arxiv-2503.13722».lemma_2_1`,
  `Papers.«arxiv-2503.13722».fixedPoints_in_allowed_set`: exclusion of $f \in \{13, 17\}$ and
  restriction to $\{3, 5, 7, 9, 11, 15\}$.
- `Papers.«arxiv-2503.13722».eightByTwentyFourOrbitSubmatrix`,
  `Papers.«arxiv-2503.13722».eightByTwentyFourOrbitSubmatrix_isTypeTwo`,
  `Papers.«arxiv-2503.13722».eightByTwentyFourOrbitSubmatrix_eq2`,
  `Papers.«arxiv-2503.13722».eightByTwentyFourOrbitSubmatrix_colSums`,
  `Papers.«arxiv-2503.13722».f13_sharp_eight_rows_witness`: sharp $8 \times 24$ Type-2 matrix.

## Source correspondence

- `main.tex`, Section 2:
  - Fixed-point parity and range $3 \le f \le 17$: `fixed_point_bounds_and_parity`.
  - Orbit-matrix row-sum and inner-product equations: `involution_orbitMatrix_equations`.
  - Exclusion of $f \in \{13, 17\}$: `lemma_2_1`, `card_le_eight_of_nonFixedRows_f13`.
  - Fixed-point spectrum $\{3, 5, 7, 9, 11, 15\}$: `fixedPoints_in_allowed_set`.
-/

@[expose] public section

namespace Papers.arxiv_2503_13722

section FixedPointBoundsAndParity

/-- For any nontrivial order-`2` automorphism `g` (`g ^ 2 = 1`, `g ≠ 1`) of an indexed symmetric
`2-(35, 17, 8)` design, the number of fixed points `f` is odd, satisfies `3 ≤ f ≤ 17`, and lies in
`{3, 5, 7, 9, 11, 13, 15, 17}`. -/
theorem fixed_point_bounds_and_parity_of_aut {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} (hB : BlockIncidence.IsBIBD blocks 35 17 8)
    (hcard : Fintype.card B = 35) {g : BlockIncidence.Aut blocks} (hg2 : g ^ 2 = 1)
    (hg_ne : g ≠ 1) :
    let f := Fintype.card {p : P // g.pointEquiv p = p}
    Odd f ∧ 3 ≤ f ∧ f ≤ 17 ∧ f ∈ ({3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ) := by
  dsimp only
  have hodd : Odd (Fintype.card {p : P // g.pointEquiv p = p}) := by
    rw [← Nat.not_even_iff_odd, ← hB.even_v_iff_even_card_fixedPoints_of_sq_eq_one hg2]
    decide
  have hne1 : Fintype.card {p : P // g.pointEquiv p = p} ≠ 1 :=
    hB.card_fixedPoints_ne_one_of_even_l hcard (by decide) hg2 hg_ne (by decide)
  have hle : Fintype.card {p : P // g.pointEquiv p = p} + 2 * (17 - 8) ≤ 35 :=
    hB.card_fixedPoints_add_two_mul_sub_le_of_sq_eq_one hcard (by decide) hg2 hg_ne
  have hmod : Fintype.card {p : P // g.pointEquiv p = p} % 2 = 1 := Nat.odd_iff.mp hodd
  have hmem : Fintype.card {p : P // g.pointEquiv p = p} ∈
      ({3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ) := by
    have hcases :
        Fintype.card {p : P // g.pointEquiv p = p} = 3 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 5 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 7 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 9 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 11 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 13 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 15 ∨
          Fintype.card {p : P // g.pointEquiv p = p} = 17 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact ⟨hodd, by omega, by omega, hmem⟩

/-- For any nontrivial order-`2` permutation `g` preserving a symmetric `2-(35, 17, 8)` design
`B : Finset (Finset V)`, the number of fixed points `f` is odd, satisfies `3 ≤ f ≤ 17`, and lies in
`{3, 5, 7, 9, 11, 13, 15, 17}`. -/
theorem fixed_point_bounds_and_parity {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8) {g : Equiv.Perm V}
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    let f := Fintype.card {p : V // g p = p}
    Odd f ∧ 3 ≤ f ∧ f ≤ 17 ∧ f ∈ ({3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ) := by
  dsimp only
  have hodd : Odd (Fintype.card {p : V // g p = p}) := by
    rw [← Nat.not_even_iff_odd, ← hB.even_v_iff_even_card_fixedPoints hg2]
    decide
  have hne1 : Fintype.card {p : V // g p = p} ≠ 1 :=
    hB.card_fixedPoints_ne_one_of_even_l (by decide) hg hg2 hg_ne (by decide)
  have hle : Fintype.card {p : V // g p = p} + 2 * (17 - 8) ≤ 35 :=
    hB.card_fixedPoints_add_two_mul_sub_le (by decide) hg hg2 hg_ne
  have hmod : Fintype.card {p : V // g p = p} % 2 = 1 := Nat.odd_iff.mp hodd
  have hmem : Fintype.card {p : V // g p = p} ∈
      ({3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ) := by
    have hcases :
        Fintype.card {p : V // g p = p} = 3 ∨
          Fintype.card {p : V // g p = p} = 5 ∨
          Fintype.card {p : V // g p = p} = 7 ∨
          Fintype.card {p : V // g p = p} = 9 ∨
          Fintype.card {p : V // g p = p} = 11 ∨
          Fintype.card {p : V // g p = p} = 13 ∨
          Fintype.card {p : V // g p = p} = 15 ∨
          Fintype.card {p : V // g p = p} = 17 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact ⟨hodd, by omega, by omega, hmem⟩

end FixedPointBoundsAndParity

section InvolutionOrbitEquations

private lemma zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {g : G} (hg2 : g ^ 2 = 1)
    (n : ℤ) : g ^ n = 1 ∨ g ^ n = g := by
  have h2 : g ^ (2 : ℤ) = 1 := by simpa using congrArg id hg2
  have hn : 2 * (n / 2) + n % 2 = n := by omega
  have hsplit : g ^ n = g ^ (n % 2) := by
    conv_lhs => rw [← hn, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rw [hsplit]
  rcases Int.emod_two_eq_zero_or_one n with hm | hm <;> simp [hm]

private lemma orbitFinset_involution_eq_pair {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (H : Subgroup (Equiv.Perm α)) (hσ_mem : σ ∈ H)
    (hH : ∀ τ ∈ H, τ = 1 ∨ τ = σ) (x : α) :
    MulAction.orbitFinset H α (Quotient.mk (MulAction.orbitRel H α) x) = {x, σ x} := by
  ext y
  rw [MulAction.mem_orbitFinset_mk_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨τ, rfl⟩
    rcases hH τ.1 τ.2 with h1 | hσ
    · left; change τ.1 x = x; rw [h1]; rfl
    · right; change τ.1 x = σ x; rw [hσ]
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨⟨σ, hσ_mem⟩, rfl⟩

private lemma card_orbitFinset_involution_eq_one_or_two {α : Type*} [Fintype α]
    {σ : Equiv.Perm α} (H : Subgroup (Equiv.Perm α)) (hσ_mem : σ ∈ H)
    (hH : ∀ τ ∈ H, τ = 1 ∨ τ = σ) (q : Quotient (MulAction.orbitRel H α)) :
    (MulAction.orbitFinset H α q).card = 1 ∨ (MulAction.orbitFinset H α q).card = 2 := by
  classical
  refine Quotient.inductionOn q fun x ↦ ?_
  rw [orbitFinset_involution_eq_pair H hσ_mem hH x]
  by_cases hx : σ x = x
  · left; rw [hx, Finset.pair_eq_singleton, Finset.card_singleton]
  · right; exact Finset.card_pair (Ne.symm hx)

private lemma card_fixed_orbits_involution_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (H : Subgroup (Equiv.Perm α)) (hσ_mem : σ ∈ H)
    (hH : ∀ τ ∈ H, τ = 1 ∨ τ = σ)
    [Fintype (Quotient (MulAction.orbitRel H α))] :
    Fintype.card {q : Quotient (MulAction.orbitRel H α) //
        (MulAction.orbitFinset H α q).card = 1} =
      Fintype.card {x : α // σ x = x} := by
  symm
  refine Fintype.card_of_bijective
    (f := fun x : {x : α // σ x = x} ↦
      (⟨Quotient.mk (MulAction.orbitRel H α) x.1, by
        rw [orbitFinset_involution_eq_pair H hσ_mem hH x.1, x.2, Finset.pair_eq_singleton,
          Finset.card_singleton]⟩ :
        {q : Quotient (MulAction.orbitRel H α) // (MulAction.orbitFinset H α q).card = 1}))
    ⟨fun x₁ x₂ heq ↦ Subtype.ext ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hqmk : Quotient.mk (MulAction.orbitRel H α) x₁.1 =
        Quotient.mk (MulAction.orbitRel H α) x₂.1 := congrArg Subtype.val heq
    have hmem : x₁.1 ∈ MulAction.orbitFinset H α (Quotient.mk (MulAction.orbitRel H α) x₂.1) :=
      (MulAction.mem_orbitFinset_iff).mpr hqmk
    rw [orbitFinset_involution_eq_pair H hσ_mem hH x₂.1, x₂.2, Finset.pair_eq_singleton,
      Finset.mem_singleton] at hmem
    exact hmem
  · refine Quotient.inductionOn q (fun x hx ↦ ?_) hq
    have hfix : σ x = x := by
      by_contra hne
      rw [orbitFinset_involution_eq_pair H hσ_mem hH x, Finset.card_pair (Ne.symm hne)] at hx
      omega
    exact ⟨⟨x, hfix⟩, Subtype.ext rfl⟩

private lemma two_mul_card_nonFixed_orbits_add_fixed_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (H : Subgroup (Equiv.Perm α)) (hσ_mem : σ ∈ H)
    (hH : ∀ τ ∈ H, τ = 1 ∨ τ = σ)
    [Fintype (Quotient (MulAction.orbitRel H α))] :
    2 * Fintype.card {q : Quotient (MulAction.orbitRel H α) //
        (MulAction.orbitFinset H α q).card = 2} +
      Fintype.card {x : α // σ x = x} = Fintype.card α := by
  classical
  have hsum : Fintype.card α =
      ∑ q : Quotient (MulAction.orbitRel H α), (MulAction.orbitFinset H α q).card := by
    rw [← Finset.card_univ, ← MulAction.biUnion_orbitFinset (G := H) (X := α),
      Finset.card_biUnion fun q₁ _ q₂ _ hne ↦
        MulAction.pairwiseDisjoint_orbitFinset (Set.mem_univ q₁) (Set.mem_univ q₂) hne]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Quotient (MulAction.orbitRel H α)))
    (fun q ↦ (MulAction.orbitFinset H α q).card = 1)
    (fun q ↦ (MulAction.orbitFinset H α q).card)
  rw [← hsum] at hsplit
  have hfix_sum : ∑ q ∈ (Finset.univ : Finset (Quotient (MulAction.orbitRel H α))).filter
      (fun q ↦ (MulAction.orbitFinset H α q).card = 1), (MulAction.orbitFinset H α q).card =
      Fintype.card {x : α // σ x = x} := by
    rw [Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2, Finset.sum_const,
      smul_eq_mul, mul_one, ← Fintype.card_subtype,
      card_fixed_orbits_involution_eq H hσ_mem hH]
  have hnon_filter : (Finset.univ : Finset (Quotient (MulAction.orbitRel H α))).filter
      (fun q ↦ ¬ (MulAction.orbitFinset H α q).card = 1) =
      (Finset.univ : Finset (Quotient (MulAction.orbitRel H α))).filter
        (fun q ↦ (MulAction.orbitFinset H α q).card = 2) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases card_orbitFinset_involution_eq_one_or_two H hσ_mem hH q with h1 | h2
    · simp [h1]
    · simp [h2]
  have hnon_sum : ∑ q ∈ (Finset.univ : Finset (Quotient (MulAction.orbitRel H α))).filter
      (fun q ↦ ¬ (MulAction.orbitFinset H α q).card = 1),
      (MulAction.orbitFinset H α q).card =
      2 * Fintype.card {q : Quotient (MulAction.orbitRel H α) //
        (MulAction.orbitFinset H α q).card = 2} := by
    rw [hnon_filter, Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2,
      Finset.sum_const, smul_eq_mul, mul_comm, ← Fintype.card_subtype]
  omega

/-- Canonical orbit-matrix extraction and Equations (1) and (2) for an involution `g` (`g ^ 2 = 1`)
acting on an incomplete symmetric `(v, k, l)`-BIBD (`2 ≤ v`, `k < v`, `Fintype.card B = v`):
every point and block orbit under `⟨g⟩` has size `1` or `2`, there are `f` fixed point/block
orbits and `(v - f) / 2` non-fixed point/block orbits, fixed-column entries are `0` or `1`,
non-fixed-column entries are at most `2`, and every non-fixed block-orbit row satisfies the split
row-sum and inner-product identities. -/
theorem involution_orbitMatrix_equations {P B : Type*} [Fintype P] [Fintype B]
    [DecidableEq P] [DecidableEq B] {blocks : B → Finset P} {v k l : ℕ}
    (hB : BlockIncidence.IsBIBD blocks v k l) (hcard : Fintype.card B = v)
    (hv : 2 ≤ v) (hkv : k < v) {g : BlockIncidence.Aut blocks} (hg2 : g ^ 2 = 1) :
    let G := Subgroup.zpowers g
    let GP := G.map (BlockIncidence.autToPointPerm blocks)
    let GB := G.map (BlockIncidence.autToBlockPerm blocks)
    let _ : Fintype (Quotient (MulAction.orbitRel GP P)) := Fintype.ofFinite _
    let _ : Fintype (Quotient (MulAction.orbitRel GB B)) := Fintype.ofFinite _
    let P_orb := MulAction.orbitFinset GP P
    let B_orb := MulAction.orbitFinset GB B
    let O := BlockIncidence.subgroupOrbitMatrix blocks P_orb B_orb
    let f := Fintype.card {p : P // g.pointEquiv p = p}
    BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O ∧
      (∀ j, (P_orb j).card = 1 ∨ (P_orb j).card = 2) ∧
      (∀ s, (B_orb s).card = 1 ∨ (B_orb s).card = 2) ∧
      Fintype.card {j // (P_orb j).card = 1} = f ∧
      Fintype.card {s // (B_orb s).card = 1} = f ∧
      2 * Fintype.card {j // (P_orb j).card = 2} = v - f ∧
      2 * Fintype.card {s // (B_orb s).card = 2} = v - f ∧
      (∀ s j, (P_orb j).card = 1 → O s j ≤ 1) ∧
      (∀ s j, (P_orb j).card = 2 → O s j ≤ 2) ∧
      (∀ s, (∑ j : {j // (P_orb j).card = 1}, O s j.1) +
        (∑ j : {j // (P_orb j).card = 2}, O s j.1) = k) ∧
      (∀ s, (B_orb s).card = 2 →
        2 * (∑ j : {j // (P_orb j).card = 1}, O s j.1 * O s j.1) +
          (∑ j : {j // (P_orb j).card = 2}, O s j.1 * O s j.1) = k + l) ∧
      (∀ s t, (B_orb s).card = 2 → (B_orb t).card = 2 → s ≠ t →
        2 * (∑ j : {j // (P_orb j).card = 1}, O s j.1 * O t j.1) +
          (∑ j : {j // (P_orb j).card = 2}, O s j.1 * O t j.1) = 2 * l) := by
  classical
  let G := Subgroup.zpowers g
  let GP := G.map (BlockIncidence.autToPointPerm blocks)
  let GB := G.map (BlockIncidence.autToBlockPerm blocks)
  let _ : Fintype (Quotient (MulAction.orbitRel GP P)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel GB B)) := Fintype.ofFinite _
  let P_orb := MulAction.orbitFinset GP P
  let B_orb := MulAction.orbitFinset GB B
  let O := BlockIncidence.subgroupOrbitMatrix blocks P_orb B_orb
  have hO : BlockIncidence.IsOrbitMatrix blocks P_orb B_orb O :=
    BlockIncidence.isOrbitMatrix_subgroupOrbitMatrix_orbitFinset blocks G
  have hP_mem : g.pointEquiv ∈ GP := ⟨g, Subgroup.mem_zpowers g, rfl⟩
  have hB_mem : BlockIncidence.Aut.blockEquiv g ∈ GB := ⟨g, Subgroup.mem_zpowers g, rfl⟩
  have hGP_cases : ∀ τ ∈ GP, τ = 1 ∨ τ = g.pointEquiv := by
    rintro τ ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rcases zpow_eq_one_or_self_of_sq_eq_one hg2 n with hn | hn <;> rw [hn]
    · left; rw [map_one]
    · right; rfl
  have hGB_cases : ∀ τ ∈ GB, τ = 1 ∨ τ = BlockIncidence.Aut.blockEquiv g := by
    rintro τ ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rcases zpow_eq_one_or_self_of_sq_eq_one hg2 n with hn | hn <;> rw [hn]
    · left; rw [map_one]
    · right; rfl
  have hP_card : ∀ j, (P_orb j).card = 1 ∨ (P_orb j).card = 2 :=
    card_orbitFinset_involution_eq_one_or_two GP hP_mem hGP_cases
  have hB_card : ∀ s, (B_orb s).card = 1 ∨ (B_orb s).card = 2 :=
    card_orbitFinset_involution_eq_one_or_two GB hB_mem hGB_cases
  have hfixP : Fintype.card {j // (P_orb j).card = 1} =
      Fintype.card {p : P // g.pointEquiv p = p} :=
    card_fixed_orbits_involution_eq GP hP_mem hGP_cases
  have hfixB : Fintype.card {s // (B_orb s).card = 1} =
      Fintype.card {p : P // g.pointEquiv p = p} :=
    (card_fixed_orbits_involution_eq GB hB_mem hGB_cases).trans
      (hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv g).symm
  have hnonP : 2 * Fintype.card {j // (P_orb j).card = 2} =
      v - Fintype.card {p : P // g.pointEquiv p = p} := by
    have h2 : 2 * Fintype.card {j // (P_orb j).card = 2} +
        Fintype.card {p : P // g.pointEquiv p = p} = Fintype.card P :=
      two_mul_card_nonFixed_orbits_add_fixed_eq GP hP_mem hGP_cases
    rw [hB.card_points] at h2
    omega
  have hnonB : 2 * Fintype.card {s // (B_orb s).card = 2} =
      v - Fintype.card {p : P // g.pointEquiv p = p} := by
    have h2 : 2 * Fintype.card {s // (B_orb s).card = 2} +
        Fintype.card {b : B // BlockIncidence.Aut.blockEquiv g b = b} = Fintype.card B :=
      two_mul_card_nonFixed_orbits_add_fixed_eq GB hB_mem hGB_cases
    rw [hcard, ← hB.card_fixedPoints_pointEquiv_eq_blockEquiv hcard hkv g] at h2
    omega
  have hle1 : ∀ s j, (P_orb j).card = 1 → O s j ≤ 1 := fun s j hj ↦ by
    rcases hO.orbitEntry_eq_zero_or_one_of_card_pointOrbit_eq_one s hj with h0 | h1 <;> omega
  have hle2 : ∀ s j, (P_orb j).card = 2 → O s j ≤ 2 := fun s j hj ↦ by
    obtain ⟨i, hi⟩ := hO.2.2.2.1 s
    have he := hO.2.2.2.2.2.2.1 s j i hi
    exact hj ▸ he ▸ Finset.card_le_card Finset.inter_subset_right
  have hsum_split : ∀ (F : Quotient (MulAction.orbitRel GP P) → ℕ),
      ∑ j, F j = (∑ j : {j // (P_orb j).card = 1}, F j.1) +
        (∑ j : {j // (P_orb j).card = 2}, F j.1) := fun F ↦ by
    have h1 := Fintype.sum_subtype_add_sum_subtype (fun j ↦ (P_orb j).card = 1) F
    rw [← h1]
    congr 1
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ ?_) _ _ fun _ ↦ rfl
    rcases hP_card j with hc | hc
    · simp [hc]
    · simp [hc]
  have heq1 : ∀ s, (∑ j : {j // (P_orb j).card = 1}, O s j.1) +
      (∑ j : {j // (P_orb j).card = 2}, O s j.1) = k := fun s ↦ by
    rw [← hsum_split (fun j ↦ O s j)]
    exact hO.sum_orbitEntry_row_eq_of_isBIBD hB s
  have heq2_gen : ∀ s t, (B_orb t).card = 2 →
      2 * (∑ j : {j // (P_orb j).card = 1}, O s j.1 * O t j.1) +
        (∑ j : {j // (P_orb j).card = 2}, O s j.1 * O t j.1) =
        2 * l + if s = t then k - l else 0 := fun s t ht ↦ by
    have hq := hO.sum_orbitEntry_mul_div_card_pointOrbit_eq_of_isBIBD hB hcard hkv s t
    have hq2 := congrArg (2 * ·) hq
    rw [Finset.mul_sum] at hq2
    have hsub1 : ∀ j : {j // (P_orb j).card = 1},
        (2 : ℚ) * ((O s j.1 : ℚ) * (O t j.1 : ℚ) / ((P_orb j.1).card : ℚ)) =
          (2 : ℚ) * ((O s j.1 : ℚ) * (O t j.1 : ℚ)) := fun j ↦ by
      rw [j.2]; push_cast; ring
    have hsplit_q := Fintype.sum_subtype_add_sum_subtype
      (fun j ↦ (P_orb j).card = 1)
      (fun j ↦ (2 : ℚ) * ((O s j : ℚ) * (O t j : ℚ) / ((P_orb j).card : ℚ)))
    have heq_non : ∑ j : {j // (P_orb j).card ≠ 1},
        (2 : ℚ) * ((O s j.1 : ℚ) * (O t j.1 : ℚ) / ((P_orb j.1).card : ℚ)) =
        ∑ j : {j // (P_orb j).card = 2}, ((O s j.1 * O t j.1 : ℕ) : ℚ) := by
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun j ↦ by
          rcases hP_card j with hc | hc
          · simp [hc]
          · simp [hc])
        _ (fun j : {j // (P_orb j).card = 2} ↦ ((O s j.1 * O t j.1 : ℕ) : ℚ)) fun j ↦ ?_
      have hj2 : (P_orb j.1).card = 2 := by
        rcases hP_card j.1 with h1 | h2
        · exact absurd h1 j.2
        · exact h2
      change (2 : ℚ) * ((O s j.1 : ℚ) * (O t j.1 : ℚ) / ((P_orb j.1).card : ℚ)) =
        ((O s j.1 * O t j.1 : ℕ) : ℚ)
      rw [hj2]; push_cast; ring
    have hlhs_q : ∑ j : Quotient (MulAction.orbitRel GP P),
        (2 : ℚ) * ((O s j : ℚ) * (O t j : ℚ) / ((P_orb j).card : ℚ)) =
        ((2 * (∑ j : {j // (P_orb j).card = 1}, O s j.1 * O t j.1) +
          (∑ j : {j // (P_orb j).card = 2}, O s j.1 * O t j.1) : ℕ) : ℚ) := by
      rw [← hsplit_q, heq_non, Finset.sum_congr rfl fun j _ ↦ hsub1 j, ← Finset.mul_sum]
      push_cast; rfl
    have hlk : l ≤ k := (hB.lt_k_of_card_eq hcard hv hkv).le
    have hrhs_q : (2 : ℚ) * ((l : ℚ) + if s = t then ((k : ℚ) - (l : ℚ)) /
          ((B_orb t).card : ℚ) else 0) =
        ((2 * l + if s = t then k - l else 0 : ℕ) : ℚ) := by
      rw [ht]
      split_ifs with hst
      · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlk]; push_cast; ring
      · push_cast; ring
    exact Nat.cast_injective (hlhs_q.symm.trans (hq2.trans hrhs_q))
  have hlk : l ≤ k := (hB.lt_k_of_card_eq hcard hv hkv).le
  have heq2_diag : ∀ s, (B_orb s).card = 2 →
      2 * (∑ j : {j // (P_orb j).card = 1}, O s j.1 * O s j.1) +
        (∑ j : {j // (P_orb j).card = 2}, O s j.1 * O s j.1) = k + l := fun s hs ↦ by
    have hd := heq2_gen s s hs
    simp only [↓reduceIte] at hd
    omega
  have heq2_off : ∀ s t, (B_orb s).card = 2 → (B_orb t).card = 2 → s ≠ t →
      2 * (∑ j : {j // (P_orb j).card = 1}, O s j.1 * O t j.1) +
        (∑ j : {j // (P_orb j).card = 2}, O s j.1 * O t j.1) = 2 * l := fun s t _ ht hst ↦ by
    have ho := heq2_gen s t ht
    simp only [hst, ↓reduceIte, add_zero] at ho
    exact ho
  exact ⟨hO, hP_card, hB_card, hfixP, hfixB, hnonP, hnonB, hle1, hle2, heq1, heq2_diag, heq2_off⟩

end InvolutionOrbitEquations

section NonFixedRowAnalysis

private lemma card_filter_add_card_filter_eq_of_le_two {α : Type*} [Fintype α]
    (f : α → ℕ) (hf : ∀ j, f j ≤ 2) :
    (Finset.univ.filter fun j ↦ f j = 0).card +
      (Finset.univ.filter fun j ↦ f j = 1).card +
      (Finset.univ.filter fun j ↦ f j = 2).card = Fintype.card α := by
  have hpt : ∀ j ∈ (Finset.univ : Finset α), 1 = (if f j = 0 then 1 else 0) +
      (if f j = 1 then 1 else 0) + (if f j = 2 then 1 else 0) := fun j _ ↦ by
    have := hf j; interval_cases f j <;> rfl
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum.symm

private lemma sum_eq_card_filter_add_two_mul_of_le_two {α : Type*} [Fintype α]
    (f : α → ℕ) (hf : ∀ j, f j ≤ 2) :
    ∑ j : α, f j = (Finset.univ.filter fun j ↦ f j = 1).card +
      2 * (Finset.univ.filter fun j ↦ f j = 2).card := by
  have hpt : ∀ j ∈ (Finset.univ : Finset α),
      f j = (if f j = 1 then 1 else 0) + 2 * (if f j = 2 then 1 else 0) := fun j _ ↦ by
    have := hf j; interval_cases f j <;> decide
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum

private lemma sum_sq_eq_card_filter_add_four_mul_of_le_two {α : Type*} [Fintype α]
    (f : α → ℕ) (hf : ∀ j, f j ≤ 2) :
    ∑ j : α, f j * f j = (Finset.univ.filter fun j ↦ f j = 1).card +
      4 * (Finset.univ.filter fun j ↦ f j = 2).card := by
  have hpt : ∀ j ∈ (Finset.univ : Finset α),
      f j * f j = (if f j = 1 then 1 else 0) + 4 * (if f j = 2 then 1 else 0) := fun j _ ↦ by
    have := hf j; interval_cases f j <;> decide
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  exact hsum

/-- Any non-fixed block-orbit row of a symmetric `2-(35, 17, 8)` design under an involution has
exactly `n₁ = 9` entries equal to `1` in the non-fixed part, satisfies `a + 2 * n₂ = 8` where `a`
is the number of `1`s in the fixed part and `n₂` is the number of `2`s in the non-fixed part,
and satisfies `n₀ + n₂ + 9 = |NonFix|`. -/
theorem nonFixedRow_counts_of_35_17_8 {Fix NonFix : Type*} [Fintype Fix] [Fintype NonFix]
    (rowF : Fix → ℕ) (rowN : NonFix → ℕ)
    (hrowF_le : ∀ r, rowF r ≤ 1) (hrowN_le : ∀ j, rowN j ≤ 2)
    (heq1 : ∑ r, rowF r + ∑ j, rowN j = 17)
    (heq2 : 2 * ∑ r, rowF r * rowF r + ∑ j, rowN j * rowN j = 25) :
    let a := ∑ r, rowF r
    let n₀ := (Finset.univ.filter fun j ↦ rowN j = 0).card
    let n₁ := (Finset.univ.filter fun j ↦ rowN j = 1).card
    let n₂ := (Finset.univ.filter fun j ↦ rowN j = 2).card
    n₁ = 9 ∧ a + 2 * n₂ = 8 ∧ n₀ + n₂ + 9 = Fintype.card NonFix := by
  dsimp only
  have hFsq : ∑ r, rowF r * rowF r = ∑ r, rowF r := Finset.sum_congr rfl fun r _ ↦ by
    have := hrowF_le r; interval_cases rowF r <;> decide
  have hN_tot := card_filter_add_card_filter_eq_of_le_two rowN hrowN_le
  have hN_sum := sum_eq_card_filter_add_two_mul_of_le_two rowN hrowN_le
  have hN_sq := sum_sq_eq_card_filter_add_four_mul_of_le_two rowN hrowN_le
  rw [hN_sum] at heq1
  rw [hFsq, hN_sq] at heq2
  exact ⟨by omega, by omega, by omega⟩

/-- When `f = 17` (`|NonFix| = 9`), every non-fixed block-orbit row has `8` ones in the fixed
part and every non-fixed entry equal to `1`. -/
theorem f17_nonFixedRow_all_one {Fix NonFix : Type*} [Fintype Fix] [Fintype NonFix]
    (hNonFix : Fintype.card NonFix = 9) (rowF : Fix → ℕ) (rowN : NonFix → ℕ)
    (hrowF_le : ∀ r, rowF r ≤ 1) (hrowN_le : ∀ j, rowN j ≤ 2)
    (heq1 : ∑ r, rowF r + ∑ j, rowN j = 17)
    (heq2 : 2 * ∑ r, rowF r * rowF r + ∑ j, rowN j * rowN j = 25) :
    ∑ r, rowF r = 8 ∧ ∀ j, rowN j = 1 := by
  have hcnt := nonFixedRow_counts_of_35_17_8 rowF rowN hrowF_le hrowN_le heq1 heq2
  dsimp only at hcnt
  rw [hNonFix] at hcnt
  have hn1 : (Finset.univ.filter fun j ↦ rowN j = 1).card = Fintype.card NonFix := by omega
  have hall : ∀ j : NonFix, rowN j = 1 := fun j ↦ by
    have hmem : j ∈ Finset.univ.filter (fun j ↦ rowN j = 1) := by
      have heq : Finset.univ.filter (fun j ↦ rowN j = 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hn1)
      rw [heq]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hmem).2
  exact ⟨by omega, hall⟩

/-- When `f = 17` (`|NonFix| = 9`), at most one non-fixed block-orbit row can satisfy the
orbit-matrix equations. -/
theorem f17_card_le_one_of_nonFixedRows {S Fix NonFix : Type*} [Fintype S] [DecidableEq S]
    [Fintype Fix] [Fintype NonFix] (hNonFix : Fintype.card NonFix = 9) (rowF : S → Fix → ℕ)
    (rowN : S → NonFix → ℕ) (hrowF_le : ∀ s r, rowF s r ≤ 1) (hrowN_le : ∀ s j, rowN s j ≤ 2)
    (heq1 : ∀ s, ∑ r, rowF s r + ∑ j, rowN s j = 17)
    (heq2 : ∀ s t, 2 * ∑ r, rowF s r * rowF t r + ∑ j, rowN s j * rowN t j =
      16 + if s = t then 9 else 0) :
    Fintype.card S ≤ 1 := by
  by_contra hgt
  obtain ⟨s, t, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card S)
  have hs := f17_nonFixedRow_all_one hNonFix (rowF s) (rowN s) (hrowF_le s) (hrowN_le s)
    (heq1 s) (by simpa using heq2 s s)
  have ht := f17_nonFixedRow_all_one hNonFix (rowF t) (rowN t) (hrowF_le t) (hrowN_le t)
    (heq1 t) (by simpa using heq2 t t)
  have hoff := heq2 s t
  simp only [hne, ↓reduceIte, add_zero] at hoff
  have hsumN : ∑ j : NonFix, rowN s j * rowN t j = 9 := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hs.2 j, ht.2 j, mul_one],
      Finset.sum_const, Finset.card_univ, hNonFix, smul_eq_mul, mul_one]
  omega

/-- When `f = 13` (`|NonFix| = 11`), every non-fixed block-orbit row belongs to one of the three
types `(a, n₂, n₁, n₀) ∈ {(8, 0, 9, 2), (6, 1, 9, 1), (4, 2, 9, 0)}`. -/
theorem f13_nonFixedRow_three_types {Fix NonFix : Type*} [Fintype Fix] [Fintype NonFix]
    (hNonFix : Fintype.card NonFix = 11) (rowF : Fix → ℕ) (rowN : NonFix → ℕ)
    (hrowF_le : ∀ r, rowF r ≤ 1) (hrowN_le : ∀ j, rowN j ≤ 2)
    (heq1 : ∑ r, rowF r + ∑ j, rowN j = 17)
    (heq2 : 2 * ∑ r, rowF r * rowF r + ∑ j, rowN j * rowN j = 25) :
    let a := ∑ r, rowF r
    let n₀ := (Finset.univ.filter fun j ↦ rowN j = 0).card
    let n₁ := (Finset.univ.filter fun j ↦ rowN j = 1).card
    let n₂ := (Finset.univ.filter fun j ↦ rowN j = 2).card
    (a, n₂, n₁, n₀) = (8, 0, 9, 2) ∨ (a, n₂, n₁, n₀) = (6, 1, 9, 1) ∨
      (a, n₂, n₁, n₀) = (4, 2, 9, 0) := by
  have hcnt := nonFixedRow_counts_of_35_17_8 rowF rowN hrowF_le hrowN_le heq1 heq2
  dsimp only at hcnt ⊢
  rw [hNonFix] at hcnt
  rcases hcnt with ⟨hn1, ha, hsum⟩
  have hn2 : (Finset.univ.filter fun j ↦ rowN j = 2).card ≤ 2 := by omega
  interval_cases h2 : (Finset.univ.filter fun j ↦ rowN j = 2).card
  · left
    have ha8 : ∑ r, rowF r = 8 := by omega
    have hn0 : (Finset.univ.filter fun j ↦ rowN j = 0).card = 2 := by omega
    rw [ha8, hn1, hn0]
  · right; left
    have ha6 : ∑ r, rowF r = 6 := by omega
    have hn0 : (Finset.univ.filter fun j ↦ rowN j = 0).card = 1 := by omega
    rw [ha6, hn1, hn0]
  · right; right
    have ha4 : ∑ r, rowF r = 4 := by omega
    have hn0 : (Finset.univ.filter fun j ↦ rowN j = 0).card = 0 := by omega
    rw [ha4, hn1, hn0]

private lemma star_of_pairwise_card_inter_eq_one {S α : Type*} [Fintype S] [DecidableEq α]
    (hS4 : 4 ≤ Fintype.card S) (supp : S → Finset α)
    (hcard : ∀ s, (supp s).card = 2)
    (hinter : ∀ s t, s ≠ t → (supp s ∩ supp t).card = 1) :
    ∃ j₀ : α, ∀ s : S, j₀ ∈ supp s := by
  classical
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
  obtain ⟨u, v, huv, hs₀⟩ := Finset.card_eq_two.mp (hcard s₀)
  by_cases hu : ∀ s, u ∈ supp s
  · exact ⟨u, hu⟩
  by_cases hv : ∀ s, v ∈ supp s
  · exact ⟨v, hv⟩
  exfalso
  push Not at hu hv
  obtain ⟨s₁, hs₁_u⟩ := hu
  obtain ⟨s₂, hs₂_v⟩ := hv
  have hs₁₀ : s₁ ≠ s₀ := fun h ↦ hs₁_u (by rw [h, hs₀]; simp)
  have hs₂₀ : s₂ ≠ s₀ := fun h ↦ hs₂_v (by rw [h, hs₀]; simp)
  have hs₁_v : v ∈ supp s₁ := by
    have hi := hinter s₁ s₀ hs₁₀
    by_contra hnv
    have hemp : supp s₁ ∩ supp s₀ = ∅ := by
      rw [hs₀, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₀⟩
      rcases Finset.mem_insert.mp hx₀ with rfl | hx₀
      · exact hs₁_u hx₁
      · rw [Finset.mem_singleton.mp hx₀] at hx₁; exact hnv hx₁
    rw [hemp, Finset.card_empty] at hi
    omega
  have hs₂_u : u ∈ supp s₂ := by
    have hi := hinter s₂ s₀ hs₂₀
    by_contra hnu
    have hemp : supp s₂ ∩ supp s₀ = ∅ := by
      rw [hs₀, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx₂, hx₀⟩
      rcases Finset.mem_insert.mp hx₀ with rfl | hx₀
      · exact hnu hx₂
      · rw [Finset.mem_singleton.mp hx₀] at hx₂; exact hs₂_v hx₂
    rw [hemp, Finset.card_empty] at hi
    omega
  have hs₁₂ : s₁ ≠ s₂ := fun h ↦ hs₁_u (h ▸ hs₂_u)
  obtain ⟨a₁, b₁, hab₁, hs₁_pair⟩ := Finset.card_eq_two.mp (hcard s₁)
  have hv_mem₁ : v ∈ ({a₁, b₁} : Finset α) := hs₁_pair ▸ hs₁_v
  have ⟨w, hwv, hs₁_eq⟩ : ∃ w, w ≠ v ∧ supp s₁ = {v, w} := by
    rcases Finset.mem_insert.mp hv_mem₁ with rfl | hb₁
    · exact ⟨b₁, hab₁.symm, hs₁_pair⟩
    · rw [Finset.mem_singleton] at hb₁; subst hb₁
      exact ⟨a₁, hab₁, hs₁_pair.trans (Finset.pair_comm a₁ v)⟩
  have hwu : w ≠ u := fun h ↦ hs₁_u (by rw [hs₁_eq, h]; simp)
  have hs₂_w : w ∈ supp s₂ := by
    have hi := hinter s₂ s₁ hs₁₂.symm
    by_contra hnw
    have hemp : supp s₂ ∩ supp s₁ = ∅ := by
      rw [hs₁_eq, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx₂, hx₁⟩
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁
      · exact hs₂_v hx₂
      · rw [Finset.mem_singleton.mp hx₁] at hx₂; exact hnw hx₂
    rw [hemp, Finset.card_empty] at hi
    omega
  have hs₂_eq : supp s₂ = {u, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs₂_u
      · rw [Finset.mem_singleton.mp hx]; exact hs₂_w
    · rw [hcard s₂, Finset.card_pair hwu.symm]
  have htri_lt : ({s₀, s₁, s₂} : Finset S).card < Fintype.card S :=
    lt_of_le_of_lt (Finset.card_le_three) (by omega)
  have hne_univ : ({s₀, s₁, s₂} : Finset S) ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ] at htri_lt
    exact (lt_irrefl _ htri_lt)
  obtain ⟨s₃, hs₃_not⟩ : ∃ s₃ : S, s₃ ∉ ({s₀, s₁, s₂} : Finset S) := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hs₃₀ : s₃ ≠ s₀ := fun h ↦ hs₃_not (by simp [h])
  have hs₃₁ : s₃ ≠ s₁ := fun h ↦ hs₃_not (by simp [h])
  have hs₃₂ : s₃ ≠ s₂ := fun h ↦ hs₃_not (by simp [h])
  by_cases hu₃ : u ∈ supp s₃
  · have hv₃ : v ∉ supp s₃ := fun hv₃ ↦ by
      have hi := hinter s₃ s₀ hs₃₀
      have hsub : {u, v} ⊆ supp s₃ ∩ supp s₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_inter.mpr ⟨hu₃, by rw [hs₀]; simp⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hv₃, by rw [hs₀]; simp⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair huv, hi] at hle
      omega
    have hw₃ : w ∉ supp s₃ := fun hw₃ ↦ by
      have hi := hinter s₃ s₂ hs₃₂
      have hsub : {u, w} ⊆ supp s₃ ∩ supp s₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_inter.mpr ⟨hu₃, by rw [hs₂_eq]; simp⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hw₃, by rw [hs₂_eq]; simp⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hwu.symm, hi] at hle
      omega
    have hi := hinter s₃ s₁ hs₃₁
    have hemp : supp s₃ ∩ supp s₁ = ∅ := by
      rw [hs₁_eq, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx₃, hx₁⟩
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁
      · exact hv₃ hx₃
      · rw [Finset.mem_singleton.mp hx₁] at hx₃; exact hw₃ hx₃
    rw [hemp, Finset.card_empty] at hi
    omega
  · have hv₃ : v ∈ supp s₃ := by
      have hi := hinter s₃ s₀ hs₃₀
      by_contra hnv₃
      have hemp : supp s₃ ∩ supp s₀ = ∅ := by
        rw [hs₀, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx₃, hx₀⟩
        rcases Finset.mem_insert.mp hx₀ with rfl | hx₀
        · exact hu₃ hx₃
        · rw [Finset.mem_singleton.mp hx₀] at hx₃; exact hnv₃ hx₃
      rw [hemp, Finset.card_empty] at hi
      omega
    have hw₃ : w ∈ supp s₃ := by
      have hi := hinter s₃ s₂ hs₃₂
      by_contra hnw₃
      have hemp : supp s₃ ∩ supp s₂ = ∅ := by
        rw [hs₂_eq, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx₃, hx₂⟩
        rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
        · exact hu₃ hx₃
        · rw [Finset.mem_singleton.mp hx₂] at hx₃; exact hnw₃ hx₃
      rw [hemp, Finset.card_empty] at hi
      omega
    have hi := hinter s₃ s₁ hs₃₁
    have hsub : {v, w} ⊆ supp s₃ ∩ supp s₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_inter.mpr ⟨hv₃, by rw [hs₁_eq]; simp⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hw₃, by rw [hs₁_eq]; simp⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hwv.symm, hi] at hle
    omega

/-- **Sharp upper bound for `f = 13` non-fixed orbit rows**: any family `S` of rows with `13`
binary fixed columns and `11` non-fixed columns (`≤ 2`) satisfying the `(35, 17, 8)` orbit-matrix
row-sum and inner-product equations has cardinality at most `8`. -/
theorem card_le_eight_of_nonFixedRows_f13 {S Fix NonFix : Type*} [Fintype S] [DecidableEq S]
    [Fintype Fix] [Fintype NonFix] (hFix : Fintype.card Fix = 13)
    (hNonFix : Fintype.card NonFix = 11) (rowF : S → Fix → ℕ) (rowN : S → NonFix → ℕ)
    (hrowF_le : ∀ s r, rowF s r ≤ 1) (hrowN_le : ∀ s j, rowN s j ≤ 2)
    (heq1 : ∀ s, ∑ r, rowF s r + ∑ j, rowN s j = 17)
    (heq2 : ∀ s t, 2 * ∑ r, rowF s r * rowF t r + ∑ j, rowN s j * rowN t j =
      16 + if s = t then 9 else 0) :
    Fintype.card S ≤ 8 := by
  by_cases hS4 : Fintype.card S < 4
  · omega
  have hS_ge4 : 4 ≤ Fintype.card S := by omega
  classical
  let a : S → ℕ := fun s ↦ ∑ r, rowF s r
  have ha_even : ∀ s, ∃ q, a s = 2 * q := fun s ↦ by
    have hcnt := nonFixedRow_counts_of_35_17_8 (rowF s) (rowN s) (hrowF_le s) (hrowN_le s)
      (heq1 s) (by simpa using heq2 s s)
    dsimp only at hcnt
    have hn2 : (Finset.univ.filter fun j ↦ rowN s j = 2).card ≤ 4 := by omega
    exact ⟨4 - (Finset.univ.filter fun j ↦ rowN s j = 2).card, by dsimp only [a]; omega⟩
  let v : S → NonFix → ℤ := fun s j ↦ (rowN s j : ℤ) - 1
  have hv_vals : ∀ s j, v s j = -1 ∨ v s j = 0 ∨ v s j = 1 := fun s j ↦ by
    have hj := hrowN_le s j
    dsimp only [v]
    interval_cases rowN s j <;> simp
  let supp : S → Finset NonFix := fun s ↦ Finset.univ.filter fun j ↦ v s j ≠ 0
  have hsupp_card : ∀ s, (supp s).card = 2 := fun s ↦ by
    have hcnt := nonFixedRow_counts_of_35_17_8 (rowF s) (rowN s) (hrowF_le s) (hrowN_le s)
      (heq1 s) (by simpa using heq2 s s)
    dsimp only at hcnt
    rw [hNonFix] at hcnt
    have hfilt : supp s = (Finset.univ.filter fun j ↦ rowN s j = 0) ∪
        (Finset.univ.filter fun j ↦ rowN s j = 2) := by
      ext j
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, v]
      have hj := hrowN_le s j
      interval_cases rowN s j <;> simp
    have hdisj : Disjoint (Finset.univ.filter fun j ↦ rowN s j = 0)
        (Finset.univ.filter fun j ↦ rowN s j = 2) := by
      rw [Finset.disjoint_left]
      intro j hj0 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hj2
      omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj]
    omega
  have hv_dot : ∀ {s t}, s ≠ t →
      ∑ j : NonFix, v s j * v t j =
        (a s : ℤ) + (a t : ℤ) - 7 - 2 * ∑ r : Fix, (rowF s r * rowF t r : ℤ) := fun {s t} hst ↦ by
    have hrowN_sum : ∀ u : S, (∑ j : NonFix, (rowN u j : ℤ)) = 17 - (a u : ℤ) := fun u ↦ by
      have h1 := congrArg (Nat.cast (R := ℤ)) (heq1 u)
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at h1
      dsimp only [a]
      rw [Nat.cast_sum]
      omega
    have hdot_z : 2 * ∑ r : Fix, (rowF s r * rowF t r : ℤ) +
        ∑ j : NonFix, (rowN s j * rowN t j : ℤ) = 16 := by
      have h2 := congrArg (Nat.cast (R := ℤ)) (heq2 s t)
      simp only [hst, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
        Nat.cast_ofNat] at h2
      exact h2
    have hexp : ∑ j : NonFix, v s j * v t j =
        ∑ j : NonFix, ((rowN s j * rowN t j : ℤ) - (rowN s j : ℤ) - (rowN t j : ℤ) + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [v]; ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, hNonFix, nsmul_eq_mul, mul_one, hrowN_sum s,
      hrowN_sum t]
    omega
  have hv_dot_inter : ∀ s t,
      ∑ j : NonFix, v s j * v t j = ∑ j ∈ supp s ∩ supp t, v s j * v t j := fun s t ↦ by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
    simp only [supp, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and, not_not] at hnot
    by_cases hvs : v s j = 0
    · rw [hvs, zero_mul]
    · rw [hnot hvs, mul_zero]
  have hinter_card : ∀ s t, s ≠ t → (supp s ∩ supp t).card = 1 := fun s t hst ↦ by
    have hd := hv_dot hst
    have hodd : (∑ j : NonFix, v s j * v t j) % 2 ≠ 0 := by
      obtain ⟨qs, hqs⟩ := ha_even s
      obtain ⟨qt, hqt⟩ := ha_even t
      rw [hd, hqs, hqt]
      omega
    have hle2 : (supp s ∩ supp t).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hsupp_card s)
    have hcases : (supp s ∩ supp t).card = 0 ∨ (supp s ∩ supp t).card = 1 ∨
        (supp s ∩ supp t).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [hv_dot_inter s t, Finset.card_eq_zero.mp h0, Finset.sum_empty] at hodd
      exact absurd rfl hodd
    · exact h1
    · obtain ⟨j₁, j₂, hjne, hij⟩ := Finset.card_eq_two.mp h2
      have hterm : ∀ j ∈ supp s ∩ supp t, v s j * v t j = 1 ∨ v s j * v t j = -1 := fun j hj ↦ by
        rcases Finset.mem_inter.mp hj with ⟨hj₁, hj₂⟩
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        rcases hv_vals s j with hs1 | hs0 | hs1'
        · rcases hv_vals t j with ht1 | ht0 | ht1' <;> simp_all
        · exact absurd hs0 hj₁
        · rcases hv_vals t j with ht1 | ht0 | ht1' <;> simp_all
      have hsum2 : ∑ j : NonFix, v s j * v t j = v s j₁ * v t j₁ + v s j₂ * v t j₂ := by
        rw [hv_dot_inter s t, hij, Finset.sum_pair hjne]
      have hmem1 : j₁ ∈ supp s ∩ supp t := by rw [hij]; simp
      have hmem2 : j₂ ∈ supp s ∩ supp t := by rw [hij]; simp
      rcases hterm j₁ hmem1 with h_1 | h_1 <;> rcases hterm j₂ hmem2 with h_2 | h_2 <;>
        · rw [hsum2, h_1, h_2] at hodd; exact absurd (by decide) hodd
  obtain ⟨j₀, hj₀⟩ := star_of_pairwise_card_inter_eq_one hS_ge4 supp hsupp_card hinter_card
  let σ : S → ℤ := fun s ↦ v s j₀
  have hσ_pm : ∀ s, σ s = 1 ∨ σ s = -1 := fun s ↦ by
    have hm := (Finset.mem_filter.mp (hj₀ s)).2
    rcases hv_vals s j₀ with h1 | h0 | h1'
    · right; exact h1
    · exact absurd h0 hm
    · left; exact h1'
  have hσ_sq : ∀ s, σ s * σ s = 1 := fun s ↦ by
    rcases hσ_pm s with h1 | h1 <;> rw [h1] <;> norm_num
  have hv_dot_star : ∀ {s t}, s ≠ t → ∑ j : NonFix, v s j * v t j = σ s * σ t := fun {s t} hst ↦ by
    have hj_mem : j₀ ∈ supp s ∩ supp t := Finset.mem_inter.mpr ⟨hj₀ s, hj₀ t⟩
    have heq_sgl : supp s ∩ supp t = {j₀} :=
      (Finset.card_eq_one.mp (hinter_card s t hst)).elim fun x hx ↦ by
        rw [hx, Finset.mem_singleton] at hj_mem
        rw [hx, hj_mem]
    rw [hv_dot_inter s t, heq_sgl, Finset.sum_singleton]
  let x : S → Fix → ℤ := fun s r ↦ 2 * (rowF s r : ℤ) - 1
  have hx_diag : ∀ s, ∑ r : Fix, x s r * x s r = 13 := fun s ↦ by
    have hpt : ∀ r : Fix, x s r * x s r = 1 := fun r ↦ by
      have hr := hrowF_le s r
      dsimp only [x]
      interval_cases rowF s r <;> norm_num
    rw [Finset.sum_congr rfl fun r _ ↦ hpt r, Finset.sum_const, Finset.card_univ, hFix,
      nsmul_eq_mul, mul_one]
    norm_num
  have hx_off : ∀ {s t}, s ≠ t → ∑ r : Fix, x s r * x t r = -1 - 2 * (σ s * σ t) :=
      fun {s t} hst ↦ by
    have hdot_fix : 2 * ∑ r : Fix, (rowF s r * rowF t r : ℤ) =
        (a s : ℤ) + (a t : ℤ) - 7 - σ s * σ t := by
      have hd := hv_dot hst
      rw [hv_dot_star hst] at hd
      omega
    have hexp : ∑ r : Fix, x s r * x t r =
        4 * ∑ r : Fix, (rowF s r * rowF t r : ℤ) - 2 * (a s : ℤ) - 2 * (a t : ℤ) + 13 := by
      have hpt : ∀ r : Fix, x s r * x t r =
          4 * (rowF s r * rowF t r : ℤ) - 2 * (rowF s r : ℤ) - 2 * (rowF t r : ℤ) + 1 :=
        fun r ↦ by dsimp only [x]; ring
      rw [Finset.sum_congr rfl fun r _ ↦ hpt r, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, hFix, nsmul_eq_mul, mul_one]
      dsimp only [a]; push_cast; rfl
    rw [hexp]
    omega
  have hterm_all : ∀ s t : S,
      (σ s * σ t) * ∑ r : Fix, x s r * x t r =
        -(σ s * σ t) - 2 + if s = t then (16 : ℤ) else 0 := fun s t ↦ by
    by_cases hst : s = t
    · subst hst
      rw [hx_diag s, hσ_sq s]
      simp
    · rw [hx_off hst, ite_eq_right_iff.mpr fun h ↦ absurd h hst, add_zero]
      calc (σ s * σ t) * (-1 - 2 * (σ s * σ t))
          = -(σ s * σ t) - 2 * ((σ s * σ s) * (σ t * σ t)) := by ring
        _ = -(σ s * σ t) - 2 := by rw [hσ_sq s, hσ_sq t]; ring
  have hquad_nonneg : 0 ≤ ∑ r : Fix, (∑ s : S, σ s * x s r) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hquad_eq : ∑ r : Fix, (∑ s : S, σ s * x s r) ^ 2 =
      -(∑ s : S, σ s) ^ 2 - 2 * (Fintype.card S : ℤ) ^ 2 + 16 * (Fintype.card S : ℤ) := by
    have h1 : ∀ r : Fix, (∑ s : S, σ s * x s r) ^ 2 =
        ∑ s : S, ∑ t : S, (σ s * σ t) * (x s r * x t r) := fun r ↦ by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_comm]
    have h2 : ∀ s : S, ∑ r : Fix, ∑ t : S, (σ s * σ t) * (x s r * x t r) =
        ∑ t : S, (σ s * σ t) * ∑ r : Fix, x s r * x t r := fun s ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun s _ ↦ h2 s]
    simp_rw [hterm_all, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsig : ∑ s : S, ∑ t : S, (-(σ s * σ t)) = -(∑ s : S, σ s) ^ 2 := by
      simp_rw [Finset.sum_neg_distrib]
      rw [sq, Finset.sum_mul_sum]
    have hconst2 : ∑ _s : S, ∑ _t : S, (2 : ℤ) = 2 * (Fintype.card S : ℤ) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ]; ring
    have hdiag16 : ∑ s : S, ∑ t : S, (if s = t then (16 : ℤ) else 0) =
        16 * (Fintype.card S : ℤ) := by
      simp [Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ]; ring
    rw [hsig, hconst2, hdiag16]
  have hsq_nonneg : 0 ≤ (∑ s : S, σ s) ^ 2 := sq_nonneg _
  have hbound : 2 * (Fintype.card S : ℤ) ^ 2 ≤ 16 * (Fintype.card S : ℤ) := by linarith
  have hS_pos : (0 : ℤ) < (Fintype.card S : ℤ) := by omega
  have hS_le : (Fintype.card S : ℤ) ≤ 8 := by nlinarith
  omega

end NonFixedRowAnalysis

section MainExclusionTheorems

/-- For any automorphism `g` (`g ^ 2 = 1`) of an indexed symmetric `2-(35, 17, 8)` design, the
number of fixed points `f` satisfies `f ≠ 13 ∧ f ≠ 17`. -/
theorem card_fixedPoints_ne_13_and_ne_17_of_aut {P B : Type*} [Fintype P] [Fintype B]
    [DecidableEq P] {blocks : B → Finset P} (hB : BlockIncidence.IsBIBD blocks 35 17 8)
    (hcard : Fintype.card B = 35) {g : BlockIncidence.Aut blocks} (hg2 : g ^ 2 = 1) :
    Fintype.card {p : P // g.pointEquiv p = p} ≠ 13 ∧
      Fintype.card {p : P // g.pointEquiv p = p} ≠ 17 := by
  classical
  obtain ⟨_, _, _, hfixP, _, hnonP, hnonB, hle1, hle2, heq1, heq2_diag, heq2_off⟩ :=
    involution_orbitMatrix_equations hB hcard (by decide) (by decide) hg2
  set G := Subgroup.zpowers g
  set GP := G.map (BlockIncidence.autToPointPerm blocks)
  set GB := G.map (BlockIncidence.autToBlockPerm blocks)
  let _ : Fintype (Quotient (MulAction.orbitRel GP P)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel GB B)) := Fintype.ofFinite _
  set P_orb := MulAction.orbitFinset GP P
  set B_orb := MulAction.orbitFinset GB B
  set O := BlockIncidence.subgroupOrbitMatrix blocks P_orb B_orb
  set S_nf := {s // (B_orb s).card = 2}
  set J_fix := {j // (P_orb j).card = 1}
  set J_nf := {j // (P_orb j).card = 2}
  let rowF : S_nf → J_fix → ℕ := fun s r ↦ O s.1 r.1
  let rowN : S_nf → J_nf → ℕ := fun s j ↦ O s.1 j.1
  have hrowF_le : ∀ s r, rowF s r ≤ 1 := fun s r ↦ hle1 s.1 r.1 r.2
  have hrowN_le : ∀ s j, rowN s j ≤ 2 := fun s j ↦ hle2 s.1 j.1 j.2
  have hrow_sum : ∀ s, ∑ r, rowF s r + ∑ j, rowN s j = 17 := fun s ↦ heq1 s.1
  have hrow_eq2 : ∀ s t : S_nf,
      2 * ∑ r, rowF s r * rowF t r + ∑ j, rowN s j * rowN t j =
        16 + if s = t then 9 else 0 := fun s t ↦ by
    by_cases hst : s = t
    · subst hst
      simpa [rowF, rowN] using heq2_diag s.1 s.2
    · have hne : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
      simpa [rowF, rowN, hst] using heq2_off s.1 t.1 s.2 t.2 hne
  constructor
  · intro hf13
    have hcard_fix : Fintype.card J_fix = 13 := by rw [hfixP, hf13]
    have hcard_nf : Fintype.card J_nf = 11 := by
      have h := hnonP
      rw [hf13] at h
      change 2 * Fintype.card J_nf = 35 - 13 at h
      omega
    have hcard_S : Fintype.card S_nf = 11 := by
      have h := hnonB
      rw [hf13] at h
      change 2 * Fintype.card S_nf = 35 - 13 at h
      omega
    have hle8 := card_le_eight_of_nonFixedRows_f13 hcard_fix hcard_nf rowF rowN
      hrowF_le hrowN_le hrow_sum hrow_eq2
    omega
  · intro hf17
    have hcard_nf : Fintype.card J_nf = 9 := by
      have h := hnonP
      rw [hf17] at h
      change 2 * Fintype.card J_nf = 35 - 17 at h
      omega
    have hcard_S : Fintype.card S_nf = 9 := by
      have h := hnonB
      rw [hf17] at h
      change 2 * Fintype.card S_nf = 35 - 17 at h
      omega
    have hle1_S := f17_card_le_one_of_nonFixedRows hcard_nf rowF rowN
      hrowF_le hrowN_le hrow_sum hrow_eq2
    omega

/-- For any nontrivial order-`2` automorphism `g` (`g ^ 2 = 1`, `g ≠ 1`) of an indexed symmetric
`2-(35, 17, 8)` design, the number of fixed points lies in `{3, 5, 7, 9, 11, 15}`. -/
theorem fixedPoints_in_allowed_set_of_aut {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} (hB : BlockIncidence.IsBIBD blocks 35 17 8)
    (hcard : Fintype.card B = 35) {g : BlockIncidence.Aut blocks} (hg2 : g ^ 2 = 1)
    (hg_ne : g ≠ 1) :
    Fintype.card {p : P // g.pointEquiv p = p} ∈ ({3, 5, 7, 9, 11, 15} : Finset ℕ) := by
  have hbnd := fixed_point_bounds_and_parity_of_aut hB hcard hg2 hg_ne
  have hne := card_fixedPoints_ne_13_and_ne_17_of_aut hB hcard hg2
  dsimp only at hbnd
  have hcases :
      Fintype.card {p : P // g.pointEquiv p = p} = 3 ∨
        Fintype.card {p : P // g.pointEquiv p = p} = 5 ∨
        Fintype.card {p : P // g.pointEquiv p = p} = 7 ∨
        Fintype.card {p : P // g.pointEquiv p = p} = 9 ∨
        Fintype.card {p : P // g.pointEquiv p = p} = 11 ∨
        Fintype.card {p : P // g.pointEquiv p = p} = 15 := by
    have hmod : Fintype.card {p : P // g.pointEquiv p = p} % 2 = 1 := Nat.odd_iff.mp hbnd.1
    omega
  rcases hcases with h | h | h | h | h | h <;> rw [h] <;> decide

/-- For any automorphism `g` (`g ^ 2 = 1`) acting on a symmetric `2-(35, 17, 8)` design
`B : Finset (Finset V)`, the number of fixed points `f` satisfies `f ≠ 13 ∧ f ≠ 17`. -/
theorem lemma_2_1 {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD 35 17 8) {g : Equiv.Perm V}
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hg2 : g ^ 2 = 1) :
    Fintype.card {p : V // g p = p} ≠ 13 ∧ Fintype.card {p : V // g p = p} ≠ 17 := by
  let blocks : B → Finset V := fun b ↦ b.1
  have hB_idx : BlockIncidence.IsBIBD blocks 35 17 8 :=
    Finset.isBIBD_iff_blockIncidence.mp hB.isBIBD
  have hcard : Fintype.card B = 35 := (Fintype.card_coe B).trans hB.card_blocks
  let a : BlockIncidence.Aut blocks := Finset.autOfPointPerm B g hg
  have ha2 : a ^ 2 = 1 := by
    rw [← Finset.autOfPointPerm_pow B g hg 2 fun β hβ ↦ by
      rwa [show β.map (g ^ 2).toEmbedding = β by
        rw [hg2]; ext x; simp [Finset.mem_map_equiv, ← Equiv.Perm.inv_def]],
      Finset.autOfPointPerm_eq_one_iff]
    exact hg2
  have hres := card_fixedPoints_ne_13_and_ne_17_of_aut hB_idx hcard ha2
  have ha_pt : a.pointEquiv = g := Finset.pointEquiv_autOfPointPerm B g hg
  simpa only [ha_pt] using hres

/-- For any nontrivial order-`2` automorphism `g` (`g ^ 2 = 1`, `g ≠ 1`) of a symmetric
`2-(35, 17, 8)` design `B : Finset (Finset V)`, the number of fixed points lies in
`{3, 5, 7, 9, 11, 15}`. -/
theorem fixedPoints_in_allowed_set {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : B.IsSymmetricBIBD 35 17 8) {g : Equiv.Perm V}
    (hg : ∀ β ∈ B, β.map g.toEmbedding ∈ B) (hg2 : g ^ 2 = 1) (hg_ne : g ≠ 1) :
    Fintype.card {p : V // g p = p} ∈ ({3, 5, 7, 9, 11, 15} : Finset ℕ) := by
  have hbnd := fixed_point_bounds_and_parity hB hg hg2 hg_ne
  have hne := lemma_2_1 hB hg hg2
  dsimp only at hbnd
  have hcases :
      Fintype.card {p : V // g p = p} = 3 ∨
        Fintype.card {p : V // g p = p} = 5 ∨
        Fintype.card {p : V // g p = p} = 7 ∨
        Fintype.card {p : V // g p = p} = 9 ∨
        Fintype.card {p : V // g p = p} = 11 ∨
        Fintype.card {p : V // g p = p} = 15 := by
    have hmod : Fintype.card {p : V // g p = p} % 2 = 1 := Nat.odd_iff.mp hbnd.1
    omega
  rcases hcases with h | h | h | h | h | h <;> rw [h] <;> decide

end MainExclusionTheorems

section SharpEightByTwentyFourWitness

/-- Incidence matrix of all `6` unordered pairs in `Fin 4`. -/
def pairIncidenceFourSix : Matrix (Fin 4) (Fin 6) ℕ :=
  Matrix.of fun i c ↦
    match i.1, c.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 3 => 1 | 1, 4 => 1
    | 2, 1 => 1 | 2, 3 => 1 | 2, 5 => 1
    | 3, 2 => 1 | 3, 4 => 1 | 3, 5 => 1
    | _, _ => 0

private lemma pairIncidenceFourSix_le_one (i : Fin 4) (c : Fin 6) :
    pairIncidenceFourSix i c ≤ 1 := by
  fin_cases i <;> fin_cases c <;> decide

private lemma pairIncidenceFourSix_col_sum (c : Fin 6) :
    ∑ i : Fin 4, pairIncidenceFourSix i c = 2 := by
  fin_cases c <;> decide

private lemma pairIncidenceFourSix_dot (i j : Fin 4) :
    ∑ c : Fin 6, pairIncidenceFourSix i c * pairIncidenceFourSix j c =
      if i = j then 3 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma pairIncidenceFourSix_dot_compl (i j : Fin 4) :
    ∑ c : Fin 6, pairIncidenceFourSix i c * (1 - pairIncidenceFourSix j c) =
      if i = j then 0 else 2 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma pairIncidenceFourSix_compl_dot_compl (i j : Fin 4) :
    ∑ c : Fin 6, (1 - pairIncidenceFourSix i c) * (1 - pairIncidenceFourSix j c) =
      if i = j then 3 else 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `8 × 24` matrix whose `8` rows are Type-2 non-fixed orbit rows for `(v, k, l) =
(35, 17, 8)` with `f = 13` (`13` fixed binary columns and `11` non-fixed columns with one `2`,
nine `1`s, and one `0`). Every pair of rows satisfies the orbit-matrix inner-product equations
and the design column-sum bounds, demonstrating that `8` is the sharp upper bound. -/
def eightByTwentyFourOrbitSubmatrix : Matrix (Fin 8) (Fin 24) ℕ :=
  Matrix.of fun s col ↦
    if hcol : col.1 < 13 then
      if hc6 : col.1 < 6 then
        if hs4 : s.1 < 4 then
          pairIncidenceFourSix ⟨s.1, hs4⟩ ⟨col.1, hc6⟩
        else
          pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ ⟨col.1, hc6⟩
      else if hc12 : col.1 < 12 then
        if hs4 : s.1 < 4 then
          pairIncidenceFourSix ⟨s.1, hs4⟩ ⟨col.1 - 6, by omega⟩
        else
          1 - pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ ⟨col.1 - 6, by omega⟩
      else 0
    else
      let j := col.1 - 13
      if s.1 < 4 then
        if j = 0 then 2 else if j = s.1 + 1 then 0 else 1
      else
        if j = 0 then 0 else if j = s.1 + 1 then 2 else 1

private def witnessFixedPart (s : Fin 8) (r : Fin 13) : ℕ :=
  eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩

private def witnessNonFixedPart (s : Fin 8) (j : Fin 11) : ℕ :=
  eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩

private lemma witnessFixedPart_eq_cases (s : Fin 8) (r : Fin 13) :
    witnessFixedPart s r =
      if hc6 : r.1 < 6 then
        if hs4 : s.1 < 4 then pairIncidenceFourSix ⟨s.1, hs4⟩ ⟨r.1, hc6⟩
        else pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ ⟨r.1, hc6⟩
      else if hc12 : r.1 < 12 then
        if hs4 : s.1 < 4 then pairIncidenceFourSix ⟨s.1, hs4⟩ ⟨r.1 - 6, by omega⟩
        else 1 - pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ ⟨r.1 - 6, by omega⟩
      else 0 := by
  change eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ = _
  simp [eightByTwentyFourOrbitSubmatrix, r.isLt]

private lemma witnessNonFixedPart_eq_cases (s : Fin 8) (j : Fin 11) :
    witnessNonFixedPart s j =
      if s.1 < 4 then
        if j.1 = 0 then 2 else if j.1 = s.1 + 1 then 0 else 1
      else
        if j.1 = 0 then 0 else if j.1 = s.1 + 1 then 2 else 1 := by
  have hnot : ¬ 13 + j.1 < 13 := by omega
  change eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = _
  simp [eightByTwentyFourOrbitSubmatrix, hnot]

private lemma sum_fin13_split (f : Fin 13 → ℕ) :
    ∑ r : Fin 13, f r =
      (∑ c : Fin 6, f ⟨c.1, by omega⟩) +
        (∑ c : Fin 6, f ⟨6 + c.1, by omega⟩) + f ⟨12, by decide⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add (a := 6) (b := 6)]
  rfl

private lemma witnessFixedPart_dot (s t : Fin 8) :
    ∑ r : Fin 13, witnessFixedPart s r * witnessFixedPart t r =
      if s = t then 6 else if s.1 < 4 ↔ t.1 < 4 then 2 else 3 := by
  rw [sum_fin13_split]
  have h12s : witnessFixedPart s ⟨12, by decide⟩ = 0 := by simp [witnessFixedPart_eq_cases]
  rw [h12s, zero_mul, add_zero]
  by_cases hs4 : s.1 < 4 <;> by_cases ht4 : t.1 < 4
  · have ha : ∀ c : Fin 6, witnessFixedPart s ⟨c.1, by omega⟩ *
        witnessFixedPart t ⟨c.1, by omega⟩ =
        pairIncidenceFourSix ⟨s.1, hs4⟩ c * pairIncidenceFourSix ⟨t.1, ht4⟩ c := fun c ↦ by
      simp [witnessFixedPart_eq_cases, c.isLt, hs4, ht4]
    have hb : ∀ c : Fin 6, witnessFixedPart s ⟨6 + c.1, by omega⟩ *
        witnessFixedPart t ⟨6 + c.1, by omega⟩ =
        pairIncidenceFourSix ⟨s.1, hs4⟩ c * pairIncidenceFourSix ⟨t.1, ht4⟩ c := fun c ↦ by
      have h1 : ¬ 6 + c.1 < 6 := by omega
      have h2 : 6 + c.1 < 12 := by omega
      simp [witnessFixedPart_eq_cases, h1, h2, hs4, ht4]
    rw [Finset.sum_congr rfl fun c _ ↦ ha c, Finset.sum_congr rfl fun c _ ↦ hb c,
      pairIncidenceFourSix_dot]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  · have ha : ∀ c : Fin 6, witnessFixedPart s ⟨c.1, by omega⟩ *
        witnessFixedPart t ⟨c.1, by omega⟩ =
        pairIncidenceFourSix ⟨s.1, hs4⟩ c * pairIncidenceFourSix ⟨t.1 - 4, by omega⟩ c :=
        fun c ↦ by simp [witnessFixedPart_eq_cases, c.isLt, hs4, ht4]
    have hb : ∀ c : Fin 6, witnessFixedPart s ⟨6 + c.1, by omega⟩ *
        witnessFixedPart t ⟨6 + c.1, by omega⟩ =
        pairIncidenceFourSix ⟨s.1, hs4⟩ c *
          (1 - pairIncidenceFourSix ⟨t.1 - 4, by omega⟩ c) := fun c ↦ by
      have h1 : ¬ 6 + c.1 < 6 := by omega
      have h2 : 6 + c.1 < 12 := by omega
      simp [witnessFixedPart_eq_cases, h1, h2, hs4, ht4]
    rw [Finset.sum_congr rfl fun c _ ↦ ha c, Finset.sum_congr rfl fun c _ ↦ hb c,
      pairIncidenceFourSix_dot, pairIncidenceFourSix_dot_compl]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  · have ha : ∀ c : Fin 6, witnessFixedPart s ⟨c.1, by omega⟩ *
        witnessFixedPart t ⟨c.1, by omega⟩ =
        pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ c * pairIncidenceFourSix ⟨t.1, ht4⟩ c :=
        fun c ↦ by simp [witnessFixedPart_eq_cases, c.isLt, hs4, ht4]
    have hb : ∀ c : Fin 6, witnessFixedPart s ⟨6 + c.1, by omega⟩ *
        witnessFixedPart t ⟨6 + c.1, by omega⟩ =
        pairIncidenceFourSix ⟨t.1, ht4⟩ c *
          (1 - pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ c) := fun c ↦ by
      have h1 : ¬ 6 + c.1 < 6 := by omega
      have h2 : 6 + c.1 < 12 := by omega
      simp [witnessFixedPart_eq_cases, h1, h2, hs4, ht4, mul_comm]
    rw [Finset.sum_congr rfl fun c _ ↦ ha c, Finset.sum_congr rfl fun c _ ↦ hb c,
      pairIncidenceFourSix_dot, pairIncidenceFourSix_dot_compl]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  · have ha : ∀ c : Fin 6, witnessFixedPart s ⟨c.1, by omega⟩ *
        witnessFixedPart t ⟨c.1, by omega⟩ =
        pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ c * pairIncidenceFourSix ⟨t.1 - 4, by omega⟩ c :=
        fun c ↦ by simp [witnessFixedPart_eq_cases, c.isLt, hs4, ht4]
    have hb : ∀ c : Fin 6, witnessFixedPart s ⟨6 + c.1, by omega⟩ *
        witnessFixedPart t ⟨6 + c.1, by omega⟩ =
        (1 - pairIncidenceFourSix ⟨s.1 - 4, by omega⟩ c) *
          (1 - pairIncidenceFourSix ⟨t.1 - 4, by omega⟩ c) := fun c ↦ by
      have h1 : ¬ 6 + c.1 < 6 := by omega
      have h2 : 6 + c.1 < 12 := by omega
      simp [witnessFixedPart_eq_cases, h1, h2, hs4, ht4]
    rw [Finset.sum_congr rfl fun c _ ↦ ha c, Finset.sum_congr rfl fun c _ ↦ hb c,
      pairIncidenceFourSix_dot, pairIncidenceFourSix_compl_dot_compl]
    simp only [Fin.ext_iff]
    split_ifs <;> omega

private lemma witnessNonFixedPart_dot (s t : Fin 8) :
    ∑ j : Fin 11, witnessNonFixedPart s j * witnessNonFixedPart t j =
      if s = t then 13 else if s.1 < 4 ↔ t.1 < 4 then 12 else 10 := by
  fin_cases s <;> fin_cases t <;> decide

/-- Every row of `eightByTwentyFourOrbitSubmatrix` is of Type `2`: its first `13` entries lie in
`{0, 1}` with sum `6`, its last `11` entries lie in `{0, 1, 2}` with one `2`, nine `1`s, and one
`0`, and its total row sum is `17`. -/
theorem eightByTwentyFourOrbitSubmatrix_isTypeTwo (s : Fin 8) :
    (∀ r : Fin 13, eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ ≤ 1) ∧
      (∑ r : Fin 13, eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ = 6) ∧
      (∀ j : Fin 11, eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ ≤ 2) ∧
      (Finset.univ.filter fun j : Fin 11 ↦
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = 2).card = 1 ∧
      (Finset.univ.filter fun j : Fin 11 ↦
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = 1).card = 9 ∧
      (Finset.univ.filter fun j : Fin 11 ↦
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = 0).card = 1 ∧
      (∑ col : Fin 24, eightByTwentyFourOrbitSubmatrix s col = 17) := by
  have hr_le : ∀ r : Fin 13, witnessFixedPart s r ≤ 1 := fun r ↦ by
    rw [witnessFixedPart_eq_cases]
    split_ifs
    · exact pairIncidenceFourSix_le_one _ _
    · exact pairIncidenceFourSix_le_one _ _
    · exact pairIncidenceFourSix_le_one _ _
    · exact Nat.sub_le _ _
    · decide
  have hr_sum : ∑ r : Fin 13, witnessFixedPart s r = 6 := by
    have hsq : ∑ r : Fin 13, witnessFixedPart s r * witnessFixedPart s r =
        ∑ r : Fin 13, witnessFixedPart s r :=
      Finset.sum_congr rfl fun r _ ↦ by
        have := hr_le r; interval_cases witnessFixedPart s r <;> decide
    have hd := witnessFixedPart_dot s s
    simp only [↓reduceIte] at hd
    rw [← hsq, hd]
  have hj_le : ∀ j : Fin 11, witnessNonFixedPart s j ≤ 2 := fun j ↦ by
    rw [witnessNonFixedPart_eq_cases]
    split_ifs <;> decide
  have hj_counts :
      (Finset.univ.filter fun j : Fin 11 ↦ witnessNonFixedPart s j = 2).card = 1 ∧
      (Finset.univ.filter fun j : Fin 11 ↦ witnessNonFixedPart s j = 1).card = 9 ∧
      (Finset.univ.filter fun j : Fin 11 ↦ witnessNonFixedPart s j = 0).card = 1 ∧
      ∑ j : Fin 11, witnessNonFixedPart s j = 11 := by
    fin_cases s <;> decide
  have hcol_split : ∑ col : Fin 24, eightByTwentyFourOrbitSubmatrix s col =
      ∑ r : Fin 13, witnessFixedPart s r + ∑ j : Fin 11, witnessNonFixedPart s j := by
    rw [Fin.sum_univ_add (a := 13) (b := 11)]
    rfl
  refine ⟨hr_le, hr_sum, hj_le, hj_counts.1, hj_counts.2.1, hj_counts.2.2.1, ?_⟩
  rw [hcol_split, hr_sum, hj_counts.2.2.2]

/-- Every pair of rows `s, t : Fin 8` of `eightByTwentyFourOrbitSubmatrix` satisfies the
`(35, 17, 8)` orbit-matrix inner-product equation. -/
theorem eightByTwentyFourOrbitSubmatrix_eq2 (s t : Fin 8) :
    2 * ∑ r : Fin 13,
        eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ *
          eightByTwentyFourOrbitSubmatrix t ⟨r.1, by omega⟩ +
      ∑ j : Fin 11,
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ *
          eightByTwentyFourOrbitSubmatrix t ⟨13 + j.1, by omega⟩ =
      16 + if s = t then 9 else 0 := by
  change 2 * ∑ r : Fin 13, witnessFixedPart s r * witnessFixedPart t r +
      ∑ j : Fin 11, witnessNonFixedPart s j * witnessNonFixedPart t j =
    16 + if s = t then 9 else 0
  rw [witnessFixedPart_dot s t, witnessNonFixedPart_dot s t]
  split_ifs <;> omega

/-- Every column of `eightByTwentyFourOrbitSubmatrix` satisfies the symmetric `2-(35, 17, 8)`
orbit-matrix column-sum upper bounds (`2 * ∑ s ≤ 17` on fixed columns, `2 * ∑ s ≤ 34` on
non-fixed columns). -/
theorem eightByTwentyFourOrbitSubmatrix_colSums :
    (∀ r : Fin 13, 2 * ∑ s : Fin 8, eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ ≤ 17) ∧
      (∀ j : Fin 11,
        2 * ∑ s : Fin 8, eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ ≤ 34) := by
  constructor
  · intro r
    change 2 * ∑ s : Fin 8, witnessFixedPart s r ≤ 17
    have h8 : ∑ s : Fin 8, witnessFixedPart s r =
        (∑ i : Fin 4, witnessFixedPart ⟨i.1, by omega⟩ r) +
          ∑ i : Fin 4, witnessFixedPart ⟨4 + i.1, by omega⟩ r := by
      rw [Fin.sum_univ_add (a := 4) (b := 4)]
      rfl
    rw [h8]
    by_cases hr6 : r.1 < 6
    · have h1 : ∑ i : Fin 4, witnessFixedPart ⟨i.1, by omega⟩ r = 2 := by
        have hpt : ∀ i : Fin 4, witnessFixedPart ⟨i.1, by omega⟩ r =
            pairIncidenceFourSix i ⟨r.1, hr6⟩ := fun i ↦ by
          simp [witnessFixedPart_eq_cases, hr6, i.isLt]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, pairIncidenceFourSix_col_sum]
      have h2 : ∑ i : Fin 4, witnessFixedPart ⟨4 + i.1, by omega⟩ r = 2 := by
        have hpt : ∀ i : Fin 4, witnessFixedPart ⟨4 + i.1, by omega⟩ r =
            pairIncidenceFourSix i ⟨r.1, hr6⟩ := fun i ↦ by
          have hnot : ¬ 4 + i.1 < 4 := by omega
          simp [witnessFixedPart_eq_cases, hr6, hnot]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, pairIncidenceFourSix_col_sum]
      rw [h1, h2]; decide
    · by_cases hr12 : r.1 < 12
      · have h1 : ∑ i : Fin 4, witnessFixedPart ⟨i.1, by omega⟩ r = 2 := by
          have hpt : ∀ i : Fin 4, witnessFixedPart ⟨i.1, by omega⟩ r =
              pairIncidenceFourSix i ⟨r.1 - 6, by omega⟩ := fun i ↦ by
            simp [witnessFixedPart_eq_cases, hr6, hr12, i.isLt]
          rw [Finset.sum_congr rfl fun i _ ↦ hpt i, pairIncidenceFourSix_col_sum]
        have h2 : ∑ i : Fin 4, witnessFixedPart ⟨4 + i.1, by omega⟩ r = 2 := by
          have hpt : ∀ i : Fin 4, witnessFixedPart ⟨4 + i.1, by omega⟩ r =
              1 - pairIncidenceFourSix i ⟨r.1 - 6, by omega⟩ := fun i ↦ by
            have hnot : ¬ 4 + i.1 < 4 := by omega
            simp [witnessFixedPart_eq_cases, hr6, hr12, hnot]
          rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
          have hadd : ∑ i : Fin 4, (1 - pairIncidenceFourSix i ⟨r.1 - 6, by omega⟩) +
              ∑ i : Fin 4, pairIncidenceFourSix i ⟨r.1 - 6, by omega⟩ = 4 := by
            rw [← Finset.sum_add_distrib]
            have hpt1 : ∀ i : Fin 4, (1 - pairIncidenceFourSix i ⟨r.1 - 6, by omega⟩) +
                pairIncidenceFourSix i ⟨r.1 - 6, by omega⟩ = 1 := fun i ↦
              Nat.sub_add_cancel (pairIncidenceFourSix_le_one i _)
            rw [Finset.sum_congr rfl fun i _ ↦ hpt1 i, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin]
            simp
          rw [pairIncidenceFourSix_col_sum] at hadd
          omega
        rw [h1, h2]; decide
      · have hzero : ∀ s : Fin 8, witnessFixedPart s r = 0 := fun s ↦ by
          simp [witnessFixedPart_eq_cases, hr6, hr12]
        simp [hzero]
  · intro j
    change 2 * ∑ s : Fin 8, witnessNonFixedPart s j ≤ 34
    fin_cases j <;> decide

/-- Sharpness summary for `f = 13` non-fixed orbit rows: any family of rows satisfies `m ≤ 8`, and
`eightByTwentyFourOrbitSubmatrix` achieves `m = 8` with Type-2 rows satisfying both the
orbit-matrix inner-product equations and the column-sum feasibility bounds. -/
theorem f13_sharp_eight_rows_witness :
    (∀ (m : ℕ) (rowF : Fin m → Fin 13 → ℕ) (rowN : Fin m → Fin 11 → ℕ),
      (∀ s r, rowF s r ≤ 1) → (∀ s j, rowN s j ≤ 2) →
      (∀ s, ∑ r, rowF s r + ∑ j, rowN s j = 17) →
      (∀ s t, 2 * ∑ r, rowF s r * rowF t r + ∑ j, rowN s j * rowN t j =
        16 + if s = t then 9 else 0) →
      m ≤ 8) ∧
    (∀ s : Fin 8,
      (∀ r : Fin 13, eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ ≤ 1) ∧
      (∑ r : Fin 13, eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ = 6) ∧
      (∀ j : Fin 11, eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ ≤ 2) ∧
      (Finset.univ.filter fun j : Fin 11 ↦
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = 2).card = 1 ∧
      (Finset.univ.filter fun j : Fin 11 ↦
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = 1).card = 9 ∧
      (Finset.univ.filter fun j : Fin 11 ↦
        eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ = 0).card = 1 ∧
      (∑ col : Fin 24, eightByTwentyFourOrbitSubmatrix s col = 17)) ∧
    (∀ s t : Fin 8,
      2 * ∑ r : Fin 13,
          eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ *
            eightByTwentyFourOrbitSubmatrix t ⟨r.1, by omega⟩ +
        ∑ j : Fin 11,
          eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ *
            eightByTwentyFourOrbitSubmatrix t ⟨13 + j.1, by omega⟩ =
        16 + if s = t then 9 else 0) ∧
    (∀ r : Fin 13, 2 * ∑ s : Fin 8, eightByTwentyFourOrbitSubmatrix s ⟨r.1, by omega⟩ ≤ 17) ∧
    (∀ j : Fin 11, 2 * ∑ s : Fin 8, eightByTwentyFourOrbitSubmatrix s ⟨13 + j.1, by omega⟩ ≤ 34) :=
  ⟨fun m rowF rowN hF hN h1 h2 ↦ by
      simpa using card_le_eight_of_nonFixedRows_f13 (Fintype.card_fin 13) (Fintype.card_fin 11)
        rowF rowN hF hN h1 h2,
    eightByTwentyFourOrbitSubmatrix_isTypeTwo,
    eightByTwentyFourOrbitSubmatrix_eq2,
    eightByTwentyFourOrbitSubmatrix_colSums.1,
    eightByTwentyFourOrbitSubmatrix_colSums.2⟩

end SharpEightByTwentyFourWitness

end Papers.arxiv_2503_13722
