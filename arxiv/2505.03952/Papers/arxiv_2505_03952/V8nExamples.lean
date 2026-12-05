module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2505_03952.V8nSubgroups

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Concrete Cayley Sum Graphs $\Gamma_0, \Gamma_1, \Gamma_1', \Gamma_2, \Gamma_2'$ on $V_{8n}$

This module provides order-2 transversal/total-perfect-code helpers and formalizes Examples 11
and 12 of Section 3 (`arXiv:2505.03952v1`) under standard Lean axioms on `V8nGroup n`:

* **Order-2 transversal criteria** (`isComplement_zpowers_of_sq_eq_one_iff`,
  `not_isSquare_gen_of_sq_eq_one`, `isTotalPerfectCode_zpowers_of_sq_eq_one`,
  `isPerfectCode_zpowers_of_sq_eq_one`): clean parity/membership criteria for order-$2$ subgroups.
* **$\Gamma_0 = \mathrm{CS}(V_{8n}, X_0)$**: graph isomorphism with the complete bipartite graph
  $K_{4n, 4n}$ (`v8nGamma0IsoCompleteBipartite`, `v8nGamma0IsoCompleteBipartiteFin`), connectivity,
  $(4n)$-regularity, and total perfect codes $\langle a^j b \rangle, \langle a^j b^3 \rangle$
  ($j$ odd).
* **$\Gamma_1, \Gamma_1', \Gamma_2, \Gamma_2'$**: set identities linking the connection sets to
  `v8nEvenExpASubgroup n` and `v8nDiagSubgroup n`, connectivity of $\Gamma_1$ and $\Gamma_2$,
  disconnectedness of $\Gamma_1'$ and $\Gamma_2'$, all valid subgroup perfect and total perfect
  codes in each graph, and counterexamples disproving the two erroneous claims in Example 12.

## Main declarations

* `Papers.arxiv_2505_03952.isComplement_zpowers_of_sq_eq_one_iff`: two-element transversal
  criterion.
* `Papers.arxiv_2505_03952.v8nGamma0`,
  `Papers.arxiv_2505_03952.v8nGamma0IsoCompleteBipartiteFin`: $\Gamma_0 \simeq_g K_{4n, 4n}$.
* `Papers.arxiv_2505_03952.v8nGamma1`, `Papers.arxiv_2505_03952.v8nGamma1Prime`,
  `Papers.arxiv_2505_03952.v8nGamma2`, `Papers.arxiv_2505_03952.v8nGamma2Prime`: the four
  graphs of Example 12 with their connectivity and perfect-code / total-perfect-code properties.

## Source correspondence

* Section 3, Example 11 (`main.tex`, lines 365–372): `v8nGamma0IsoCompleteBipartite`,
  `v8nGamma0IsoCompleteBipartiteFin`,
  `connected_v8nGamma0`, `isTotalPerfectCode_v8nGamma0_ajB`, `isTotalPerfectCode_v8nGamma0_ajBCube`.
* Section 3, Example 12 (`main.tex`, lines 373–382): `v8nGamma1`, `v8nGamma1Prime`, `v8nGamma2`,
  `v8nGamma2Prime`,
  `connected_v8nGamma1`, `connected_v8nGamma2`, `not_connected_v8nGamma1Prime`,
  `not_connected_v8nGamma2Prime`, and the perfect/total-perfect-code classifications and
  refutations.

## Formalization Notes

* Example 11 (lines 367, 369): harmless typo `a^3 b^3, a^3 b^3` in the ellipsis denoting
  $Y_1 \cup Y_2 = X_0$ (confirmed by line 464).
* Example 12 (lines 380–382): $\Gamma_1'$ and $\Gamma_2'$ are disconnected because
  $Y_1 \cup Z' \subseteq \langle a^2, ab \rangle$ and
  $Y_2 \cup Z' \subseteq \langle a^2, b \rangle$;
  moreover, for every odd $n$ and odd $j$, $\langle a^j b \rangle$ and $\langle a^j b^3 \rangle$
  are neither total perfect codes of $\Gamma_1'$ (even with $1$ adjoined to $Y_1 \cup Z'$;
  $|Y_1 \cup Z'| = 4n - 1$ and $a$ has no neighbor in the subgroup) nor perfect codes of $\Gamma_2$
  ($|(Y_2 \cup Z) \cup \{1\}| = 4n + 1$ and $b^2$ has no neighbor in the subgroup).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2505_03952

private theorem mod4_cases'' (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem mod2_cases'' (q : ZMod 2) : q = 0 ∨ q = 1 := by
  rcases q with ⟨val, hlt⟩
  interval_cases val
  · left; rfl
  · right; rfl

private theorem exists_v8nElem' (n : ℕ) (g : V8nGroup n) :
    ∃ (u : ZMod (2 * n)) (v : ZMod 4), g = v8nElem n u v :=
  v8nGroup_cases (P := fun g => ∃ u v, g = v8nElem n u v) (fun u v => ⟨u, v, rfl⟩) g

/-! ### Order-2 transversal and nonsquare criteria -/

section OrderTwoHelpers

private lemma isComplement_iff_forall_existsUnique_leftCoset' {G : Type*} [Group G]
    {S : Set G} {H : Subgroup G} :
    Subgroup.IsComplement S (H : Set G) ↔ ∀ g : G, ∃! y : G, y ∈ g • (H : Set G) ∧ y ∈ S := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  refine forall_congr' fun g ↦ ⟨fun ⟨⟨t, ht⟩, htS, huniq⟩ ↦ ?_, fun ⟨y, ⟨hyH, hyS⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨g * t⁻¹, ⟨⟨t⁻¹, inv_mem ht, rfl⟩, htS⟩, ?_⟩
    rintro _ ⟨⟨h, hh, rfl⟩, hyS⟩
    have htEq : h⁻¹ = t := Subtype.ext_iff.mp (huniq ⟨h⁻¹, inv_mem hh⟩ (by simpa using hyS))
    change g * h = g * t⁻¹; rw [← inv_inv h, htEq]
  · rcases hyH with ⟨h, hh, rfl⟩
    refine ⟨⟨h⁻¹, inv_mem hh⟩, by simpa using hyS, fun ⟨t, ht⟩ htS ↦ Subtype.ext ?_⟩
    exact inv_eq_iff_eq_inv.mp (mul_left_cancel (huniq (g * t⁻¹) ⟨⟨t⁻¹, inv_mem ht, rfl⟩, htS⟩))

/-- A subset `S ⊆ G` is a left transversal of an order-2 subgroup `Subgroup.zpowers h`
(`h ≠ 1`, `h ^ 2 = 1`) if and only if for every `g : G`, `g ∈ S ↔ g * h ∉ S`. -/
theorem isComplement_zpowers_of_sq_eq_one_iff {G : Type*} [Group G] {S : Set G}
    {h : G} (hne : h ≠ 1) (hsq : h ^ 2 = 1) :
    Subgroup.IsComplement S ((Subgroup.zpowers h : Subgroup G) : Set G) ↔
      ∀ g : G, (g ∈ S ↔ g * h ∉ S) := by
  have hcoe : ((Subgroup.zpowers h : Subgroup G) : Set G) = {1, h} :=
    coe_zpowers_of_sq_eq_one hsq
  have hcos : ∀ g : G, g • ((Subgroup.zpowers h : Subgroup G) : Set G) = {g, g * h} := fun g => by
    rw [hcoe, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one]
  rw [isComplement_iff_forall_existsUnique_leftCoset']
  refine forall_congr' fun g => ?_
  rw [hcos g]
  have hne_gh : g ≠ g * h := fun heq => hne (by simpa using heq.symm)
  constructor
  · rintro ⟨y, ⟨hy_mem, hyS⟩, huniq⟩
    rcases Set.mem_insert_iff.mp hy_mem with rfl | hy_eq
    · refine ⟨fun _ ghS => hne_gh (huniq (y * h) ⟨Or.inr rfl, ghS⟩).symm, fun _ => hyS⟩
    · have hy_eq' : y = g * h := Set.mem_singleton_iff.mp hy_eq
      subst y
      refine ⟨fun gS => absurd (huniq g ⟨Or.inl rfl, gS⟩) hne_gh, fun hnot => absurd hyS hnot⟩
  · intro hx
    by_cases hgS : g ∈ S
    · refine ⟨g, ⟨Or.inl rfl, hgS⟩, ?_⟩
      rintro y ⟨hy_mem, hyS⟩
      rcases Set.mem_insert_iff.mp hy_mem with rfl | hy_eq
      · rfl
      · rw [Set.mem_singleton_iff.mp hy_eq] at hyS
        exact absurd hyS (hx.mp hgS)
    · have hghS : g * h ∈ S := by_contra fun hnot => hgS (hx.mpr hnot)
      refine ⟨g * h, ⟨Or.inr rfl, hghS⟩, ?_⟩
      rintro y ⟨hy_mem, hyS⟩
      rcases Set.mem_insert_iff.mp hy_mem with rfl | hy_eq
      · exact absurd hyS hgS
      · exact Set.mem_singleton_iff.mp hy_eq

/-- In an order-2 subgroup `H = Subgroup.zpowers h` (`h ≠ 1`, `h ^ 2 = 1`), the generator `h` is
not a square in `H`. -/
theorem not_isSquare_gen_of_sq_eq_one {G : Type*} [Group G] {h : G}
    (hne : h ≠ 1) (hsq : h ^ 2 = 1) :
    ¬ IsSquare (⟨h, Subgroup.mem_zpowers h⟩ : Subgroup.zpowers h) := by
  rintro ⟨⟨x, hx⟩, hEq⟩
  have hx_mem : x ∈ ({1, h} : Set G) := by
    rw [← coe_zpowers_of_sq_eq_one hsq]; exact hx
  have hEq' : h = x * x := congrArg Subtype.val hEq
  rcases hx_mem with rfl | rfl
  · simp only [mul_one] at hEq'; exact hne hEq'
  · rw [← sq, hsq] at hEq'; exact hne hEq'

/-- Helper bundling `IsTotalPerfectCode` verification for a normal subset `Y` meeting an order-2
subgroup `Subgroup.zpowers h` uniquely at `h`. -/
theorem isTotalPerfectCode_zpowers_of_sq_eq_one {G : Type*} [Group G] {Y : Set G}
    (hY : IsNormalSubset Y) {h : G} (hne : h ≠ 1) (hsq : h ^ 2 = 1)
    (h1not : (1 : G) ∉ Y) (hhY : h ∈ Y)
    (htrans : ∀ g : G, (g ∈ Y ↔ g * h ∉ Y)) :
    IsTotalPerfectCode (cayleySumGraph Y) ((Subgroup.zpowers h : Subgroup G) : Set G) := by
  refine isTotalPerfectCode_cayleySumGraph_of_isComplement_nonsquare hY
    ((isComplement_zpowers_of_sq_eq_one_iff hne hsq).mpr htrans)
    (h₀ := ⟨h, Subgroup.mem_zpowers h⟩) ?_ (not_isSquare_gen_of_sq_eq_one hne hsq)
  ext x
  rw [Set.mem_inter_iff, SetLike.mem_coe, ← SetLike.mem_coe, coe_zpowers_of_sq_eq_one hsq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hxY⟩
    · exact absurd hxY h1not
    · rfl
  · rintro rfl; exact ⟨Or.inr rfl, hhY⟩

/-- Helper bundling `IsPerfectCode` verification for a normal subset `X` (`1 ∉ X`) whose union
with `{1}` flips membership under right multiplication by `h`. -/
theorem isPerfectCode_zpowers_of_sq_eq_one {G : Type*} [Group G] {X : Set G}
    (hX : IsNormalSubset X) (h1not : (1 : G) ∉ X) {h : G} (hne : h ≠ 1) (hsq : h ^ 2 = 1)
    (htrans : ∀ g : G, (g ∈ X ∪ {1} ↔ g * h ∉ X ∪ {1})) :
    (cayleySumGraph X).IsPerfectCode ((Subgroup.zpowers h : Subgroup G) : Set G) :=
  isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem hX h1not
    ((isComplement_zpowers_of_sq_eq_one_iff hne hsq).mpr htrans)

/-- Parity transformation for right-multiplication by $a^j b^l$ with $j$ odd and $l \in \{0, 2\}$.
-/
theorem mul_v8nElem_inv_gen_par {n : ℕ} (i j : ZMod (2 * n)) (k : ZMod 4)
    {l : ZMod 4} (hl : l = 0 ∨ l = 2) (hj : v8nParity n j = 1) :
    ∃ (i' : ZMod (2 * n)) (k' : ZMod 4),
      v8nElem n i k * v8nElem n j l = v8nElem n i' k' ∧
        v8nParity n i' = 1 + v8nParity n i ∧
        v8nMod4Parity k' = v8nMod4Parity k := by
  have hl_par : v8nMod4Parity l = 0 := (v8nMod4Parity_eq_zero_iff l).mpr hl
  refine ⟨i + v8nSign (v8nMod4Parity k) j,
    k + l + v8nHalfTurn (v8nMod4Parity k * v8nParity n j), v8nElem_mul n i j k l, ?_, ?_⟩
  · rw [v8nParity_add]
    rcases mod2_cases'' (v8nMod4Parity k) with hk | hk <;>
      simp [hk, hj, add_comm]
  · rw [v8nMod4Parity_add, v8nMod4Parity_add, hl_par, v8nMod4Parity_v8nHalfTurn, add_zero,
      add_zero]

/-- Parity transformation for right-multiplication by $a^j b^l$ with $j$ odd and $l \in \{1, 3\}$.
-/
theorem mul_v8nElem_oddB_gen_par {n : ℕ} (i j : ZMod (2 * n)) (k l : ZMod 4)
    (hl : l = 1 ∨ l = 3) (hj : v8nParity n j = 1) :
    ∃ (i' : ZMod (2 * n)) (k' : ZMod 4),
      v8nElem n i k * v8nElem n j l = v8nElem n i' k' ∧
        v8nParity n i' = 1 + v8nParity n i ∧
        v8nMod4Parity k' = 1 + v8nMod4Parity k := by
  have hl_par : v8nMod4Parity l = 1 := (v8nMod4Parity_eq_one_iff l).mpr hl
  refine ⟨i + v8nSign (v8nMod4Parity k) j,
    k + l + v8nHalfTurn (v8nMod4Parity k * v8nParity n j), v8nElem_mul n i j k l, ?_, ?_⟩
  · rw [v8nParity_add]
    rcases mod2_cases'' (v8nMod4Parity k) with hk | hk <;>
      simp [hk, hj, add_comm]
  · rw [v8nMod4Parity_add, v8nMod4Parity_add, hl_par, v8nMod4Parity_v8nHalfTurn, add_zero,
      add_comm]

/-- Involution specification for the generator $a^n$ of `v8nSubgroupAn n` when `n` is odd. -/
theorem v8nSubgroupAn_gen_spec {n : ℕ} (hn : Odd n) :
    v8nElem n n 0 ≠ 1 ∧ v8nElem n n 0 ^ 2 = 1 :=
  (v8nElem_ne_one_and_sq_eq_one_iff hn n 0).mpr (Or.inl ⟨rfl, rfl⟩)

/-- Involution specification for the generator $a^n b^2$ of `v8nSubgroupAnBSq n` when `n` is odd.
-/
theorem v8nSubgroupAnBSq_gen_spec {n : ℕ} (hn : Odd n) :
    v8nElem n n 2 ≠ 1 ∧ v8nElem n n 2 ^ 2 = 1 :=
  (v8nElem_ne_one_and_sq_eq_one_iff hn n 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Involution specification for the generator $a^j b$ of `v8nSubgroupAjB n j` when `n` and `j`
are odd. -/
theorem v8nSubgroupAjB_gen_spec {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    v8nElem n j 1 ≠ 1 ∧ v8nElem n j 1 ^ 2 = 1 :=
  (v8nElem_ne_one_and_sq_eq_one_iff hn j 1).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hj⟩)))

/-- Involution specification for the generator $a^j b^3$ of `v8nSubgroupAjBCube n j` when `n` and
`j` are odd. -/
theorem v8nSubgroupAjBCube_gen_spec {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    v8nElem n j 3 ≠ 1 ∧ v8nElem n j 3 ^ 2 = 1 :=
  (v8nElem_ne_one_and_sq_eq_one_iff hn j 3).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hj⟩)))

end OrderTwoHelpers

/-! ### Example 11: $\Gamma_0 = \mathrm{CS}(V_{8n}, X_0) \simeq_g K_{4n, 4n}$ -/

section Gamma0

/-- The Cayley sum graph $\Gamma_0 = \mathrm{CS}(V_{8n}, X_0)$ on `V8nGroup n`. -/
def v8nGamma0 (n : ℕ) : SimpleGraph (V8nGroup n) :=
  cayleySumGraph (v8nX0 n)

theorem v8nGamma0_def (n : ℕ) : v8nGamma0 n = cayleySumGraph (v8nX0 n) := by rfl

private lemma mem_v8nX0_iff_mod4Parity {n : ℕ} (i : ZMod (2 * n)) (j : ZMod 4) :
    v8nElem n i j ∈ v8nX0 n ↔ v8nMod4Parity j = 1 := by
  rw [mem_v8nX0_iff, v8nMod4Parity_eq_one_iff]

/-- Explicit graph isomorphism $\Gamma_0 \simeq_g K(X_0, X_0^c)$ between `v8nGamma0 n` and the
complete bipartite graph on the partition `v8nX0 n` and `(v8nX0 n)ᶜ`. -/
noncomputable def v8nGamma0IsoCompleteBipartite (n : ℕ) :
    v8nGamma0 n ≃g completeBipartiteGraph (v8nX0 n) ((v8nX0 n)ᶜ : Set (V8nGroup n)) :=
  let _ := Classical.decPred (· ∈ v8nX0 n)
  { toEquiv := (Equiv.Set.sumCompl (v8nX0 n)).symm
    map_rel_iff' {g₁ g₂} := by
      rcases exists_v8nElem' n g₁ with ⟨i₁, j₁, rfl⟩
      rcases exists_v8nElem' n g₂ with ⟨i₂, j₂, rfl⟩
      rw [v8nGamma0_def, cayleySumGraph_adj_of_isNormalSubset (isNormalSubset_v8nX0 n),
        v8nElem_mul, mem_v8nX0_iff_mod4Parity, v8nMod4Parity_add, v8nMod4Parity_add,
        v8nMod4Parity_v8nHalfTurn, add_zero]
      have h1 : (Equiv.Set.sumCompl (v8nX0 n)).symm (v8nElem n i₁ j₁) =
          if h : v8nElem n i₁ j₁ ∈ v8nX0 n then Sum.inl ⟨_, h⟩ else Sum.inr ⟨_, h⟩ := by
        split_ifs with h
        · exact (Equiv.Set.sumCompl (v8nX0 n)).symm_apply_eq.mpr rfl
        · exact (Equiv.Set.sumCompl (v8nX0 n)).symm_apply_eq.mpr rfl
      have h2 : (Equiv.Set.sumCompl (v8nX0 n)).symm (v8nElem n i₂ j₂) =
          if h : v8nElem n i₂ j₂ ∈ v8nX0 n then Sum.inl ⟨_, h⟩ else Sum.inr ⟨_, h⟩ := by
        split_ifs with h
        · exact (Equiv.Set.sumCompl (v8nX0 n)).symm_apply_eq.mpr rfl
        · exact (Equiv.Set.sumCompl (v8nX0 n)).symm_apply_eq.mpr rfl
      rw [h1, h2]
      have hp₁ : v8nElem n i₁ j₁ ∈ v8nX0 n ↔ v8nMod4Parity j₁ = 1 := mem_v8nX0_iff_mod4Parity i₁ j₁
      have hp₂ : v8nElem n i₂ j₂ ∈ v8nX0 n ↔ v8nMod4Parity j₂ = 1 := mem_v8nX0_iff_mod4Parity i₂ j₂
      rcases mod2_cases'' (v8nMod4Parity j₁) with hj₁ | hj₁ <;>
        rcases mod2_cases'' (v8nMod4Parity j₂) with hj₂ | hj₂
      all_goals
        simp only [hp₁, hp₂, hj₁, hj₂, show (0 : ZMod 2) ≠ 1 by decide,
          ↓reduceDIte, completeBipartiteGraph_adj,
          Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr]
      · constructor
        · rintro (⟨hL, _⟩ | ⟨_, hL⟩) <;> exact absurd hL (by decide)
        · rintro ⟨_, h⟩; exact absurd h (by decide)
      · constructor
        · rintro (⟨hL, hR⟩ | ⟨hR, hL⟩)
          · exact absurd hL (by decide)
          · refine ⟨fun heq => ?_, by decide⟩
            rw [v8nElem_inj] at heq; rw [heq.2, hj₂] at hj₁; exact absurd hj₁ (by decide)
        · rintro ⟨_, _⟩; right; trivial
      · constructor
        · rintro (⟨hL, hR⟩ | ⟨hR, hL⟩)
          · refine ⟨fun heq => ?_, by decide⟩
            rw [v8nElem_inj] at heq; rw [heq.2, hj₂] at hj₁; exact absurd hj₁ (by decide)
          · exact absurd hL (by decide)
        · rintro ⟨_, _⟩; left; trivial
      · constructor
        · rintro (⟨_, hR⟩ | ⟨hR, _⟩) <;> exact absurd hR (by decide)
        · rintro ⟨_, h⟩; exact absurd h (by decide) }

/-- Cardinality of the complement of $X_0$ in $V_{8n}$ equals $4n$. -/
theorem natCard_compl_v8nX0 (n : ℕ) [NeZero n] :
    Nat.card ((v8nX0 n)ᶜ : Set (V8nGroup n)) = 4 * n := by
  classical
  have hsum : Nat.card (v8nX0 n) + Nat.card ((v8nX0 n)ᶜ : Set (V8nGroup n)) =
      Nat.card (V8nGroup n) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl (v8nX0 n))
  rw [natCard_v8nX0 n, natCard_v8nGroup n] at hsum
  omega

/-- Explicit graph isomorphism $\Gamma_0 \simeq_g K_{4n, 4n}$. -/
noncomputable def v8nGamma0IsoCompleteBipartiteFin (n : ℕ) [NeZero n] :
    v8nGamma0 n ≃g completeBipartiteGraph (Fin (4 * n)) (Fin (4 * n)) :=
  (v8nGamma0IsoCompleteBipartite n).trans
    (SimpleGraph.completeBipartiteGraphCongr
      (Finite.equivFinOfCardEq (natCard_v8nX0 n))
      (Finite.equivFinOfCardEq (natCard_compl_v8nX0 n)))

/-- $\Gamma_0 = \mathrm{CS}(V_{8n}, X_0)$ is connected for every positive `n`. -/
theorem connected_v8nGamma0 (n : ℕ) [NeZero n] : (v8nGamma0 n).Connected := by
  rw [v8nGamma0_def, connected_cayleySumGraph_iff_of_finite (isNormalSubset_v8nX0 n)]
  refine ⟨closure_v8nX0_eq_top, ?_⟩
  set K : Subgroup (V8nGroup n) := Subgroup.closure ((v8nX0 n)⁻¹ * v8nX0 n)
  have hA : v8nA n ∈ K := by
    have hx₁ : v8nElem n 0 3 ∈ v8nX0 n := (mem_v8nX0_iff n 0 3).mpr (Or.inr rfl)
    have hx₂ : v8nElem n (-1) 1 ∈ v8nX0 n := (mem_v8nX0_iff n (-1) 1).mpr (Or.inl rfl)
    have hprod : (v8nElem n 0 3)⁻¹ * v8nElem n (-1) 1 = v8nA n := by
      rw [inv_mul_eq_iff_eq_mul, v8nA_eq_v8nElem, v8nElem_mul, v8nElem_inj]
      refine ⟨by simp, ?_⟩
      simp only [v8nMod4Parity_three, v8nParity_one, mul_one, v8nHalfTurn_one]
      decide
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx₁) hx₂)
  have hB2 : v8nB n ^ 2 ∈ K := by
    have hx₁ : v8nElem n 0 1 ∈ v8nX0 n := (mem_v8nX0_iff n 0 1).mpr (Or.inl rfl)
    have hx₂ : v8nElem n 0 3 ∈ v8nX0 n := (mem_v8nX0_iff n 0 3).mpr (Or.inr rfl)
    have hprod : (v8nElem n 0 1)⁻¹ * v8nElem n 0 3 = v8nB n ^ 2 := by
      rw [inv_mul_eq_iff_eq_mul, v8nB_pow, v8nElem_mul, v8nElem_inj]
      refine ⟨by simp, ?_⟩
      simp only [v8nMod4Parity_one, v8nParity_zero, mul_zero, v8nHalfTurn_zero]
      decide
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx₁) hx₂)
  have hle : v8nAbelianMaxSubgroup n ≤ K := by
    rw [v8nAbelianMaxSubgroup_eq_sup, sup_le_iff, v8nSubgroupA_def, v8nSubgroupBSq_def]
    exact ⟨Subgroup.zpowers_le.mpr hA, Subgroup.zpowers_le.mpr hB2⟩
  have hind : (v8nAbelianMaxSubgroup n).index = 2 := by
    have hmul := (v8nAbelianMaxSubgroup n).index_mul_card
    rw [natCard_v8nAbelianMaxSubgroup n, natCard_v8nGroup n] at hmul
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    nlinarith
  have hpos : 0 < (v8nAbelianMaxSubgroup n).index := by rw [hind]; decide
  exact (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hle)).trans_eq hind

/-- $\Gamma_0$ is $(4n)$-regular on `V8nGroup n` (`NeZero n`). -/
theorem natCard_neighborSet_v8nGamma0 (n : ℕ) [NeZero n] (g : V8nGroup n) :
    Nat.card ((v8nGamma0 n).neighborSet g) = 4 * n := by
  have hnsq : g ^ 2 ∉ v8nX0 n := by
    rcases exists_v8nElem' n g with ⟨i, j, rfl⟩
    rw [v8nElem_sq, mem_v8nX0_iff_mod4Parity, v8nMod4Parity_add, v8nMod4Parity_add,
      v8nMod4Parity_v8nHalfTurn, add_zero, CharTwo.add_self_eq_zero]
    decide
  rw [v8nGamma0_def, natCard_neighborSet_cayleySumGraph_of_sq_notMem (isNormalSubset_v8nX0 n) hnsq,
    natCard_v8nX0 n]

/-- Every subgroup $\langle a^j b \rangle$ ($j$ odd) is a total perfect code of $\Gamma_0$. -/
theorem isTotalPerfectCode_v8nGamma0_ajB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    IsTotalPerfectCode (v8nGamma0 n) (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAjB_gen_spec hn hj
  rw [v8nGamma0_def, v8nSubgroupAjB_def]
  refine isTotalPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nX0 n) hspec.1 hspec.2
    (one_notMem_v8nX0 n) ((mem_v8nX0_iff n j 1).mpr (Or.inl rfl)) ?_
  refine v8nGroup_cases (fun i k => ?_)
  obtain ⟨i', k', heq, _, hk'⟩ := mul_v8nElem_oddB_gen_par i j k 1 (Or.inl rfl) hj
  rw [heq, mem_v8nX0_iff_mod4Parity, mem_v8nX0_iff_mod4Parity, hk']
  rcases mod2_cases'' (v8nMod4Parity k) with hk | hk <;> simp [hk]

/-- Every subgroup $\langle a^j b^3 \rangle$ ($j$ odd) is a total perfect code of $\Gamma_0$. -/
theorem isTotalPerfectCode_v8nGamma0_ajBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    IsTotalPerfectCode (v8nGamma0 n) (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAjBCube_gen_spec hn hj
  rw [v8nGamma0_def, v8nSubgroupAjBCube_def]
  refine isTotalPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nX0 n) hspec.1 hspec.2
    (one_notMem_v8nX0 n) ((mem_v8nX0_iff n j 3).mpr (Or.inr rfl)) ?_
  refine v8nGroup_cases (fun i k => ?_)
  obtain ⟨i', k', heq, _, hk'⟩ := mul_v8nElem_oddB_gen_par i j k 3 (Or.inr rfl) hj
  rw [heq, mem_v8nX0_iff_mod4Parity, mem_v8nX0_iff_mod4Parity, hk']
  rcases mod2_cases'' (v8nMod4Parity k) with hk | hk <;> simp [hk]

end Gamma0

/-! ### Example 12: $\Gamma_1, \Gamma_1', \Gamma_2, \Gamma_2'$ and Refutations -/

section Gamma1Gamma2

/-- The Cayley sum graph $\Gamma_1 = \mathrm{CS}(V_{8n}, Y_1 \cup Z)$ on `V8nGroup n`. -/
def v8nGamma1 (n : ℕ) : SimpleGraph (V8nGroup n) :=
  cayleySumGraph (v8nY1 n ∪ v8nZ n)

theorem v8nGamma1_def (n : ℕ) : v8nGamma1 n = cayleySumGraph (v8nY1 n ∪ v8nZ n) := by rfl

/-- The Cayley sum graph $\Gamma_1' = \mathrm{CS}(V_{8n}, Y_1 \cup Z')$ on `V8nGroup n`. -/
def v8nGamma1Prime (n : ℕ) : SimpleGraph (V8nGroup n) :=
  cayleySumGraph (v8nY1 n ∪ v8nZPrime n)

theorem v8nGamma1Prime_def (n : ℕ) :
    v8nGamma1Prime n = cayleySumGraph (v8nY1 n ∪ v8nZPrime n) := by rfl

/-- The Cayley sum graph $\Gamma_2 = \mathrm{CS}(V_{8n}, Y_2 \cup Z)$ on `V8nGroup n`. -/
def v8nGamma2 (n : ℕ) : SimpleGraph (V8nGroup n) :=
  cayleySumGraph (v8nY2 n ∪ v8nZ n)

theorem v8nGamma2_def (n : ℕ) : v8nGamma2 n = cayleySumGraph (v8nY2 n ∪ v8nZ n) := by rfl

/-- The Cayley sum graph $\Gamma_2' = \mathrm{CS}(V_{8n}, Y_2 \cup Z')$ on `V8nGroup n`. -/
def v8nGamma2Prime (n : ℕ) : SimpleGraph (V8nGroup n) :=
  cayleySumGraph (v8nY2 n ∪ v8nZPrime n)

theorem v8nGamma2Prime_def (n : ℕ) :
    v8nGamma2Prime n = cayleySumGraph (v8nY2 n ∪ v8nZPrime n) := by rfl

theorem isNormalSubset_v8nY1_union_v8nZ (n : ℕ) : IsNormalSubset (v8nY1 n ∪ v8nZ n) :=
  (isNormalSubset_v8nY1 n).union (isNormalSubset_v8nZ n)

theorem isNormalSubset_v8nY1_union_v8nZPrime (n : ℕ) :
    IsNormalSubset (v8nY1 n ∪ v8nZPrime n) :=
  (isNormalSubset_v8nY1 n).union (isNormalSubset_v8nZPrime n)

theorem isNormalSubset_v8nY2_union_v8nZ (n : ℕ) : IsNormalSubset (v8nY2 n ∪ v8nZ n) :=
  (isNormalSubset_v8nY2 n).union (isNormalSubset_v8nZ n)

theorem isNormalSubset_v8nY2_union_v8nZPrime (n : ℕ) :
    IsNormalSubset (v8nY2 n ∪ v8nZPrime n) :=
  (isNormalSubset_v8nY2 n).union (isNormalSubset_v8nZPrime n)

theorem one_notMem_v8nY1_union_v8nZ (n : ℕ) : (1 : V8nGroup n) ∉ v8nY1 n ∪ v8nZ n := by
  rintro (h | h)
  · exact one_notMem_v8nY1 n h
  · exact one_notMem_v8nZ n h

theorem one_notMem_v8nY1_union_v8nZPrime (n : ℕ) :
    (1 : V8nGroup n) ∉ v8nY1 n ∪ v8nZPrime n := by
  rintro (h | h)
  · exact one_notMem_v8nY1 n h
  · exact one_notMem_v8nZPrime n h

theorem one_notMem_v8nY2_union_v8nZ (n : ℕ) : (1 : V8nGroup n) ∉ v8nY2 n ∪ v8nZ n := by
  rintro (h | h)
  · exact one_notMem_v8nY2 n h
  · exact one_notMem_v8nZ n h

theorem one_notMem_v8nY2_union_v8nZPrime (n : ℕ) :
    (1 : V8nGroup n) ∉ v8nY2 n ∪ v8nZPrime n := by
  rintro (h | h)
  · exact one_notMem_v8nY2 n h
  · exact one_notMem_v8nZPrime n h

/-- $Y_1 \cup Z$ is the complement of the index-two subgroup $\langle a^2, b \rangle$. -/
theorem v8nY1_union_v8nZ_eq_compl (n : ℕ) :
    v8nY1 n ∪ v8nZ n = (v8nEvenExpASubgroup n : Set (V8nGroup n))ᶜ := by
  ext g
  refine v8nGroup_cases (P := fun g =>
    g ∈ v8nY1 n ∪ v8nZ n ↔ g ∈ (v8nEvenExpASubgroup n : Set (V8nGroup n))ᶜ) (fun i j => ?_) g
  simp only [Set.mem_union, Set.mem_compl_iff, SetLike.mem_coe, mem_v8nY1_iff, mem_v8nZ_iff,
    mem_v8nEvenExpASubgroup_iff]
  rcases mod2_cases'' (v8nParity n i) with hi | hi <;>
    rcases mod4_cases'' j with rfl | rfl | rfl | rfl <;>
    simp only [hi] <;> decide

/-- $Y_1 \cup Z'$ equals $\langle a^2, ab \rangle \setminus \{1\}$. -/
theorem v8nY1_union_v8nZPrime_eq_sdiff (n : ℕ) :
    v8nY1 n ∪ v8nZPrime n = (v8nDiagSubgroup n : Set (V8nGroup n)) \ {1} := by
  ext g
  refine v8nGroup_cases (P := fun g =>
    g ∈ v8nY1 n ∪ v8nZPrime n ↔ g ∈ (v8nDiagSubgroup n : Set (V8nGroup n)) \ {1})
    (fun i j => ?_) g
  simp only [Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, mem_v8nY1_iff, mem_v8nZPrime_iff,
    mem_v8nDiagSubgroup_iff]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01' : (0 : ZMod 4) ≠ 1 := by decide
  have h02' : (0 : ZMod 4) ≠ 2 := by decide
  have h03' : (0 : ZMod 4) ≠ 3 := by decide
  have h10' : (1 : ZMod 4) ≠ 0 := by decide
  have h12' : (1 : ZMod 4) ≠ 2 := by decide
  have h20' : (2 : ZMod 4) ≠ 0 := by decide
  have h21' : (2 : ZMod 4) ≠ 1 := by decide
  have h23' : (2 : ZMod 4) ≠ 3 := by decide
  have h30' : (3 : ZMod 4) ≠ 0 := by decide
  have h32' : (3 : ZMod 4) ≠ 2 := by decide
  rcases mod2_cases'' (v8nParity n i) with hi | hi <;>
    rcases mod4_cases'' j with rfl | rfl | rfl | rfl <;>
    simp only [hi, v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two,
      v8nMod4Parity_three, zero_add, add_zero, CharTwo.add_self_eq_zero,
      h01, h10, h01', h02', h03', h10', h12', h20', h21', h23', h30', h32'] <;>
    tauto

/-- $(Y_1 \cup Z') \cup \{1\} = \langle a^2, ab \rangle$. -/
theorem v8nY1_union_v8nZPrime_union_one (n : ℕ) :
    (v8nY1 n ∪ v8nZPrime n) ∪ {1} = (v8nDiagSubgroup n : Set (V8nGroup n)) := by
  rw [v8nY1_union_v8nZPrime_eq_sdiff,
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr (one_mem (v8nDiagSubgroup n)))]

/-- $Y_2 \cup Z$ is the complement of the index-two subgroup $\langle a^2, ab \rangle$. -/
theorem v8nY2_union_v8nZ_eq_compl (n : ℕ) :
    v8nY2 n ∪ v8nZ n = (v8nDiagSubgroup n : Set (V8nGroup n))ᶜ := by
  ext g
  refine v8nGroup_cases (P := fun g =>
    g ∈ v8nY2 n ∪ v8nZ n ↔ g ∈ (v8nDiagSubgroup n : Set (V8nGroup n))ᶜ) (fun i j => ?_) g
  simp only [Set.mem_union, Set.mem_compl_iff, SetLike.mem_coe, mem_v8nY2_iff, mem_v8nZ_iff,
    mem_v8nDiagSubgroup_iff]
  rcases mod2_cases'' (v8nParity n i) with hi | hi <;>
    rcases mod4_cases'' j with rfl | rfl | rfl | rfl <;>
    simp only [hi, v8nMod4Parity_zero, v8nMod4Parity_one, v8nMod4Parity_two,
      v8nMod4Parity_three] <;>
    decide

/-- $Y_2 \cup Z'$ equals $\langle a^2, b \rangle \setminus \{1\}$. -/
theorem v8nY2_union_v8nZPrime_eq_sdiff (n : ℕ) :
    v8nY2 n ∪ v8nZPrime n = (v8nEvenExpASubgroup n : Set (V8nGroup n)) \ {1} := by
  ext g
  refine v8nGroup_cases (P := fun g =>
    g ∈ v8nY2 n ∪ v8nZPrime n ↔ g ∈ (v8nEvenExpASubgroup n : Set (V8nGroup n)) \ {1})
    (fun i j => ?_) g
  simp only [Set.mem_union, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, mem_v8nY2_iff, mem_v8nZPrime_iff,
    mem_v8nEvenExpASubgroup_iff]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01' : (0 : ZMod 4) ≠ 1 := by decide
  have h02' : (0 : ZMod 4) ≠ 2 := by decide
  have h03' : (0 : ZMod 4) ≠ 3 := by decide
  have h10' : (1 : ZMod 4) ≠ 0 := by decide
  have h12' : (1 : ZMod 4) ≠ 2 := by decide
  have h20' : (2 : ZMod 4) ≠ 0 := by decide
  have h21' : (2 : ZMod 4) ≠ 1 := by decide
  have h23' : (2 : ZMod 4) ≠ 3 := by decide
  have h30' : (3 : ZMod 4) ≠ 0 := by decide
  have h32' : (3 : ZMod 4) ≠ 2 := by decide
  rcases mod2_cases'' (v8nParity n i) with hi | hi <;>
    rcases mod4_cases'' j with rfl | rfl | rfl | rfl <;>
    simp only [hi, h10, h01', h02', h03', h10', h12', h20', h21', h23', h30', h32'] <;>
    tauto

/-- $(Y_2 \cup Z') \cup \{1\} = \langle a^2, b \rangle$. -/
theorem v8nY2_union_v8nZPrime_union_one (n : ℕ) :
    (v8nY2 n ∪ v8nZPrime n) ∪ {1} = (v8nEvenExpASubgroup n : Set (V8nGroup n)) := by
  rw [v8nY2_union_v8nZPrime_eq_sdiff,
    Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr (one_mem (v8nEvenExpASubgroup n)))]

/-- The index of `v8nEvenExpASubgroup n` in `V8nGroup n` equals `2`. -/
theorem index_v8nEvenExpASubgroup (n : ℕ) : (v8nEvenExpASubgroup n).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨v8nElem n 1 0, v8nGroup_cases (fun i j => ?_)⟩
  rw [v8nElem_mul, mem_v8nEvenExpASubgroup_iff, mem_v8nEvenExpASubgroup_iff, v8nParity_add]
  have hpar : v8nParity n (v8nSign (v8nMod4Parity j) 1) = 1 := by
    rcases mod2_cases'' (v8nMod4Parity j) with hj | hj <;> simp [hj]
  rw [hpar]
  rcases mod2_cases'' (v8nParity n i) with hi | hi <;> simp only [hi] <;> decide

/-- The index of `v8nDiagSubgroup n` in `V8nGroup n` equals `2`. -/
theorem index_v8nDiagSubgroup (n : ℕ) : (v8nDiagSubgroup n).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨v8nElem n 0 1, v8nGroup_cases (fun i j => ?_)⟩
  rw [v8nElem_mul, mem_v8nDiagSubgroup_iff, mem_v8nDiagSubgroup_iff, v8nSign_zero_right, add_zero,
    v8nMod4Parity_add, v8nMod4Parity_add, v8nMod4Parity_one, v8nMod4Parity_v8nHalfTurn, add_zero,
    ← add_assoc]
  rcases mod2_cases'' (v8nParity n i + v8nMod4Parity j) with h | h <;> simp only [h] <;> decide

/-- $\Gamma_1 = \mathrm{CS}(V_{8n}, Y_1 \cup Z)$ is connected for every positive `n`. -/
theorem connected_v8nGamma1 (n : ℕ) [NeZero n] : (v8nGamma1 n).Connected := by
  rw [v8nGamma1_def, connected_cayleySumGraph_iff_of_finite (isNormalSubset_v8nY1_union_v8nZ n)]
  refine ⟨closure_v8nY1_union_v8nZ_eq_top, ?_⟩
  set S : Set (V8nGroup n) := v8nY1 n ∪ v8nZ n
  set K : Subgroup (V8nGroup n) := Subgroup.closure (S⁻¹ * S)
  have hx10 : v8nElem n 1 0 ∈ S :=
    Or.inr ((mem_v8nZ_iff n 1 0).mpr ⟨v8nParity_one n, Or.inl rfl⟩)
  have hxm10 : v8nElem n (-1) 0 ∈ S :=
    Or.inr ((mem_v8nZ_iff n (-1) 0).mpr ⟨by rw [v8nParity_neg, v8nParity_one], Or.inl rfl⟩)
  have hx11 : v8nElem n 1 1 ∈ S :=
    Or.inl ((mem_v8nY1_iff n 1 1).mpr ⟨v8nParity_one n, Or.inl rfl⟩)
  have hB : v8nB n ∈ K := by
    have hprod : (v8nElem n 1 0)⁻¹ * v8nElem n 1 1 = v8nB n := by
      rw [v8nB_eq_v8nElem, v8nElem_inv, v8nElem_mul, v8nElem_inj]
      simp
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx10) hx11)
  have hA2 : v8nA n ^ 2 ∈ K := by
    have hprod : (v8nElem n (-1) 0)⁻¹ * v8nElem n 1 0 = v8nA n ^ 2 := by
      rw [v8nA_pow, v8nElem_inv, v8nElem_mul, v8nElem_inj]
      simp [one_add_one_eq_two]
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hxm10) hx10)
  have hevenA : v8nEvenASubgroup n ≤ K := by
    rw [v8nEvenASubgroup_def, Subgroup.zpowers_le]; exact hA2
  have hle : v8nEvenExpASubgroup n ≤ K := by
    refine v8nGroup_cases (fun i j hg => ?_)
    rw [mem_v8nEvenExpASubgroup_iff] at hg
    have hai : v8nElem n i 0 ∈ K :=
      hevenA ((mem_v8nEvenASubgroup_iff n i 0).mpr ⟨hg, rfl⟩)
    have hbj : v8nElem n 0 j ∈ K := by
      rw [← ZMod.natCast_zmod_val j, ← v8nB_pow]
      exact pow_mem hB j.val
    have hprod : v8nElem n i 0 * v8nElem n 0 j = v8nElem n i j := by
      rw [v8nElem_mul]; simp
    rw [← hprod]
    exact mul_mem hai hbj
  have hind := index_v8nEvenExpASubgroup n
  have hpos : 0 < (v8nEvenExpASubgroup n).index := by rw [hind]; decide
  exact (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hle)).trans_eq hind

/-- $\Gamma_2 = \mathrm{CS}(V_{8n}, Y_2 \cup Z)$ is connected for every positive `n`. -/
theorem connected_v8nGamma2 (n : ℕ) [NeZero n] : (v8nGamma2 n).Connected := by
  rw [v8nGamma2_def, connected_cayleySumGraph_iff_of_finite (isNormalSubset_v8nY2_union_v8nZ n)]
  refine ⟨closure_v8nY2_union_v8nZ_eq_top, ?_⟩
  set S : Set (V8nGroup n) := v8nY2 n ∪ v8nZ n
  set K : Subgroup (V8nGroup n) := Subgroup.closure (S⁻¹ * S)
  have hx10 : v8nElem n 1 0 ∈ S :=
    Or.inr ((mem_v8nZ_iff n 1 0).mpr ⟨v8nParity_one n, Or.inl rfl⟩)
  have hxm10 : v8nElem n (-1) 0 ∈ S :=
    Or.inr ((mem_v8nZ_iff n (-1) 0).mpr ⟨by rw [v8nParity_neg, v8nParity_one], Or.inl rfl⟩)
  have hx12 : v8nElem n 1 2 ∈ S :=
    Or.inr ((mem_v8nZ_iff n 1 2).mpr ⟨v8nParity_one n, Or.inr rfl⟩)
  have hx01 : v8nElem n 0 1 ∈ S :=
    Or.inl ((mem_v8nY2_iff n 0 1).mpr ⟨v8nParity_zero n, Or.inl rfl⟩)
  have hx03 : v8nElem n 0 3 ∈ S :=
    Or.inl ((mem_v8nY2_iff n 0 3).mpr ⟨v8nParity_zero n, Or.inr rfl⟩)
  have hA2 : v8nA n ^ 2 ∈ K := by
    have hprod : (v8nElem n (-1) 0)⁻¹ * v8nElem n 1 0 = v8nA n ^ 2 := by
      rw [v8nA_pow, v8nElem_inv, v8nElem_mul, v8nElem_inj]
      simp [one_add_one_eq_two]
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hxm10) hx10)
  have hevenA : v8nEvenASubgroup n ≤ K := by
    rw [v8nEvenASubgroup_def, Subgroup.zpowers_le]; exact hA2
  have hb2 : v8nElem n 0 2 ∈ K := by
    have hprod : (v8nElem n 1 0)⁻¹ * v8nElem n 1 2 = v8nElem n 0 2 := by
      rw [v8nElem_inv, v8nElem_mul, v8nElem_inj]; simp
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx10) hx12)
  have hab : v8nElem n 1 1 ∈ K := by
    have hprod : (v8nElem n (-1) 0)⁻¹ * v8nElem n 0 1 = v8nElem n 1 1 := by
      rw [v8nElem_inv, v8nElem_mul, v8nElem_inj]; simp
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hxm10) hx01)
  have hab3 : v8nElem n 1 3 ∈ K := by
    have hprod : (v8nElem n (-1) 0)⁻¹ * v8nElem n 0 3 = v8nElem n 1 3 := by
      rw [v8nElem_inv, v8nElem_mul, v8nElem_inj]; simp
    rw [← hprod]
    exact Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hxm10) hx03)
  have hle : v8nDiagSubgroup n ≤ K := by
    refine v8nGroup_cases (fun i j hg => ?_)
    rw [mem_v8nDiagSubgroup_iff] at hg
    rcases mod4_cases'' j with rfl | rfl | rfl | rfl
    · rw [v8nMod4Parity_zero, add_zero] at hg
      exact hevenA ((mem_v8nEvenASubgroup_iff n i 0).mpr ⟨hg, rfl⟩)
    · have hi1 : v8nParity n i = 1 := by
        rcases mod2_cases'' (v8nParity n i) with h0 | h1
        · rw [h0, v8nMod4Parity_one, zero_add] at hg; exact absurd hg (by decide)
        · exact h1
      have heven : v8nParity n (i - 1) = 0 := by rw [v8nParity_sub, hi1, v8nParity_one]; decide
      have hdecomp : v8nElem n i 1 = v8nElem n (i - 1) 0 * v8nElem n 1 1 := by
        rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem (hevenA ((mem_v8nEvenASubgroup_iff n (i - 1) 0).mpr ⟨heven, rfl⟩)) hab
    · rw [v8nMod4Parity_two, add_zero] at hg
      have hdecomp : v8nElem n i 2 = v8nElem n i 0 * v8nElem n 0 2 := by
        rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem (hevenA ((mem_v8nEvenASubgroup_iff n i 0).mpr ⟨hg, rfl⟩)) hb2
    · have hi1 : v8nParity n i = 1 := by
        rcases mod2_cases'' (v8nParity n i) with h0 | h1
        · rw [h0, v8nMod4Parity_three, zero_add] at hg; exact absurd hg (by decide)
        · exact h1
      have heven : v8nParity n (i - 1) = 0 := by rw [v8nParity_sub, hi1, v8nParity_one]; decide
      have hdecomp : v8nElem n i 3 = v8nElem n (i - 1) 0 * v8nElem n 1 3 := by
        rw [v8nElem_mul]; simp
      rw [hdecomp]
      exact mul_mem (hevenA ((mem_v8nEvenASubgroup_iff n (i - 1) 0).mpr ⟨heven, rfl⟩)) hab3
  have hind := index_v8nDiagSubgroup n
  have hpos : 0 < (v8nDiagSubgroup n).index := by rw [hind]; decide
  exact (Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hle)).trans_eq hind

/-- $\Gamma_1' = \mathrm{CS}(V_{8n}, Y_1 \cup Z')$ is disconnected for every positive `n`. -/
theorem not_connected_v8nGamma1Prime (n : ℕ) [NeZero n] : ¬ (v8nGamma1Prime n).Connected := by
  intro hconn
  rw [v8nGamma1Prime_def,
    connected_cayleySumGraph_iff_of_finite (isNormalSubset_v8nY1_union_v8nZPrime n)] at hconn
  exact closure_v8nY1_union_v8nZPrime_ne_top n hconn.1

/-- $\Gamma_2' = \mathrm{CS}(V_{8n}, Y_2 \cup Z')$ is disconnected for every positive `n`. -/
theorem not_connected_v8nGamma2Prime (n : ℕ) [NeZero n] : ¬ (v8nGamma2Prime n).Connected := by
  intro hconn
  rw [v8nGamma2Prime_def,
    connected_cayleySumGraph_iff_of_finite (isNormalSubset_v8nY2_union_v8nZPrime n)] at hconn
  exact closure_v8nY2_union_v8nZPrime_ne_top n hconn.1

private lemma v8nEvenExpASubgroup_flip_of_parity_one {n : ℕ} {i₀ : ZMod (2 * n)}
    (hi₀ : v8nParity n i₀ = 1) (k₀ : ZMod 4) (g : V8nGroup n) :
    g ∈ v8nEvenExpASubgroup n ↔ g * v8nElem n i₀ k₀ ∉ v8nEvenExpASubgroup n := by
  rcases exists_v8nElem' n g with ⟨i, k, rfl⟩
  rw [v8nElem_mul, mem_v8nEvenExpASubgroup_iff, mem_v8nEvenExpASubgroup_iff, v8nParity_add]
  have hsign : v8nParity n (v8nSign (v8nMod4Parity k) i₀) = 1 := by
    rcases mod2_cases'' (v8nMod4Parity k) with hk | hk <;> simp [hk, hi₀]
  rw [hsign]
  rcases mod2_cases'' (v8nParity n i) with hi | hi
  · simp [hi]
  · simp [hi, CharTwo.add_self_eq_zero]

private lemma v8nDiagSubgroup_flip_of_sum_one {n : ℕ} {i₀ : ZMod (2 * n)} {k₀ : ZMod 4}
    (hsum : v8nParity n i₀ + v8nMod4Parity k₀ = 1) (g : V8nGroup n) :
    g ∈ v8nDiagSubgroup n ↔ g * v8nElem n i₀ k₀ ∉ v8nDiagSubgroup n := by
  rcases exists_v8nElem' n g with ⟨i, k, rfl⟩
  rw [v8nElem_mul, mem_v8nDiagSubgroup_iff, mem_v8nDiagSubgroup_iff, v8nParity_add,
    v8nMod4Parity_add, v8nMod4Parity_add, v8nMod4Parity_v8nHalfTurn, add_zero]
  have hsign : v8nParity n (v8nSign (v8nMod4Parity k) i₀) = v8nParity n i₀ := by
    rcases mod2_cases'' (v8nMod4Parity k) with hk | hk <;> simp [hk]
  rw [hsign]
  have hreord : v8nParity n i + v8nParity n i₀ + (v8nMod4Parity k + v8nMod4Parity k₀) =
      (v8nParity n i + v8nMod4Parity k) + (v8nParity n i₀ + v8nMod4Parity k₀) := by ring
  rw [hreord, hsum]
  rcases mod2_cases'' (v8nParity n i + v8nMod4Parity k) with h | h
  · simp [h]
  · simp [h, CharTwo.add_self_eq_zero]

private theorem isTotalPerfectCode_v8nGamma1_zpowers {n : ℕ} {i₀ : ZMod (2 * n)} {k₀ : ZMod 4}
    (hne : v8nElem n i₀ k₀ ≠ 1) (hsq : v8nElem n i₀ k₀ ^ 2 = 1)
    (hi₀ : v8nParity n i₀ = 1) :
    IsTotalPerfectCode (v8nGamma1 n)
      ((Subgroup.zpowers (v8nElem n i₀ k₀) : Subgroup (V8nGroup n)) : Set (V8nGroup n)) := by
  rw [v8nGamma1_def]
  have hmem : v8nElem n i₀ k₀ ∈ v8nY1 n ∪ v8nZ n := by
    rw [v8nY1_union_v8nZ_eq_compl, Set.mem_compl_iff, SetLike.mem_coe,
      mem_v8nEvenExpASubgroup_iff, hi₀]
    decide
  refine isTotalPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nY1_union_v8nZ n) hne hsq
    (one_notMem_v8nY1_union_v8nZ n) hmem fun g => ?_
  rw [v8nY1_union_v8nZ_eq_compl, Set.mem_compl_iff, Set.mem_compl_iff, SetLike.mem_coe,
    SetLike.mem_coe, v8nEvenExpASubgroup_flip_of_parity_one hi₀ k₀ g, not_not]

/-- Subgroup $\langle a^n \rangle$ is a total perfect code of $\Gamma_1$. -/
theorem isTotalPerfectCode_v8nGamma1_an {n : ℕ} (hn : Odd n) :
    IsTotalPerfectCode (v8nGamma1 n) (v8nSubgroupAn n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAn_gen_spec hn
  rw [v8nSubgroupAn_def]
  exact isTotalPerfectCode_v8nGamma1_zpowers hspec.1 hspec.2 (v8nParity_natCast_of_odd hn)

/-- Subgroup $\langle a^n b^2 \rangle$ is a total perfect code of $\Gamma_1$. -/
theorem isTotalPerfectCode_v8nGamma1_anBSq {n : ℕ} (hn : Odd n) :
    IsTotalPerfectCode (v8nGamma1 n) (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAnBSq_gen_spec hn
  rw [v8nSubgroupAnBSq_def]
  exact isTotalPerfectCode_v8nGamma1_zpowers hspec.1 hspec.2 (v8nParity_natCast_of_odd hn)

/-- Every subgroup $\langle a^j b \rangle$ ($j$ odd) is a total perfect code of $\Gamma_1$. -/
theorem isTotalPerfectCode_v8nGamma1_ajB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    IsTotalPerfectCode (v8nGamma1 n) (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAjB_gen_spec hn hj
  rw [v8nSubgroupAjB_def]
  exact isTotalPerfectCode_v8nGamma1_zpowers hspec.1 hspec.2 hj

/-- Every subgroup $\langle a^j b^3 \rangle$ ($j$ odd) is a total perfect code of $\Gamma_1$. -/
theorem isTotalPerfectCode_v8nGamma1_ajBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    IsTotalPerfectCode (v8nGamma1 n) (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAjBCube_gen_spec hn hj
  rw [v8nSubgroupAjBCube_def]
  exact isTotalPerfectCode_v8nGamma1_zpowers hspec.1 hspec.2 hj

/-- All $2n + 2$ candidate subgroups in `v8nCandidateSubgroups n` are total perfect codes of
$\Gamma_1$. -/
theorem isTotalPerfectCode_v8nGamma1_of_mem_candidateSubgroups {n : ℕ} (hn : Odd n)
    {H : Subgroup (V8nGroup n)} (hH : H ∈ v8nCandidateSubgroups n) :
    IsTotalPerfectCode (v8nGamma1 n) (H : Set (V8nGroup n)) := by
  rw [mem_v8nCandidateSubgroups_iff] at hH
  rcases hH with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact isTotalPerfectCode_v8nGamma1_an hn
  · exact isTotalPerfectCode_v8nGamma1_anBSq hn
  · exact isTotalPerfectCode_v8nGamma1_ajB hn hj
  · exact isTotalPerfectCode_v8nGamma1_ajBCube hn hj

/-- Subgroup $\langle a^n \rangle$ is a perfect code of $\Gamma_1'$. -/
theorem isPerfectCode_v8nGamma1Prime_an {n : ℕ} (hn : Odd n) :
    (v8nGamma1Prime n).IsPerfectCode (v8nSubgroupAn n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAn_gen_spec hn
  rw [v8nGamma1Prime_def, v8nSubgroupAn_def]
  refine isPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nY1_union_v8nZPrime n)
    (one_notMem_v8nY1_union_v8nZPrime n) hspec.1 hspec.2 fun g => ?_
  rw [v8nY1_union_v8nZPrime_union_one]
  exact v8nDiagSubgroup_flip_of_sum_one
    (by rw [v8nParity_natCast_of_odd hn, v8nMod4Parity_zero, add_zero]) g

/-- Subgroup $\langle a^n b^2 \rangle$ is a perfect code of $\Gamma_1'$. -/
theorem isPerfectCode_v8nGamma1Prime_anBSq {n : ℕ} (hn : Odd n) :
    (v8nGamma1Prime n).IsPerfectCode (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAnBSq_gen_spec hn
  rw [v8nGamma1Prime_def, v8nSubgroupAnBSq_def]
  refine isPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nY1_union_v8nZPrime n)
    (one_notMem_v8nY1_union_v8nZPrime n) hspec.1 hspec.2 fun g => ?_
  rw [v8nY1_union_v8nZPrime_union_one]
  exact v8nDiagSubgroup_flip_of_sum_one
    (by rw [v8nParity_natCast_of_odd hn, v8nMod4Parity_two, add_zero]) g

/-- Subgroup $\langle a^n \rangle$ is a total perfect code of $\Gamma_2$. -/
theorem isTotalPerfectCode_v8nGamma2_an {n : ℕ} (hn : Odd n) :
    IsTotalPerfectCode (v8nGamma2 n) (v8nSubgroupAn n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAn_gen_spec hn
  have hsum : v8nParity n n + v8nMod4Parity 0 = 1 := by
    rw [v8nParity_natCast_of_odd hn, v8nMod4Parity_zero, add_zero]
  have hmem : v8nElem n n 0 ∈ v8nY2 n ∪ v8nZ n := by
    rw [v8nY2_union_v8nZ_eq_compl, Set.mem_compl_iff, SetLike.mem_coe, mem_v8nDiagSubgroup_iff,
      hsum]
    decide
  rw [v8nGamma2_def, v8nSubgroupAn_def]
  refine isTotalPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nY2_union_v8nZ n) hspec.1 hspec.2
    (one_notMem_v8nY2_union_v8nZ n) hmem fun g => ?_
  rw [v8nY2_union_v8nZ_eq_compl, Set.mem_compl_iff, Set.mem_compl_iff, SetLike.mem_coe,
    SetLike.mem_coe, v8nDiagSubgroup_flip_of_sum_one hsum g, not_not]

/-- Subgroup $\langle a^n b^2 \rangle$ is a total perfect code of $\Gamma_2$. -/
theorem isTotalPerfectCode_v8nGamma2_anBSq {n : ℕ} (hn : Odd n) :
    IsTotalPerfectCode (v8nGamma2 n) (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAnBSq_gen_spec hn
  have hsum : v8nParity n n + v8nMod4Parity 2 = 1 := by
    rw [v8nParity_natCast_of_odd hn, v8nMod4Parity_two, add_zero]
  have hmem : v8nElem n n 2 ∈ v8nY2 n ∪ v8nZ n := by
    rw [v8nY2_union_v8nZ_eq_compl, Set.mem_compl_iff, SetLike.mem_coe, mem_v8nDiagSubgroup_iff,
      hsum]
    decide
  rw [v8nGamma2_def, v8nSubgroupAnBSq_def]
  refine isTotalPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nY2_union_v8nZ n) hspec.1 hspec.2
    (one_notMem_v8nY2_union_v8nZ n) hmem fun g => ?_
  rw [v8nY2_union_v8nZ_eq_compl, Set.mem_compl_iff, Set.mem_compl_iff, SetLike.mem_coe,
    SetLike.mem_coe, v8nDiagSubgroup_flip_of_sum_one hsum g, not_not]

private theorem isPerfectCode_v8nGamma2Prime_zpowers {n : ℕ} {i₀ : ZMod (2 * n)} {k₀ : ZMod 4}
    (hne : v8nElem n i₀ k₀ ≠ 1) (hsq : v8nElem n i₀ k₀ ^ 2 = 1)
    (hi₀ : v8nParity n i₀ = 1) :
    (v8nGamma2Prime n).IsPerfectCode
      ((Subgroup.zpowers (v8nElem n i₀ k₀) : Subgroup (V8nGroup n)) : Set (V8nGroup n)) := by
  rw [v8nGamma2Prime_def]
  refine isPerfectCode_zpowers_of_sq_eq_one (isNormalSubset_v8nY2_union_v8nZPrime n)
    (one_notMem_v8nY2_union_v8nZPrime n) hne hsq fun g => ?_
  rw [v8nY2_union_v8nZPrime_union_one]
  exact v8nEvenExpASubgroup_flip_of_parity_one hi₀ k₀ g

/-- Subgroup $\langle a^n \rangle$ is a perfect code of $\Gamma_2'$. -/
theorem isPerfectCode_v8nGamma2Prime_an {n : ℕ} (hn : Odd n) :
    (v8nGamma2Prime n).IsPerfectCode (v8nSubgroupAn n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAn_gen_spec hn
  rw [v8nSubgroupAn_def]
  exact isPerfectCode_v8nGamma2Prime_zpowers hspec.1 hspec.2 (v8nParity_natCast_of_odd hn)

/-- Subgroup $\langle a^n b^2 \rangle$ is a perfect code of $\Gamma_2'$. -/
theorem isPerfectCode_v8nGamma2Prime_anBSq {n : ℕ} (hn : Odd n) :
    (v8nGamma2Prime n).IsPerfectCode (v8nSubgroupAnBSq n : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAnBSq_gen_spec hn
  rw [v8nSubgroupAnBSq_def]
  exact isPerfectCode_v8nGamma2Prime_zpowers hspec.1 hspec.2 (v8nParity_natCast_of_odd hn)

/-- Every subgroup $\langle a^j b \rangle$ ($j$ odd) is a perfect code of $\Gamma_2'$. -/
theorem isPerfectCode_v8nGamma2Prime_ajB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    (v8nGamma2Prime n).IsPerfectCode (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAjB_gen_spec hn hj
  rw [v8nSubgroupAjB_def]
  exact isPerfectCode_v8nGamma2Prime_zpowers hspec.1 hspec.2 hj

/-- Every subgroup $\langle a^j b^3 \rangle$ ($j$ odd) is a perfect code of $\Gamma_2'$. -/
theorem isPerfectCode_v8nGamma2Prime_ajBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    (v8nGamma2Prime n).IsPerfectCode (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
  have hspec := v8nSubgroupAjBCube_gen_spec hn hj
  rw [v8nSubgroupAjBCube_def]
  exact isPerfectCode_v8nGamma2Prime_zpowers hspec.1 hspec.2 hj

/-- All $2n + 2$ candidate subgroups in `v8nCandidateSubgroups n` are perfect codes of $\Gamma_2'$.
-/
theorem isPerfectCode_v8nGamma2Prime_of_mem_candidateSubgroups {n : ℕ} (hn : Odd n)
    {H : Subgroup (V8nGroup n)} (hH : H ∈ v8nCandidateSubgroups n) :
    (v8nGamma2Prime n).IsPerfectCode (H : Set (V8nGroup n)) := by
  rw [mem_v8nCandidateSubgroups_iff] at hH
  rcases hH with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact isPerfectCode_v8nGamma2Prime_an hn
  · exact isPerfectCode_v8nGamma2Prime_anBSq hn
  · exact isPerfectCode_v8nGamma2Prime_ajB hn hj
  · exact isPerfectCode_v8nGamma2Prime_ajBCube hn hj

private lemma not_isTotalPerfectCode_cayleySumGraph_of_subset_diag {n : ℕ} (hn : Odd n)
    {S : Set (V8nGroup n)} (hS : S ⊆ (v8nDiagSubgroup n : Set (V8nGroup n)))
    {H : Subgroup (V8nGroup n)} (hH : H ≤ v8nDiagSubgroup n) :
    ¬ IsTotalPerfectCode (cayleySumGraph S) (H : Set (V8nGroup n)) := by
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  intro hTPC
  obtain ⟨c, ⟨hcH, hadj⟩, -⟩ := hTPC (v8nElem n 1 0)
  have h1diag : v8nElem n 1 0 ∉ v8nDiagSubgroup n := by
    rw [mem_v8nDiagSubgroup_iff, v8nParity_one, v8nMod4Parity_zero, add_zero]; decide
  have hc_diag : c ∈ v8nDiagSubgroup n := hH hcH
  rw [cayleySumGraph_adj] at hadj
  rcases hadj.2 with hprod | hprod
  · exact h1diag ((v8nDiagSubgroup n).mul_mem_cancel_right hc_diag |>.mp (hS hprod))
  · exact h1diag ((v8nDiagSubgroup n).mul_mem_cancel_left hc_diag |>.mp (hS hprod))

private lemma v8nSubgroupAjB_le_diag {n : ℕ} {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    v8nSubgroupAjB n j ≤ v8nDiagSubgroup n := by
  rw [v8nSubgroupAjB_def, Subgroup.zpowers_le, mem_v8nDiagSubgroup_iff, hj, v8nMod4Parity_one]
  decide

private lemma v8nSubgroupAjBCube_le_diag {n : ℕ} {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    v8nSubgroupAjBCube n j ≤ v8nDiagSubgroup n := by
  rw [v8nSubgroupAjBCube_def, Subgroup.zpowers_le, mem_v8nDiagSubgroup_iff, hj, v8nMod4Parity_three]
  decide

/-- Refutation of Example 12: for every odd `n` and odd `j`,
$\langle a^j b \rangle$ is not a total perfect code of
$\Gamma_1' = \mathrm{CS}(V_{8n}, Y_1 \cup Z')$. -/
theorem not_isTotalPerfectCode_v8nGamma1Prime_ajB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    ¬ IsTotalPerfectCode (v8nGamma1Prime n) (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
  rw [v8nGamma1Prime_def]
  exact not_isTotalPerfectCode_cayleySumGraph_of_subset_diag hn
    (by rw [v8nY1_union_v8nZPrime_eq_sdiff]; exact Set.sdiff_subset)
    (v8nSubgroupAjB_le_diag hj)

/-- Refutation of Example 12: for every odd `n` and odd `j`,
$\langle a^j b^3 \rangle$ is not a total perfect code of
$\Gamma_1' = \mathrm{CS}(V_{8n}, Y_1 \cup Z')$. -/
theorem not_isTotalPerfectCode_v8nGamma1Prime_ajBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    ¬ IsTotalPerfectCode (v8nGamma1Prime n) (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
  rw [v8nGamma1Prime_def]
  exact not_isTotalPerfectCode_cayleySumGraph_of_subset_diag hn
    (by rw [v8nY1_union_v8nZPrime_eq_sdiff]; exact Set.sdiff_subset)
    (v8nSubgroupAjBCube_le_diag hj)

/-- Refutation even with `{1}` adjoined to `Y_1 ∪ Z'`: $\langle a^j b \rangle$ is still not a total
perfect code of `cayleySumGraph (insert 1 (v8nY1 n ∪ v8nZPrime n))`. -/
theorem not_isTotalPerfectCode_v8nGamma1Prime_insert_one_ajB {n : ℕ} (hn : Odd n)
    {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    ¬ IsTotalPerfectCode (cayleySumGraph (insert 1 (v8nY1 n ∪ v8nZPrime n)))
      (v8nSubgroupAjB n j : Set (V8nGroup n)) :=
  not_isTotalPerfectCode_cayleySumGraph_of_subset_diag hn
    (by rw [← Set.union_singleton, v8nY1_union_v8nZPrime_union_one]) (v8nSubgroupAjB_le_diag hj)

/-- Refutation even with `{1}` adjoined to `Y_1 ∪ Z'`: $\langle a^j b^3 \rangle$ is still not a
total perfect code of `cayleySumGraph (insert 1 (v8nY1 n ∪ v8nZPrime n))`. -/
theorem not_isTotalPerfectCode_v8nGamma1Prime_insert_one_ajBCube {n : ℕ} (hn : Odd n)
    {j : ZMod (2 * n)} (hj : v8nParity n j = 1) :
    ¬ IsTotalPerfectCode (cayleySumGraph (insert 1 (v8nY1 n ∪ v8nZPrime n)))
      (v8nSubgroupAjBCube n j : Set (V8nGroup n)) :=
  not_isTotalPerfectCode_cayleySumGraph_of_subset_diag hn
    (by rw [← Set.union_singleton, v8nY1_union_v8nZPrime_union_one])
    (v8nSubgroupAjBCube_le_diag hj)

private lemma not_isPerfectCode_v8nGamma2_of_le_diag {n : ℕ} {H : Subgroup (V8nGroup n)}
    (hH : H ≤ v8nDiagSubgroup n) (hb2not : v8nElem n 0 2 ∉ H) :
    ¬ (v8nGamma2 n).IsPerfectCode (H : Set (V8nGroup n)) := by
  intro hPC
  obtain ⟨c, ⟨hcH, hadj⟩, -⟩ := hPC.existsUnique_adj (v := v8nElem n 0 2) hb2not
  rw [v8nGamma2_def, cayleySumGraph_adj_of_isNormalSubset (isNormalSubset_v8nY2_union_v8nZ n),
    v8nY2_union_v8nZ_eq_compl, Set.mem_compl_iff, SetLike.mem_coe] at hadj
  have hb2diag : v8nElem n 0 2 ∈ v8nDiagSubgroup n := by
    rw [mem_v8nDiagSubgroup_iff, v8nParity_zero, v8nMod4Parity_two, add_zero]
  exact hadj.2 (mul_mem hb2diag (hH hcH))

/-- Refutation of Example 12: for every odd `n` and odd `j`,
$\langle a^j b \rangle$ is not a perfect code of $\Gamma_2 = \mathrm{CS}(V_{8n}, Y_2 \cup Z)$. -/
theorem not_isPerfectCode_v8nGamma2_ajB {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    ¬ (v8nGamma2 n).IsPerfectCode (v8nSubgroupAjB n j : Set (V8nGroup n)) := by
  refine not_isPerfectCode_v8nGamma2_of_le_diag (v8nSubgroupAjB_le_diag hj) ?_
  change v8nElem n 0 2 ∉ (v8nSubgroupAjB n j : Set (V8nGroup n))
  rw [coe_v8nSubgroupAjB hn hj, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)

/-- Refutation of Example 12: for every odd `n` and odd `j`,
$\langle a^j b^3 \rangle$ is not a perfect code of $\Gamma_2 = \mathrm{CS}(V_{8n}, Y_2 \cup Z)$.
-/
theorem not_isPerfectCode_v8nGamma2_ajBCube {n : ℕ} (hn : Odd n) {j : ZMod (2 * n)}
    (hj : v8nParity n j = 1) :
    ¬ (v8nGamma2 n).IsPerfectCode (v8nSubgroupAjBCube n j : Set (V8nGroup n)) := by
  refine not_isPerfectCode_v8nGamma2_of_le_diag (v8nSubgroupAjBCube_le_diag hj) ?_
  change v8nElem n 0 2 ∉ (v8nSubgroupAjBCube n j : Set (V8nGroup n))
  rw [coe_v8nSubgroupAjBCube hn hj, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← v8nElem_zero_zero n, v8nElem_inj, v8nElem_inj]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)

end Gamma1Gamma2

end Papers.arxiv_2505_03952
