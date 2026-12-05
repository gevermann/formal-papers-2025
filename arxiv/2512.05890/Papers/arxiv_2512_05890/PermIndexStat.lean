module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2512_05890.PermBijection
public import Papers.arxiv_2512_05890.OddPartsIndex
public import Papers.arxiv_2512_05890.AcyclicOneJ
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Permutation Odd-Displacement Index Statistic and Examples 6.12–6.13

Formalization of Section 6 (`lines 1556–1617`) of Kassie Archer, Aaron Geary, and Robert P.
Laudone, *Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean
axioms:
- Theorem 6.11: for `j ∈ {2, 3, 4, 5, 7}` and
  `M ∈ \bar{\mathcal{I}}_n^{\{1, j\}}`, if `π = g(M)`, then `2 * M.meanderIndex = N_o(π) + 2`,
  `Even (N_o(π))`, and `M.meanderIndex = N_o(π) / 2 + 1` (in `ℕ` and `ℚ`).
- Example 6.12 (`lines 1569–1594`, `example_6_12_verification`):
  `π = 3 1 5 2 4 8 6 7 (11) 9 (10)` and `\frac{4|1|4|1|1|1}{1|1|4|1|1|4}` of index `4`.
- Example 6.13 (`lines 1596–1617`, `example_6_13_verification`):
  `π = 4 1 6 2 3 5 (10) 7 8 9` and `\frac{5|1|5}{1|1|5|1|1|1|1}` of index `5`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Structural bounds and acyclicity on `\bar{\mathcal{I}}_n^{\{1, j\}}` -/

private lemma upperIndecompOneJ_firstPart_info {n j : ℕ} {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    1 ≤ n ∧ 2 ≤ j ∧ j ≤ n ∧ firstPart M.upper = j ∧ firstPart M.lower = 1 := by
  have hm := mem_upperIndecompMeanders_iff.mp hM
  have hn : 1 ≤ n := ((Meander.isIndecomposable_def M).mp hm.1).1
  have hblocks := upperIndecompOneJ_blocks_mem hM
  have hu := hblocks.1 (firstPart M.upper) (firstPart_mem_blocks M.upper hn)
  have hl := hblocks.2 (firstPart M.lower) (firstPart_mem_blocks M.lower hn)
  have hposL : 0 < firstPart M.lower :=
    M.lower.blocks_pos (firstPart_mem_blocks M.lower hn)
  have hlt := hm.2.2
  have hfu : firstPart M.upper = j := by rcases hu with h1 | hj <;> omega
  have hfl : firstPart M.lower = 1 := by rcases hl with h1 | hj <;> omega
  have hjn : j ≤ n := by
    rcases hcons : M.upper.blocks with _ | ⟨b, bs⟩
    · have hsum := congr_arg List.sum hcons
      rw [M.upper.blocks_sum] at hsum
      simp at hsum
      omega
    · have hfb : firstPart M.upper = b := by simp [firstPart_def, hcons]
      have hsum := congr_arg List.sum hcons
      rw [M.upper.blocks_sum, List.sum_cons] at hsum
      omega
  exact ⟨hn, by omega, hjn, hfu, hfl⟩

/-- Any `M ∈ upperIndecompMeanders {1, j} n` forces `2 ≤ j`. -/
theorem two_le_of_mem_upperIndecompMeanders_one_j {n j : ℕ} {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) : 2 ≤ j :=
  (upperIndecompOneJ_firstPart_info hM).2.1

/-- Any `M ∈ upperIndecompMeanders {1, j} n` forces `j ≤ n`. -/
theorem le_of_mem_upperIndecompMeanders_one_j {n j : ℕ} {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) : j ≤ n :=
  (upperIndecompOneJ_firstPart_info hM).2.2.1

private lemma list_eq_replicate_one_of_forall_eq_one :
    ∀ {L : List ℕ}, (∀ b ∈ L, b = 1) → L = List.replicate L.sum 1
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b = 1 := h b (by simp)
    have ih := list_eq_replicate_one_of_forall_eq_one (L := bs) fun x hx ↦ h x (by simp [hx])
    subst hb
    rw [List.sum_cons, show 1 + bs.sum = bs.sum + 1 by omega, List.replicate_succ, ← ih]

private lemma isAcyclic_of_mem_upperIndecompMeanders_one_j {n j : ℕ}
    (hj : j ∈ ({2, 3, 4, 5, 7} : Finset ℕ)) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) : M.IsAcyclic := by
  have hinfo := upperIndecompOneJ_firstPart_info hM
  have hn : 1 ≤ n := hinfo.1
  have hj2 : 2 ≤ j := hinfo.2.1
  have hjn : j ≤ n := hinfo.2.2.1
  rcases eq_or_lt_of_le hjn with rfl | hlt
  · have hblocks := (upperIndecompOneJ_blocks_mem hM).2
    rcases hcons : M.lower.blocks with _ | ⟨b, bs⟩
    · have hsum := congr_arg List.sum hcons
      rw [M.lower.blocks_sum] at hsum
      simp at hsum
      omega
    · have hb1 : b = 1 := by
        simpa [firstPart_def, hcons] using hinfo.2.2.2.2
      have hsum : bs.sum = j - 1 := by
        have hs := congr_arg List.sum hcons
        rw [M.lower.blocks_sum, List.sum_cons, hb1] at hs
        omega
      have hall1 : ∀ x ∈ M.lower.blocks, x = 1 := by
        intro x hx
        rw [hcons, List.mem_cons] at hx
        rcases hx with rfl | hxs
        · exact hb1
        · rcases hblocks x (hcons ▸ List.mem_cons_of_mem b hxs) with hx1 | hxj
          · exact hx1
          · exfalso
            have hle : x ≤ bs.sum := List.le_sum_of_mem hxs
            omega
      have hones : M.lower = Composition.ones j := by
        ext1
        rw [Composition.ones_blocks]
        have heq := list_eq_replicate_one_of_forall_eq_one hall1
        rwa [M.lower.blocks_sum] at heq
      rw [Meander.isAcyclic_iff_forall_path]
      intro C
      rcases C.nonempty_supp with ⟨v, hv⟩
      refine (M.isPathComponent_def C).mpr ⟨v, hv, Or.inr ?_⟩
      rw [Meander.lowerArc_def, hones, compArcPerm_ones, Equiv.refl_apply]
  · have hm := mem_upperIndecompMeanders_iff.mp hM
    have hj_disj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hj
    have hAcyc := (isAcyclicSet_pair_one_iff hj2).mpr hj_disj
    refine hAcyc.2 n (fun m hmJ ↦ ?_) M
      (mem_restrictedIndecompMeanders_iff.mpr ⟨hm.1, hm.2.1⟩)
    rcases hmJ with rfl | rfl <;> omega

/-! ### Theorem 6.11 -/

private lemma oddPartsCount_eq_countP_decide_odd {n : ℕ} (c : Composition n) :
    oddPartsCount c = c.blocks.countP (fun b ↦ decide (Odd b)) := by
  rw [oddPartsCount_def]
  apply List.countP_congr
  intro b _
  simp [Nat.odd_iff]

/-- Theorem 6.11 (`\label{thm: -1s}`, lines 1556–1559), multiplied form:
for `j ∈ {2, 3, 4, 5, 7}` and `M ∈ \bar{\mathcal{I}}_n^{\{1, j\}}`, if `π = g(M)`, then
`2 * M.meanderIndex = N_o(π) + 2`. -/
theorem two_mul_meanderIndex_eq_oddDisplacementCount_add_two {n j : ℕ}
    (hj : j ∈ ({2, 3, 4, 5, 7} : Finset ℕ)) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    2 * M.meanderIndex =
      oddDisplacementCount
        (meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
          (le_of_mem_upperIndecompMeanders_one_j hM) M hM) + 2 := by
  have hAcyc := isAcyclic_of_mem_upperIndecompMeanders_one_j hj hM
  have hIdx := two_mul_meanderIndex_of_isAcyclic hAcyc
  have hOdd := oddDisplacementCount_meanderToPerm_add_two
    (two_le_of_mem_upperIndecompMeanders_one_j hM)
    (le_of_mem_upperIndecompMeanders_one_j hM) hM
  rw [oddPartsCount_eq_countP_decide_odd M.upper,
    oddPartsCount_eq_countP_decide_odd M.lower] at hIdx
  omega

/-- Parity of `N_o(g(M))` for `M ∈ \bar{\mathcal{I}}_n^{\{1, j\}}`: `oddDisplacementCount (g(M))`
is even. -/
theorem even_oddDisplacementCount_meanderToPerm {n j : ℕ} {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    Even (oddDisplacementCount
      (meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
        (le_of_mem_upperIndecompMeanders_one_j hM) M hM)) :=
  even_oddDisplacementCount _

/-- Theorem 6.11 (`\label{thm: -1s}`, lines 1556–1559): for `j ∈ {2, 3, 4, 5, 7}` and
`M ∈ \bar{\mathcal{I}}_n^{\{1, j\}}`, if `π = g(M)`, then `M.meanderIndex = N_o(π) / 2 + 1`. -/
theorem meanderIndex_eq_oddDisplacementCount_div_two_add_one {n j : ℕ}
    (hj : j ∈ ({2, 3, 4, 5, 7} : Finset ℕ)) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    M.meanderIndex =
      oddDisplacementCount
        (meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
          (le_of_mem_upperIndecompMeanders_one_j hM) M hM) / 2 + 1 := by
  have h := two_mul_meanderIndex_eq_oddDisplacementCount_add_two hj hM
  omega

/-- Theorem 6.11 (`\label{thm: -1s}`, lines 1556–1559), rational form:
`(M.meanderIndex : ℚ) = (N_o(π) : ℚ) / 2 + 1`. -/
theorem meanderIndex_eq_oddDisplacementCount_div_two_add_one_rat {n j : ℕ}
    (hj : j ∈ ({2, 3, 4, 5, 7} : Finset ℕ)) {M : Meander n}
    (hM : M ∈ upperIndecompMeanders {1, j} n) :
    (M.meanderIndex : ℚ) =
      (oddDisplacementCount
        (meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
          (le_of_mem_upperIndecompMeanders_one_j hM) M hM) : ℚ) / 2 + 1 := by
  have h := two_mul_meanderIndex_eq_oddDisplacementCount_add_two hj hM
  have hq : (2 : ℚ) * (M.meanderIndex : ℚ) =
      (oddDisplacementCount
        (meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
          (le_of_mem_upperIndecompMeanders_one_j hM) M hM) : ℚ) + 2 := by
    exact_mod_cast h
  linarith

/-! ### Examples 6.12 and 6.13 (`lines 1569–1617`) -/

/-- Permutation `π = 3 1 5 2 4 8 6 7 (11) 9 (10)` in `S_{11}`
(`[2, 0, 4, 1, 3, 7, 5, 6, 10, 8, 9]`), Example 6.12 (`line 1570`). -/
def example612Perm : Equiv.Perm (Fin 11) where
  toFun := ![2, 0, 4, 1, 3, 7, 5, 6, 10, 8, 9]
  invFun := ![1, 3, 0, 4, 2, 6, 7, 5, 9, 10, 8]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Meander `\frac{4|1|4|1|1|1}{1|1|4|1|1|4}` in `\bar{\mathcal{I}}_{12}^{\{1, 4\}}`,
Example 6.12 (`line 1571`). -/
def example612Meander : Meander 12 where
  upper := compOfList [4, 1, 4, 1, 1, 1] (by decide)
  lower := compOfList [1, 1, 4, 1, 1, 4] (by decide)

/-- Verification of Example 6.12 (`lines 1569–1594`):
`example612Perm ∈ \Pi_{11}^{\{-2, -1, 2\}}`,
`d(π) = [2, -1, 2, -2, -1, 2, -1, -1, 2, -1, -1]`, `N_o(π) = 6`, `f(π) = example612Meander`, and
`example612Meander.meanderIndex = 4`. -/
theorem example_6_12_verification :
    example612Perm ∈ restrictedDispPerms ({-2, -1, 2} : Set ℤ) 11 ∧
      displacementList example612Perm = [2, -1, 2, -2, -1, 2, -1, -1, 2, -1, -1] ∧
      oddDisplacementCount example612Perm = 6 ∧
      (∀ hmem : example612Perm ∈ restrictedDispPerms ({-2, -1, (4 : ℤ) - 2} : Set ℤ) 11,
        permToMeander (by decide : 2 ≤ 4) (by decide : 4 ≤ 12) example612Perm hmem =
          example612Meander) ∧
      example612Meander.meanderIndex = 4 := by
  have hmem : example612Perm ∈ restrictedDispPerms ({-2, -1, (4 : ℤ) - 2} : Set ℤ) 11 := by
    rw [mem_restrictedDispPerms_iff]
    intro i
    fin_cases i <;> decide
  have hf : ∀ hmem' : example612Perm ∈ restrictedDispPerms ({-2, -1, (4 : ℤ) - 2} : Set ℤ) 11,
      permToMeander (by decide : 2 ≤ 4) (by decide : 4 ≤ 12) example612Perm hmem' =
        example612Meander := fun _ ↦ by
    ext1 <;> ext1 <;> simp only [permToMeander_upper_blocks, permToMeander_lower_blocks,
      example612Meander, blocks_compOfList] <;> decide
  have hM : example612Meander ∈ upperIndecompMeanders {1, 4} 12 :=
    hf hmem ▸ permToMeander_mem_upperIndecompMeanders (by decide) (by decide) hmem
  have hthm := meanderIndex_eq_oddDisplacementCount_div_two_add_one
    (by decide : 4 ∈ ({2, 3, 4, 5, 7} : Finset ℕ)) hM
  have hg : meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
      (le_of_mem_upperIndecompMeanders_one_j hM) example612Meander hM = example612Perm := by
    simpa [hf hmem] using meanderToPerm_permToMeander (by decide : 2 ≤ 4) (by decide : 4 ≤ 12)
      hmem ((hf hmem).symm ▸ hM)
  have hnod : oddDisplacementCount example612Perm = 6 := by decide
  refine ⟨by simpa using hmem, by decide, hnod, hf, ?_⟩
  rw [hthm, hg, hnod]

/-- Permutation `π = 4 1 6 2 3 5 (10) 7 8 9` in `S_{10}` (`[3, 0, 5, 1, 2, 4, 9, 6, 7, 8]`),
Example 6.13 (`line 1596`). -/
def example613Perm : Equiv.Perm (Fin 10) where
  toFun := ![3, 0, 5, 1, 2, 4, 9, 6, 7, 8]
  invFun := ![1, 3, 4, 0, 5, 2, 7, 8, 9, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Meander `\frac{5|1|5}{1|1|5|1|1|1|1}` in `\bar{\mathcal{I}}_{11}^{\{1, 5\}}`,
Example 6.13 (`line 1597`). -/
def example613Meander : Meander 11 where
  upper := compOfList [5, 1, 5] (by decide)
  lower := compOfList [1, 1, 5, 1, 1, 1, 1] (by decide)

/-- Verification of Example 6.13 (`lines 1596–1617`):
`example613Perm ∈ \Pi_{10}^{\{-2, -1, 3\}}`,
`d(π) = [3, -1, 3, -2, -2, -1, 3, -1, -1, -1]`, `N_o(π) = 8`, `f(π) = example613Meander`, and
`example613Meander.meanderIndex = 5`. -/
theorem example_6_13_verification :
    example613Perm ∈ restrictedDispPerms ({-2, -1, 3} : Set ℤ) 10 ∧
      displacementList example613Perm = [3, -1, 3, -2, -2, -1, 3, -1, -1, -1] ∧
      oddDisplacementCount example613Perm = 8 ∧
      (∀ hmem : example613Perm ∈ restrictedDispPerms ({-2, -1, (5 : ℤ) - 2} : Set ℤ) 10,
        permToMeander (by decide : 2 ≤ 5) (by decide : 5 ≤ 11) example613Perm hmem =
          example613Meander) ∧
      example613Meander.meanderIndex = 5 := by
  have hmem : example613Perm ∈ restrictedDispPerms ({-2, -1, (5 : ℤ) - 2} : Set ℤ) 10 := by
    rw [mem_restrictedDispPerms_iff]
    intro i
    fin_cases i <;> decide
  have hf : ∀ hmem' : example613Perm ∈ restrictedDispPerms ({-2, -1, (5 : ℤ) - 2} : Set ℤ) 10,
      permToMeander (by decide : 2 ≤ 5) (by decide : 5 ≤ 11) example613Perm hmem' =
        example613Meander := fun _ ↦ by
    ext1 <;> ext1 <;> simp only [permToMeander_upper_blocks, permToMeander_lower_blocks,
      example613Meander, blocks_compOfList] <;> decide
  have hM : example613Meander ∈ upperIndecompMeanders {1, 5} 11 :=
    hf hmem ▸ permToMeander_mem_upperIndecompMeanders (by decide) (by decide) hmem
  have hthm := meanderIndex_eq_oddDisplacementCount_div_two_add_one
    (by decide : 5 ∈ ({2, 3, 4, 5, 7} : Finset ℕ)) hM
  have hg : meanderToPerm (two_le_of_mem_upperIndecompMeanders_one_j hM)
      (le_of_mem_upperIndecompMeanders_one_j hM) example613Meander hM = example613Perm := by
    simpa [hf hmem] using meanderToPerm_permToMeander (by decide : 2 ≤ 5) (by decide : 5 ≤ 11)
      hmem ((hf hmem).symm ▸ hM)
  have hnod : oddDisplacementCount example613Perm = 8 := by decide
  refine ⟨by simpa using hmem, by decide, hnod, hf, ?_⟩
  rw [hthm, hg, hnod]

end Papers.arxiv_2512_05890
end
