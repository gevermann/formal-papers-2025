module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24546.GroupZeta
public import Papers.arxiv_2512_24546.KernelCount
public import Papers.arxiv_2512_24546.Presentation
public import Papers.arxiv_2512_24546.SemidirectSubgroups

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Algebraic Subgroup-Lattice Separation for $G(2, 5, 3, k)$ ($k \in \{7, 15, 31\}$)

This module proves algebraically that the canonical semidirect-product models of $G(2, 5, 3, k)$
for $k \in \{7, 15, 31\}$ have pairwise non-isomorphic subgroup lattices, used in
`Papers.arxiv_2512_24546.Examples` to establish Remark 3.11 and Corollary 3.12 of Yuto Nogata,
*"Non-isomorphic metacyclic $p$-groups of split type with the same group zeta function"*
(`arXiv:2512.24546`), under standard Lean axioms.

The separation uses the lattice-isomorphism invariant `upperCoverCount K` (the number of upper
covers $K \lessdot M$ of a subgroup $K$ of order $4$), stratified via `SemidirectSubgroups` and
`KernelCount`:
* for $k = 7$, every subgroup $K$ of order $4$ has at most $12$ upper covers (at most $9$ sharp);
* for $k = 15$, $\langle s^2 \rangle$ has at least $16$ upper covers ($17$ sharp), while every
  order-$4$ subgroup has at most $20$ upper covers;
* for $k = 31$, $\langle s^2 \rangle$ has at least $32$ upper covers ($33$ sharp).

## Main declarations

* `Papers.arxiv_2512_24546.upperCoverCount` and
  `Papers.arxiv_2512_24546.upperCoverCount_map_eq`: upper-cover counts and their invariance under
  subgroup-lattice isomorphisms.
* `Papers.arxiv_2512_24546.splitMetacyclicGroup_253_not_subgroupLatticeIso`: pairwise
  non-isomorphism of the subgroup lattices of the canonical `SplitMetacyclicGroup` models of
  $G(2, 5, 3, k)$ for distinct $k \in \{7, 15, 31\}$.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 3, Remark 3.11 and Corollary 3.12 (line 1249):
    `splitMetacyclicGroup_253_not_subgroupLatticeIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Upper-Cover Counts as a Subgroup-Lattice Invariant -/

/-- Number of upper covers $M \le G$ ($K \lessdot M$) of a subgroup $K \le G$. -/
noncomputable def upperCoverCount {G : Type*} [Group G] (K : Subgroup G) : ℕ :=
  {M : Subgroup G | K ⋖ M}.ncard

/-- Unfolding equation for `upperCoverCount`. -/
theorem upperCoverCount_def {G : Type*} [Group G] (K : Subgroup G) :
    upperCoverCount K = {M : Subgroup G | K ⋖ M}.ncard :=
  rfl

/-- Any order isomorphism `Φ : Subgroup G₁ ≃o Subgroup G₂` preserves upper-cover counts. -/
theorem upperCoverCount_map_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (Φ : Subgroup G₁ ≃o Subgroup G₂) (K : Subgroup G₁) :
    upperCoverCount (Φ K) = upperCoverCount K := by
  simp only [upperCoverCount_def]
  refine (Set.ncard_congr (fun M _ ↦ Φ M) ?_ ?_ ?_).symm
  · intro M hM
    exact (apply_covBy_apply_iff Φ).mpr hM
  · intro M₁ _ M₂ _ h
    exact Φ.injective h
  · intro N hN
    refine ⟨Φ.symm N, ?_, Φ.apply_symm_apply N⟩
    exact (apply_covBy_apply_iff Φ).mp (by rwa [Φ.apply_symm_apply])

/-! ### 2. Stratum Cardinalities and Inclusion Bounds for $(p, m, n) = (2, 5, 3)$ -/

private lemma isPGroup_splitMetacyclic_253 {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1) :
    IsPGroup 2 (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu) := by
  refine IsPGroup.of_card (n := 8) ?_
  rw [SplitMetacyclicGroup.nat_card]
  decide

private lemma natCard_stratum_253 {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 3) :
    Nat.card (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 i) (subgpB 2 3 j)) =
      Nat.card (kernelNormHom 2 5 3 i j hi u).ker := by
  let qact := quotientAction _ (L := subgpB 2 3 j) inferInstance
    (fun _ _ ↦ subgpA_action_invariant Nat.prime_two hu i _)
  let eq1 := semidirectSubgroupStratumEquivQuotient
    (SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu) (subgpA 2 5 i) (subgpB 2 3 j)
    inferInstance (fun _ _ ↦ subgpA_action_invariant Nat.prime_two hu i _)
  let eq2 := semidirectBotStratumEquivCrossedHom qact (⊤ : Subgroup (subgpB 2 3 j))
  let eq3 := crossedHomEquivKernelNij Nat.prime_two hi hj hu
  exact Nat.card_congr ((eq1.trans eq2).trans eq3)

private lemma kernelMultiplier_253_val {k : ℤ} {u : (ZMod (2 ^ 5))ˣ}
    (hu_val : (u : ZMod (2 ^ 5)) = (k : ZMod (2 ^ 5))) {i j : ℕ} (hi : i ≤ 5) :
    (kernelMultiplier 2 5 3 i j hi u : ZMod (2 ^ (5 - i))) =
      (k : ZMod (2 ^ (5 - i))) ^ (2 ^ (3 - j)) := by
  have : NeZero (2 ^ 5) := ⟨by decide⟩
  have : NeZero (2 ^ (5 - i)) := ⟨pow_ne_zero (5 - i) (by decide)⟩
  rw [kernelMultiplier_def, Units.val_pow_eq_pow_val, hu_val, map_pow, map_intCast]

private lemma stratum_ncard_253 {k : ℤ}
    (hk : k ∈ ({7, 15, 31} : Finset ℤ)) {u : (ZMod (2 ^ 5))ˣ}
    (hu : u ^ (2 ^ 3) = 1) (hu_val : (u : ZMod (2 ^ 5)) = (k : ZMod (2 ^ 5))) :
    (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 3) (subgpB 2 3 0)).ncard = 1 ∧
    (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 2) (subgpB 2 3 1)).ncard = 2 ∧
    (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 1) (subgpB 2 3 2)).ncard = 4 := by
  have hcard_30 :
      (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
        (subgpA 2 5 3) (subgpB 2 3 0)).ncard = 1 := by
    rw [← Nat.card_coe_set_eq, natCard_stratum_253 hu (by decide) (by decide),
      card_kernelNormHom_ker_of_two (by decide) (by decide) hu]
    have hm1 : kernelMultiplier 2 5 3 3 0 (by decide) u = 1 := by
      rw [kernelMultiplier_253_val hu_val (by decide)]
      fin_cases hk <;> decide
    have hm : (kernelMultiplier 2 5 3 3 0 (by decide) u).val ≡ 1 [MOD 2 ^ (5 - 3)] := by
      have : Fact (1 < 2 ^ (5 - 3)) := ⟨by decide⟩
      rw [hm1, ZMod.val_one]
    simp only [hm, ↓reduceIte]
    decide
  have hcard_21 :
      (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
        (subgpA 2 5 2) (subgpB 2 3 1)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, natCard_stratum_253 hu (by decide) (by decide),
      card_kernelNormHom_ker_of_two (by decide) (by decide) hu]
    have hm1 : kernelMultiplier 2 5 3 2 1 (by decide) u = 1 := by
      rw [kernelMultiplier_253_val hu_val (by decide)]
      fin_cases hk <;> decide
    have hm : (kernelMultiplier 2 5 3 2 1 (by decide) u).val ≡ 1 [MOD 2 ^ (5 - 2)] := by
      have : Fact (1 < 2 ^ (5 - 2)) := ⟨by decide⟩
      rw [hm1, ZMod.val_one]
    simp only [hm, ↓reduceIte]
    decide
  have hcard_12 :
      (semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
        (subgpA 2 5 1) (subgpB 2 3 2)).ncard = 4 := by
    rw [← Nat.card_coe_set_eq, natCard_stratum_253 hu (by decide) (by decide),
      card_kernelNormHom_ker_of_two (by decide) (by decide) hu]
    have hm1 : kernelMultiplier 2 5 3 1 2 (by decide) u = 1 := by
      rw [kernelMultiplier_253_val hu_val (by decide)]
      fin_cases hk <;> decide
    have hm : (kernelMultiplier 2 5 3 1 2 (by decide) u).val ≡ 1 [MOD 2 ^ (5 - 1)] := by
      have : Fact (1 < 2 ^ (5 - 1)) := ⟨by decide⟩
      rw [hm1, ZMod.val_one]
    simp only [hm, ↓reduceIte]
    decide
  exact ⟨hcard_30, hcard_21, hcard_12⟩

private lemma exists_stratum_of_natCard_253 {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    (H : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu)) :
    ∃ i ≤ 5, ∃ j ≤ 3,
      H ∈ semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
        (subgpA 2 5 i) (subgpB 2 3 j) ∧
      Nat.card H = 2 ^ (i + j) := by
  obtain ⟨i, ⟨hi, hi_eq⟩, _⟩ :=
    existsUnique_subgpA_eq Nat.prime_two (H.comap SemidirectProduct.inl)
  obtain ⟨j, ⟨hj, hj_eq⟩, _⟩ :=
    existsUnique_subgpA_eq Nat.prime_two (H.map SemidirectProduct.rightHom)
  have hmem :
      H ∈ semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
        (subgpA 2 5 i) (subgpB 2 3 j) :=
    ⟨hi_eq, hj_eq⟩
  have hcard := natCard_eq_mul_of_mem_semidirectSubgroupStratum hmem
  rw [natCard_subgpA Nat.prime_two hi, natCard_subgpB Nat.prime_two hj, ← pow_add] at hcard
  exact ⟨i, hi, j, hj, hmem, hcard⟩

private lemma le_indices_of_le_stratum_253 {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    {K M : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu)} (hKM : K ≤ M)
    {i j i' j' : ℕ} (hi : i ≤ 5) (hj : j ≤ 3) (hi' : i' ≤ 5) (hj' : j' ≤ 3)
    (hK : K ∈ semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 i) (subgpB 2 3 j))
    (hM : M ∈ semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 i') (subgpB 2 3 j')) :
    i ≤ i' ∧ j ≤ j' := by
  have hA : subgpA 2 5 i ≤ subgpA 2 5 i' := by
    rw [← hK.1, ← hM.1]
    exact Subgroup.comap_mono hKM
  have hB : subgpB 2 3 j ≤ subgpB 2 3 j' := by
    rw [← hK.2, ← hM.2]
    exact Subgroup.map_mono hKM
  have hpowA : 2 ^ i ≤ 2 ^ i' := by
    rw [← natCard_subgpA Nat.prime_two hi, ← natCard_subgpA Nat.prime_two hi']
    exact Subgroup.card_le_of_le hA
  have hpowB : 2 ^ j ≤ 2 ^ j' := by
    rw [← natCard_subgpB Nat.prime_two hj, ← natCard_subgpB Nat.prime_two hj']
    exact Subgroup.card_le_of_le hB
  exact ⟨Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp hpowA,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp hpowB⟩

private lemma subgpA_zero_253 : subgpA 2 5 0 = ⊥ := by
  change Subgroup.zpowers (Multiplicative.ofAdd ((2 ^ (5 - 0) : ℕ) : ZMod (2 ^ 5))) = ⊥
  rw [Nat.sub_zero, ZMod.natCast_self, ofAdd_zero, Subgroup.zpowers_one_eq_bot]

private lemma subgpB_three_253 : subgpB 2 3 3 = ⊤ := by
  change Subgroup.zpowers (Multiplicative.ofAdd ((2 ^ (3 - 3) : ℕ) : ZMod (2 ^ 3))) = ⊤
  rw [Nat.sub_self, pow_zero, Nat.cast_one, eq_top_iff]
  rintro x -
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  refine ⟨z, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, hz]

private lemma card_fibers_above_02_le {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu)}
    (hK : K ∈ semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
      (subgpA 2 5 0) (subgpB 2 3 2)) :
    {M : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu) |
      M ∈ semidirectSubgroupStratum (φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu)
        (subgpA 2 5 0) (subgpB 2 3 3) ∧ K ≤ M}.ncard ≤
      Nat.gcd (1 + (u : ZMod (2 ^ 5))).val 32 := by
  let G := SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu
  let φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu
  have h2_mem_B2 : Multiplicative.ofAdd (2 : ZMod (2 ^ 3)) ∈ subgpB 2 3 2 := by
    change Multiplicative.ofAdd (2 : ZMod (2 ^ 3)) ∈
      Subgroup.zpowers (Multiplicative.ofAdd ((2 ^ (3 - 2) : ℕ) : ZMod (2 ^ 3)))
    rw [show 3 - 2 = 1 by decide, pow_one, Nat.cast_ofNat]
    exact Subgroup.mem_zpowers _
  have h2_in_Kmap : Multiplicative.ofAdd (2 : ZMod (2 ^ 3)) ∈ K.map SemidirectProduct.rightHom := by
    rw [hK.2]; exact h2_mem_B2
  obtain ⟨gK, hgK, hgKr⟩ := Subgroup.mem_map.mp h2_in_Kmap
  let xK : ZMod (2 ^ 5) := Multiplicative.toAdd gK.left
  have hunique_right : ∀ (M : Subgroup G),
      M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3) →
      ∀ g₁ ∈ M, ∀ g₂ ∈ M, g₁.right = g₂.right → g₁ = g₂ := by
    intro M hM g₁ hg₁ g₂ hg₂ hr
    have hr1 : (g₁ * g₂⁻¹).right = 1 := by
      dsimp only [G] at g₁ g₂ ⊢
      rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hr, mul_inv_cancel]
    have hinl : SemidirectProduct.inl (g₁ * g₂⁻¹).left = g₁ * g₂⁻¹ := by
      ext <;> simp [hr1]
    have hmemA : (g₁ * g₂⁻¹).left ∈ M.comap SemidirectProduct.inl := by
      rw [Subgroup.mem_comap, hinl]
      exact M.mul_mem hg₁ (M.inv_mem hg₂)
    rw [hM.1, subgpA_zero_253, Subgroup.mem_bot] at hmemA
    have h1 : g₁ * g₂⁻¹ = 1 := by rw [← hinl, hmemA, map_one]
    exact eq_of_mul_inv_eq_one h1
  let pickZ : ∀ M : Subgroup G,
      M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3) → ZMod (2 ^ 5) :=
    fun M hM ↦
      have h1 : Multiplicative.ofAdd (1 : ZMod (2 ^ 3)) ∈ M.map SemidirectProduct.rightHom := by
        rw [hM.2, subgpB_three_253]; trivial
      Multiplicative.toAdd (Classical.choose (Subgroup.mem_map.mp h1)).left
  have hpickZ_mem : ∀ (M : Subgroup G)
      (hM : M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3)),
      (⟨Multiplicative.ofAdd (pickZ M hM), Multiplicative.ofAdd (1 : ZMod (2 ^ 3))⟩ : G) ∈ M := by
    intro M hM
    have h1 : Multiplicative.ofAdd (1 : ZMod (2 ^ 3)) ∈ M.map SemidirectProduct.rightHom := by
      rw [hM.2, subgpB_three_253]; trivial
    let g := Classical.choose (Subgroup.mem_map.mp h1)
    have hg_spec := Classical.choose_spec (Subgroup.mem_map.mp h1)
    have heq : (⟨Multiplicative.ofAdd (pickZ M hM), Multiplicative.ofAdd (1 : ZMod (2 ^ 3))⟩ :
        G) = g := by
      ext
      · simp [pickZ, g]
      · exact hg_spec.2.symm
    rw [heq]
    exact hg_spec.1
  have hpickZ_inj : ∀ {M₁ M₂ : Subgroup G}
      (hM₁ : M₁ ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3))
      (hM₂ : M₂ ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3)),
      pickZ M₁ hM₁ = pickZ M₂ hM₂ → M₁ = M₂ := by
    intro M₁ M₂ hM₁ hM₂ hz
    let g₀ : G := ⟨Multiplicative.ofAdd (pickZ M₁ hM₁), Multiplicative.ofAdd (1 : ZMod (2 ^ 3))⟩
    have hg₀_1 : g₀ ∈ M₁ := hpickZ_mem M₁ hM₁
    have hg₀_2 : g₀ ∈ M₂ := by
      have h := hpickZ_mem M₂ hM₂
      rwa [← hz] at h
    have hle : ∀ {A B : Subgroup G},
        A ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3) →
        g₀ ∈ A → g₀ ∈ B → A ≤ B := by
      intro A B hA hgA hgB x hxA
      let r : ℕ := (Multiplicative.toAdd x.right).val
      have hr : (g₀ ^ r).right = x.right := by
        rw [← SemidirectProduct.rightHom_eq_right, map_pow, SemidirectProduct.rightHom_eq_right]
        apply Multiplicative.toAdd.injective
        change r • (1 : ZMod (2 ^ 3)) = Multiplicative.toAdd x.right
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      have hxg : x = g₀ ^ r := hunique_right A hA x hxA (g₀ ^ r) (A.pow_mem hgA r) hr.symm
      rw [hxg]
      exact B.pow_mem hgB r
    exact le_antisymm (hle hM₁ hg₀_1 hg₀_2) (hle hM₂ hg₀_2 hg₀_1)
  let S : Set (Subgroup G) :=
    {M | M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3) ∧ K ≤ M}
  let T : Set (ZMod (2 ^ 5)) := {z | (1 + (u : ZMod (2 ^ 5))) * z = xK}
  have hS_le_T : S.ncard ≤ T.ncard := by
    classical
    refine Set.ncard_le_ncard_of_injOn
      (fun M ↦ if hM : M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3)
        then pickZ M hM else 0) ?_ ?_ (Set.toFinite T)
    · intro M hM
      rw [Set.mem_ofPred_eq] at hM ⊢
      simp only [hM.1, ↓reduceDIte]
      let g₀ : G := ⟨Multiplicative.ofAdd (pickZ M hM.1), Multiplicative.ofAdd (1 : ZMod (2 ^ 3))⟩
      have hsq : g₀ * g₀ ∈ M := M.mul_mem (hpickZ_mem M hM.1) (hpickZ_mem M hM.1)
      have hsq_eq : g₀ * g₀ =
          ⟨Multiplicative.ofAdd ((1 + (u : ZMod (2 ^ 5))) * pickZ M hM.1),
            Multiplicative.ofAdd (2 : ZMod (2 ^ 3))⟩ := by
        ext
        · change Multiplicative.toAdd (Multiplicative.ofAdd (pickZ M hM.1) *
              SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu
                (Multiplicative.ofAdd (1 : ZMod (2 ^ 3))) (Multiplicative.ofAdd (pickZ M hM.1))) = _
          rw [SplitMetacyclicGroup.action_ofAdd_one, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
            toAdd_ofAdd]
          ring
        · change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod (2 ^ 3)) *
              Multiplicative.ofAdd (1 : ZMod (2 ^ 3))) = _
          simp only [toAdd_mul, toAdd_ofAdd]
          norm_num
      rw [hsq_eq] at hsq
      have hgK_M : gK ∈ M := hM.2 hgK
      have hright_eq : (⟨Multiplicative.ofAdd ((1 + (u : ZMod (2 ^ 5))) * pickZ M hM.1),
          Multiplicative.ofAdd (2 : ZMod (2 ^ 3))⟩ : G).right = gK.right := by
        exact (hgKr : gK.right = Multiplicative.ofAdd (2 : ZMod (2 ^ 3))).symm
      have heq := hunique_right M hM.1 _ hsq gK hgK_M hright_eq
      have hl := congrArg (fun g : G ↦ Multiplicative.toAdd g.left) heq
      simpa [xK] using hl
    · intro M₁ hM₁ M₂ hM₂ hEq
      simp only [hM₁.1, hM₂.1, ↓reduceDIte] at hEq
      exact hpickZ_inj hM₁.1 hM₂.1 hEq
  have hT_le_ker : T.ncard ≤ Nat.gcd (1 + (u : ZMod (2 ^ 5))).val 32 := by
    have hcard_ker : Nat.card {w : ZMod (2 ^ 5) // (1 + (u : ZMod (2 ^ 5))) * w = 0} =
        Nat.gcd (1 + (u : ZMod (2 ^ 5))).val 32 :=
      card_zmod_mul_ker_eq_gcd (N := 2 ^ 5) (1 + (u : ZMod (2 ^ 5)))
    rw [← hcard_ker]
    change T.ncard ≤ Nat.card ↑({w : ZMod (2 ^ 5) | (1 + (u : ZMod (2 ^ 5))) * w = 0})
    rw [Nat.card_coe_set_eq]
    rcases T.eq_empty_or_nonempty with hT_emp | ⟨z₀, hz₀⟩
    · simp [hT_emp]
    · have hz₀' : (1 + (u : ZMod (2 ^ 5))) * z₀ = xK := hz₀
      refine Set.ncard_le_ncard_of_injOn (fun z ↦ z - z₀) ?_ ?_ (Set.toFinite _)
      · intro z hz
        rw [Set.mem_ofPred_eq] at hz ⊢
        rw [mul_sub, hz, hz₀', sub_self]
      · intro z₁ _ z₂ _ hsub
        exact sub_left_injective hsub
  exact hS_le_T.trans hT_le_ker

private lemma upperCoverCount_le_of_stratum_253 {k : ℤ}
    (hk : k ∈ ({7, 15, 31} : Finset ℤ)) {u : (ZMod (2 ^ 5))ˣ}
    (hu : u ^ (2 ^ 3) = 1) (hu_val : (u : ZMod (2 ^ 5)) = (k : ZMod (2 ^ 5)))
    (K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu)) (hK_card : Nat.card K = 4) :
    upperCoverCount K ≤ max 6 (4 + Nat.gcd (1 + (u : ZMod (2 ^ 5))).val 32) := by
  let G := SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  let φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu
  obtain ⟨hc30, hc21, hc12⟩ := stratum_ncard_253 hk hu hu_val
  obtain ⟨i, hi, j, hj, hK_str, hK_pow⟩ := exists_stratum_of_natCard_253 hu K
  have hij : i + j = 2 := by
    rw [hK_card] at hK_pow
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hK_pow)).symm
  have hcov_sub : ∀ M ∈ {M : Subgroup G | K ⋖ M},
      ∃ i' ≤ 5, ∃ j' ≤ 3, i ≤ i' ∧ j ≤ j' ∧ i' + j' = 3 ∧
        M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 i') (subgpB 2 3 j') ∧ K ≤ M := by
    intro M hM
    rw [Set.mem_ofPred_eq] at hM
    have hKM : K ≤ M := hM.le
    have hM_card : Nat.card M = 8 := by
      rw [(subgroup_covBy_iff_natCard_eq_mul Nat.prime_two
        (isPGroup_splitMetacyclic_253 hu) hKM).mp hM, hK_card]
    obtain ⟨i', hi', j', hj', hM_str, hM_pow⟩ := exists_stratum_of_natCard_253 hu M
    have hij' : i' + j' = 3 := by
      rw [hM_card] at hM_pow
      exact (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using hM_pow)).symm
    obtain ⟨hii', hjj'⟩ := le_indices_of_le_stratum_253 hu hKM hi hj hi' hj' hK_str hM_str
    exact ⟨i', hi', j', hj', hii', hjj', hij', hM_str, hKM⟩
  rcases (show (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hsub : {M : Subgroup G | K ⋖ M} ⊆
        semidirectSubgroupStratum (φ := φ) (subgpA 2 5 3) (subgpB 2 3 0) ∪
        semidirectSubgroupStratum (φ := φ) (subgpA 2 5 2) (subgpB 2 3 1) := by
      intro M hM
      obtain ⟨i', _, j', _, hii', hjj', hij', hM_str, _⟩ := hcov_sub M hM
      rcases (show (i' = 3 ∧ j' = 0) ∨ (i' = 2 ∧ j' = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hM_str
      · exact Or.inr hM_str
    have hle : upperCoverCount K ≤
        (semidirectSubgroupStratum (φ := φ) (subgpA 2 5 3) (subgpB 2 3 0)).ncard +
        (semidirectSubgroupStratum (φ := φ) (subgpA 2 5 2) (subgpB 2 3 1)).ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [hc30, hc21] at hle
    omega
  · have hsub : {M : Subgroup G | K ⋖ M} ⊆
        semidirectSubgroupStratum (φ := φ) (subgpA 2 5 2) (subgpB 2 3 1) ∪
        semidirectSubgroupStratum (φ := φ) (subgpA 2 5 1) (subgpB 2 3 2) := by
      intro M hM
      obtain ⟨i', _, j', _, hii', hjj', hij', hM_str, _⟩ := hcov_sub M hM
      rcases (show (i' = 2 ∧ j' = 1) ∨ (i' = 1 ∧ j' = 2) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hM_str
      · exact Or.inr hM_str
    have hle : upperCoverCount K ≤
        (semidirectSubgroupStratum (φ := φ) (subgpA 2 5 2) (subgpB 2 3 1)).ncard +
        (semidirectSubgroupStratum (φ := φ) (subgpA 2 5 1) (subgpB 2 3 2)).ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [hc21, hc12] at hle
    omega
  · have hsub : {M : Subgroup G | K ⋖ M} ⊆
        semidirectSubgroupStratum (φ := φ) (subgpA 2 5 1) (subgpB 2 3 2) ∪
        {M : Subgroup G |
          M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3) ∧ K ≤ M} := by
      intro M hM
      obtain ⟨i', _, j', _, hii', hjj', hij', hM_str, hKM⟩ := hcov_sub M hM
      rcases (show (i' = 1 ∧ j' = 2) ∨ (i' = 0 ∧ j' = 3) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hM_str
      · exact Or.inr ⟨hM_str, hKM⟩
    have hle : upperCoverCount K ≤
        (semidirectSubgroupStratum (φ := φ) (subgpA 2 5 1) (subgpB 2 3 2)).ncard +
        {M : Subgroup G |
          M ∈ semidirectSubgroupStratum (φ := φ) (subgpA 2 5 0) (subgpB 2 3 3) ∧ K ≤ M}.ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hfib := card_fibers_above_02_le hu hK_str
    rw [hc12] at hle
    exact le_trans (le_trans hle (Nat.add_le_add_left hfib 4)) (le_max_right _ _)

private lemma geomSum_zmod_pow_mod_eight {u : (ZMod (2 ^ 5))ˣ} (hu : u ^ (2 ^ 3) = 1)
    {z : ZMod (2 ^ 5)}
    (hz : (∑ ν ∈ Finset.range 8, (u : ZMod (2 ^ 5)) ^ ν) * z = 0) (r : ℕ) :
    (∑ ν ∈ Finset.range r, (u : ZMod (2 ^ 5)) ^ ν) * z =
      (∑ ν ∈ Finset.range (r % 2 ^ 3), (u : ZMod (2 ^ 5)) ^ ν) * z := by
  have hu8 : (u : ZMod (2 ^ 5)) ^ 8 = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val hu
  have hblock : ∀ q : ℕ, (∑ ν ∈ Finset.range (q * 8), (u : ZMod (2 ^ 5)) ^ ν) * z = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, add_mul, ih, zero_add]
      have hshift : ∑ ν ∈ Finset.range 8, (u : ZMod (2 ^ 5)) ^ (q * 8 + ν) =
          ∑ ν ∈ Finset.range 8, (u : ZMod (2 ^ 5)) ^ ν := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [pow_add, mul_comm q 8, pow_mul, hu8, one_pow, one_mul]
      rw [hshift, hz]
  conv_lhs => rw [← Nat.div_add_mod r 8, mul_comm 8 (r / 8)]
  rw [Finset.sum_range_add, add_mul, hblock, zero_add]
  have hshift : ∑ ν ∈ Finset.range (r % 8), (u : ZMod (2 ^ 5)) ^ (r / 8 * 8 + ν) =
      ∑ ν ∈ Finset.range (r % 8), (u : ZMod (2 ^ 5)) ^ ν := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [pow_add, mul_comm (r / 8) 8, pow_mul, hu8, one_pow, one_mul]
  rw [hshift]
  rfl

private lemma exists_orderFour_upperCoverCount_ge_of_normSum_zero {u : (ZMod (2 ^ 5))ˣ}
    (hu : u ^ (2 ^ 3) = 1) (hsum : ∑ ν ∈ Finset.range 8, (u : ZMod (2 ^ 5)) ^ ν = 0) :
    ∃ K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu),
      Nat.card K = 4 ∧ Nat.gcd (1 + (u : ZMod (2 ^ 5))).val 32 ≤ upperCoverCount K := by
  have : NeZero (2 ^ 3) := ⟨by decide⟩
  have : Fact (1 < 2 ^ 3) := ⟨by decide⟩
  let G := SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u hu
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  have : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  let φ := SplitMetacyclicGroup.action (2 ^ 5) (2 ^ 3) u hu
  let K₀ : Subgroup G := (subgpB 2 3 2).map SemidirectProduct.inr
  have hK₀_card : Nat.card K₀ = 4 := by
    have hinj : Function.Injective
        (SemidirectProduct.inr : Multiplicative (ZMod (2 ^ 3)) →* G) :=
      SemidirectProduct.inr_injective
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ hinj).symm.toEquiv,
      natCard_subgpB Nat.prime_two (by decide)]
    norm_num
  let makeCrossed : ZMod (2 ^ 5) → SemidirectCrossedHom φ ⊤ := fun z ↦
    { toFun := fun y ↦ Multiplicative.ofAdd
        ((∑ ν ∈ Finset.range (Multiplicative.toAdd y.1).val, (u : ZMod (2 ^ 5)) ^ ν) * z)
      map_mul' := fun y₁ y₂ ↦ by
        apply Multiplicative.toAdd.injective
        simp only [Subgroup.coe_mul, toAdd_mul, toAdd_ofAdd, ZMod.val_add]
        have hact : Multiplicative.toAdd (φ y₁.1 (Multiplicative.ofAdd
            ((∑ ν ∈ Finset.range (Multiplicative.toAdd y₂.1).val,
              (u : ZMod (2 ^ 5)) ^ ν) * z))) =
            (u : ZMod (2 ^ 5)) ^ (Multiplicative.toAdd y₁.1).val *
              ((∑ ν ∈ Finset.range (Multiplicative.toAdd y₂.1).val,
                (u : ZMod (2 ^ 5)) ^ ν) * z) := by
          have hy₁ : y₁.1 = Multiplicative.ofAdd (Multiplicative.toAdd y₁.1) :=
            (ofAdd_toAdd y₁.1).symm
          conv_lhs => rw [hy₁]
          rw [SplitMetacyclicGroup.action_ofAdd, toAdd_ofAdd]
          have hpow_u : ((u ^ (ZMod.cast (Multiplicative.toAdd y₁.1) : ℤ) :
              (ZMod (2 ^ 5))ˣ) : ZMod (2 ^ 5)) =
              (u : ZMod (2 ^ 5)) ^ (Multiplicative.toAdd y₁.1).val := by
            rw [ZMod.cast_eq_val, zpow_natCast, Units.val_pow_eq_pow_val]
          rw [hpow_u]
        rw [hact]
        have hmod := geomSum_zmod_pow_mod_eight hu (z := z) (by rw [hsum, zero_mul])
          ((Multiplicative.toAdd y₁.1).val + (Multiplicative.toAdd y₂.1).val)
        rw [← hmod, Finset.sum_range_add, add_mul]
        congr 1
        rw [← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [pow_add] }
  have hker_card : Nat.card {w : ZMod (2 ^ 5) // (1 + (u : ZMod (2 ^ 5))) * w = 0} =
      Nat.gcd (1 + (u : ZMod (2 ^ 5))).val 32 :=
    card_zmod_mul_ker_eq_gcd (N := 2 ^ 5) (1 + (u : ZMod (2 ^ 5)))
  refine ⟨K₀, hK₀_card, ?_⟩
  rw [← hker_card, upperCoverCount_def, ← Nat.card_coe_set_eq]
  let f : {w : ZMod (2 ^ 5) // (1 + (u : ZMod (2 ^ 5))) * w = 0} →
      {M : Subgroup G | K₀ ⋖ M} := fun w ↦
    ⟨(makeCrossed w.1).toSubgroup, by
      have hK₀_le : K₀ ≤ (makeCrossed w.1).toSubgroup := by
        rw [Subgroup.map_le_iff_le_comap]
        change Subgroup.zpowers (Multiplicative.ofAdd ((2 ^ (3 - 2) : ℕ) : ZMod (2 ^ 3))) ≤ _
        rw [show 3 - 2 = 1 by decide, pow_one, Nat.cast_ofNat, Subgroup.zpowers_le,
          Subgroup.mem_comap]
        refine ⟨⟨Multiplicative.ofAdd (2 : ZMod (2 ^ 3)), Subgroup.mem_top _⟩, ?_⟩
        ext
        · dsimp only [makeCrossed]
          have h2val : (Multiplicative.toAdd
              (Multiplicative.ofAdd (2 : ZMod (2 ^ 3)))).val = 2 := by decide
          rw [h2val, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, w.2,
            ofAdd_zero]
          rfl
        · rfl
      have hM_card : Nat.card (makeCrossed w.1).toSubgroup = 8 := by
        have hstr := (makeCrossed w.1).toSubgroup_mem_stratum
        rw [natCard_eq_mul_of_mem_semidirectSubgroupStratum hstr, Nat.card_unique, one_mul,
          Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod]
        norm_num
      refine (subgroup_covBy_iff_natCard_eq_mul Nat.prime_two
        (isPGroup_splitMetacyclic_253 hu) hK₀_le).mpr ?_
      rw [hM_card, hK₀_card]⟩
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hw
    have hsub : (makeCrossed w₁.1).toSubgroup = (makeCrossed w₂.1).toSubgroup :=
      congrArg Subtype.val hw
    have hmem : (⟨Multiplicative.ofAdd w₁.1, Multiplicative.ofAdd (1 : ZMod (2 ^ 3))⟩ : G) ∈
        (makeCrossed w₁.1).toSubgroup := by
      refine ⟨⟨Multiplicative.ofAdd (1 : ZMod (2 ^ 3)), Subgroup.mem_top _⟩, ?_⟩
      ext
      · simp [makeCrossed, ZMod.val_one]
      · rfl
    rw [hsub] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hy_r : y = ⟨Multiplicative.ofAdd (1 : ZMod (2 ^ 3)), Subgroup.mem_top _⟩ := by
      apply Subtype.ext
      exact congrArg SemidirectProduct.right hy.symm
    rw [hy_r] at hy
    have hl := congrArg (fun g : G ↦ Multiplicative.toAdd g.left) hy
    simp only [makeCrossed, toAdd_ofAdd, ZMod.val_one, Finset.range_one, Finset.sum_singleton,
      pow_zero, one_mul] at hl
    exact Subtype.ext hl
  exact Nat.card_le_card_of_injective f hf_inj

/-! ### 3. Pairwise Lattice Non-Isomorphism for $k \in \{7, 15, 31\}$ -/

/-- **Remark 3.11 & Corollary 3.12** (`arXiv:2512.24546`, Section 3): the canonical
semidirect-product models of $G(2, 5, 3, k)$ for distinct $k_1, k_2 \in \{7, 15, 31\}$ have
non-isomorphic subgroup lattices, separated by the maximum upper-cover count of subgroups of order
$4$. -/
theorem splitMetacyclicGroup_253_not_subgroupLatticeIso {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ ({7, 15, 31} : Finset ℤ)) (hk₂ : k₂ ∈ ({7, 15, 31} : Finset ℤ))
    (hne : k₁ ≠ k₂) :
    let hc₁ : (k₁ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by fin_cases hk₁ <;> decide
    let hc₂ : (k₂ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by fin_cases hk₂ <;> decide
    let u₁ := splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₁
    let u₂ := splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₂
    let hu₁ := splitPresentationUnit_pow Nat.prime_two (by decide : 1 ≤ 3) hc₁
    let hu₂ := splitPresentationUnit_pow Nat.prime_two (by decide : 1 ≤ 3) hc₂
    IsEmpty (Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁) ≃o
      Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂)) := by
  intro hc₁ hc₂ u₁ u₂ hu₁ hu₂
  have : Finite (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁) :=
    Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  have : Finite (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂) :=
    Nat.finite_of_card_ne_zero (by rw [SplitMetacyclicGroup.nat_card]; decide)
  refine ⟨fun Φ ↦ ?_⟩
  have h7_le : ∀ {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁)},
      k₁ = 7 → Nat.card K = 4 → upperCoverCount K ≤ 12 := by
    intro K hk7 hK
    have hu_val : (u₁ : ZMod (2 ^ 5)) = (7 : ZMod (2 ^ 5)) := by
      subst hk7; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₁
    have hle := upperCoverCount_le_of_stratum_253
      (by decide : (7 : ℤ) ∈ ({7, 15, 31} : Finset ℤ)) hu₁ hu_val K hK
    have hgcd : Nat.gcd (1 + (u₁ : ZMod (2 ^ 5))).val 32 = 8 := by
      rw [hu_val]; decide
    rw [hgcd] at hle
    exact le_trans hle (by decide)
  have h15_le : ∀ {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁)},
      k₁ = 15 → Nat.card K = 4 → upperCoverCount K ≤ 20 := by
    intro K hk15 hK
    have hu_val : (u₁ : ZMod (2 ^ 5)) = (15 : ZMod (2 ^ 5)) := by
      subst hk15; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₁
    have hle := upperCoverCount_le_of_stratum_253
      (by decide : (15 : ℤ) ∈ ({7, 15, 31} : Finset ℤ)) hu₁ hu_val K hK
    have hgcd : Nat.gcd (1 + (u₁ : ZMod (2 ^ 5))).val 32 = 16 := by
      rw [hu_val]; decide
    rw [hgcd] at hle
    exact le_trans hle (by decide)
  have h15_ge : k₂ = 15 → ∃ K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂),
      Nat.card K = 4 ∧ 16 ≤ upperCoverCount K := by
    intro hk15
    have hu_val : (u₂ : ZMod (2 ^ 5)) = (15 : ZMod (2 ^ 5)) := by
      subst hk15; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₂
    have hsum : ∑ ν ∈ Finset.range 8, (u₂ : ZMod (2 ^ 5)) ^ ν = 0 := by
      rw [hu_val]; decide
    obtain ⟨K, hK, hge⟩ := exists_orderFour_upperCoverCount_ge_of_normSum_zero hu₂ hsum
    have hgcd : Nat.gcd (1 + (u₂ : ZMod (2 ^ 5))).val 32 = 16 := by
      rw [hu_val]; decide
    rw [hgcd] at hge
    exact ⟨K, hK, hge⟩
  have h31_ge : k₂ = 31 → ∃ K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂),
      Nat.card K = 4 ∧ 32 ≤ upperCoverCount K := by
    intro hk31
    have hu_val : (u₂ : ZMod (2 ^ 5)) = (31 : ZMod (2 ^ 5)) := by
      subst hk31; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₂
    have hsum : ∑ ν ∈ Finset.range 8, (u₂ : ZMod (2 ^ 5)) ^ ν = 0 := by
      rw [hu_val]; decide
    obtain ⟨K, hK, hge⟩ := exists_orderFour_upperCoverCount_ge_of_normSum_zero hu₂ hsum
    have hgcd : Nat.gcd (1 + (u₂ : ZMod (2 ^ 5))).val 32 = 32 := by
      rw [hu_val]; decide
    rw [hgcd] at hge
    exact ⟨K, hK, hge⟩
  have h7_le' : ∀ {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂)},
      k₂ = 7 → Nat.card K = 4 → upperCoverCount K ≤ 12 := by
    intro K hk7 hK
    have hu_val : (u₂ : ZMod (2 ^ 5)) = (7 : ZMod (2 ^ 5)) := by
      subst hk7; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₂
    have hle := upperCoverCount_le_of_stratum_253
      (by decide : (7 : ℤ) ∈ ({7, 15, 31} : Finset ℤ)) hu₂ hu_val K hK
    have hgcd : Nat.gcd (1 + (u₂ : ZMod (2 ^ 5))).val 32 = 8 := by
      rw [hu_val]; decide
    rw [hgcd] at hle
    exact le_trans hle (by decide)
  have h15_le' : ∀ {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂)},
      k₂ = 15 → Nat.card K = 4 → upperCoverCount K ≤ 20 := by
    intro K hk15 hK
    have hu_val : (u₂ : ZMod (2 ^ 5)) = (15 : ZMod (2 ^ 5)) := by
      subst hk15; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₂
    have hle := upperCoverCount_le_of_stratum_253
      (by decide : (15 : ℤ) ∈ ({7, 15, 31} : Finset ℤ)) hu₂ hu_val K hK
    have hgcd : Nat.gcd (1 + (u₂ : ZMod (2 ^ 5))).val 32 = 16 := by
      rw [hu_val]; decide
    rw [hgcd] at hle
    exact le_trans hle (by decide)
  have h15_ge' : k₁ = 15 → ∃ K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁),
      Nat.card K = 4 ∧ 16 ≤ upperCoverCount K := by
    intro hk15
    have hu_val : (u₁ : ZMod (2 ^ 5)) = (15 : ZMod (2 ^ 5)) := by
      subst hk15; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₁
    have hsum : ∑ ν ∈ Finset.range 8, (u₁ : ZMod (2 ^ 5)) ^ ν = 0 := by
      rw [hu_val]; decide
    obtain ⟨K, hK, hge⟩ := exists_orderFour_upperCoverCount_ge_of_normSum_zero hu₁ hsum
    have hgcd : Nat.gcd (1 + (u₁ : ZMod (2 ^ 5))).val 32 = 16 := by
      rw [hu_val]; decide
    rw [hgcd] at hge
    exact ⟨K, hK, hge⟩
  have h31_ge' : k₁ = 31 → ∃ K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁),
      Nat.card K = 4 ∧ 32 ≤ upperCoverCount K := by
    intro hk31
    have hu_val : (u₁ : ZMod (2 ^ 5)) = (31 : ZMod (2 ^ 5)) := by
      subst hk31; exact val_splitPresentationUnit Nat.prime_two (by decide : 1 ≤ 3) hc₁
    have hsum : ∑ ν ∈ Finset.range 8, (u₁ : ZMod (2 ^ 5)) ^ ν = 0 := by
      rw [hu_val]; decide
    obtain ⟨K, hK, hge⟩ := exists_orderFour_upperCoverCount_ge_of_normSum_zero hu₁ hsum
    have hgcd : Nat.gcd (1 + (u₁ : ZMod (2 ^ 5))).val 32 = 32 := by
      rw [hu_val]; decide
    rw [hgcd] at hge
    exact ⟨K, hK, hge⟩
  have transfer_right : ∀ {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₂ hu₂)},
      Nat.card K = 4 →
      Nat.card (Φ.symm K) = 4 ∧ upperCoverCount (Φ.symm K) = upperCoverCount K := by
    intro K hK
    have hcard : Nat.card (Φ.symm K) = 4 := by
      rw [natCard_map_eq_of_subgroupLatticeIso Nat.prime_two
        (isPGroup_splitMetacyclic_253 hu₂) (isPGroup_splitMetacyclic_253 hu₁) Φ.symm K, hK]
    exact ⟨hcard, upperCoverCount_map_eq Φ.symm K⟩
  have transfer_left : ∀ {K : Subgroup (SplitMetacyclicGroup (2 ^ 5) (2 ^ 3) u₁ hu₁)},
      Nat.card K = 4 →
      Nat.card (Φ K) = 4 ∧ upperCoverCount (Φ K) = upperCoverCount K := by
    intro K hK
    have hcard : Nat.card (Φ K) = 4 := by
      rw [natCard_map_eq_of_subgroupLatticeIso Nat.prime_two
        (isPGroup_splitMetacyclic_253 hu₁) (isPGroup_splitMetacyclic_253 hu₂) Φ K, hK]
    exact ⟨hcard, upperCoverCount_map_eq Φ K⟩
  fin_cases hk₁ <;> fin_cases hk₂
  · exact absurd rfl hne
  · obtain ⟨K, hK, hge⟩ := h15_ge rfl
    obtain ⟨hcard, huc⟩ := transfer_right hK
    have hle := h7_le rfl hcard
    omega
  · obtain ⟨K, hK, hge⟩ := h31_ge rfl
    obtain ⟨hcard, huc⟩ := transfer_right hK
    have hle := h7_le rfl hcard
    omega
  · obtain ⟨K, hK, hge⟩ := h15_ge' rfl
    obtain ⟨hcard, huc⟩ := transfer_left hK
    have hle := h7_le' rfl hcard
    omega
  · exact absurd rfl hne
  · obtain ⟨K, hK, hge⟩ := h31_ge rfl
    obtain ⟨hcard, huc⟩ := transfer_right hK
    have hle := h15_le rfl hcard
    omega
  · obtain ⟨K, hK, hge⟩ := h31_ge' rfl
    obtain ⟨hcard, huc⟩ := transfer_left hK
    have hle := h7_le' rfl hcard
    omega
  · obtain ⟨K, hK, hge⟩ := h31_ge' rfl
    obtain ⟨hcard, huc⟩ := transfer_left hK
    have hle := h15_le' rfl hcard
    omega
  · exact absurd rfl hne

end Papers.arxiv_2512_24546
