module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.BlockRepresentation

/-!
# Splitting, Lifting, and Block-Count Upper Bounds

This module formalizes Sections 4.2 and 4.3 of Chandran, Gajjala, and Meel (`arXiv:2506.07268`):

1. **Splitting lemma (Lemma 4.2, )**: `Papers.arxiv_2506_07268.alpha_add_le`,
   showing $\alpha(m + k) \le \alpha(m) + \alpha(k + 1)$ for $m \ge 1$ by taking disjoint ground
   copies of optimal ideals so that their generated ideals intersect solely in $\{\emptyset\}$,
   together with `Papers.arxiv_2506_07268.not_alpha_add_le_at_zero` proving sharpness of
   $1 \le m$ under 0-based $\mathbb{N}$ (the source paper uses $\mathbb{N} = \{1, 2, \dots\}$, as
   indicated by $\mathbb{N} \cup \{0\}$ in Observations 3.3 and 3.4).
2. **Lifting lemma (Lemma 4.3, )**: `Papers.arxiv_2506_07268.alpha_two_pow_mul_le`,
   showing $\alpha(2^t \cdot k) \le \alpha(k)$ by adjoining $t$ fresh elements to every generator
   set.
3. **Simple block-count upper bound (Lemma 4.4, )**:
   `Papers.arxiv_2506_07268.alpha_le_blockCount_add_one`, showing $\alpha(k) \le bl(k) + 1$
   for every $k \in \mathbb{N}$, together with the binary-length bound
   `blockCount_le_half_log_add_one`.

## Main declarations

- `Papers.arxiv_2506_07268.exists_optimal_family`: Realization of any $k \in \mathbb{N}$ as
  $|\mathbf{ID}(\mathcal{S})|$ for a family $\mathcal{S}$ of size $\alpha(k)$.
- `Papers.arxiv_2506_07268.alpha_add_le`: Splitting lemma (Lemma 4.2, ,
  $\alpha(m + k) \le \alpha(m) + \alpha(k + 1)$ for $m \ge 1$).
- `Papers.arxiv_2506_07268.not_alpha_add_le_at_zero`: Sharpness of $1 \le m$ in `alpha_add_le`
  under 0-based $\mathbb{N}$ at $m = 0, k = 3$.
- `Papers.arxiv_2506_07268.alpha_two_pow_mul_le`: Lifting lemma (Lemma 4.3, ,
  $\alpha(2^t \cdot k) \le \alpha(k)$).
- `Papers.arxiv_2506_07268.alpha_le_blockCount_add_one`: Simple upper bound (Lemma 4.4,
  , $\alpha(k) \le bl(k) + 1$).
- `Papers.arxiv_2506_07268.blockCount_le_half_log_add_one`: Block count bound
  $bl(k) \le \lfloor \log_2 k \rfloor / 2 + 1$ for $k \ge 1$.

## Source correspondence

- Section 4.2, Lemma 4.2: `alpha_add_le`, `not_alpha_add_le_at_zero`.
- Section 4.2, Lemma 4.3: `alpha_two_pow_mul_le`.
- Section 4.3, Lemma 4.4: `alpha_two_pow_sub_one_mul_two_pow_le`,
  `alpha_le_blockCount_add_one`, `blockCount_le_half_log_add_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

/-! ### Helper Properties of $\alpha(k)$ -/

section Helpers

/-- Helper: every $k \in \mathbb{N}$ is realized as `(idealGen 𝒮).card` for some finite family
`𝒮 : Finset (Finset ℕ)` with `𝒮.card = alpha k`. -/
lemma exists_optimal_family (k : ℕ) :
    ∃ 𝒮 : Finset (Finset ℕ), (idealGen 𝒮).card = k ∧ 𝒮.card = alpha k := by
  have hne : {m : ℕ | ∃ 𝒮 : Finset (Finset ℕ), (idealGen 𝒮).card = k ∧ 𝒮.card = m}.Nonempty := by
    cases k with
    | zero => exact ⟨0, ∅, by simp, by simp⟩
    | succ m =>
      let 𝒮 : Finset (Finset ℕ) :=
        insert ∅ ((Finset.range m).image fun i ↦ ({i} : Finset ℕ))
      refine ⟨𝒮.card, 𝒮, ?_, rfl⟩
      have hideal : idealGen 𝒮 = 𝒮 := by
        ext T
        simp only [mem_idealGen_iff, 𝒮, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨S, rfl | ⟨i, hi, rfl⟩, hTS⟩
          · exact Or.inl (Finset.subset_empty.mp hTS)
          · rcases Finset.subset_singleton_iff.mp hTS with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨i, hi, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨∅, Or.inl rfl, Finset.Subset.refl _⟩
          · exact ⟨{i}, Or.inr ⟨i, hi, rfl⟩, Finset.Subset.refl _⟩
      rw [hideal]
      have hnotmem : (∅ : Finset ℕ) ∉ (Finset.range m).image (fun i ↦ ({i} : Finset ℕ)) := by
        simp
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Finset.singleton_injective hab
  obtain ⟨𝒮, hk, hcard⟩ := Nat.sInf_mem hne
  exact ⟨𝒮, hk, hcard⟩

end Helpers

/-! ### Splitting Lemma and Lifting Lemma -/

section SplittingAndLifting

/-- **Splitting Lemma**: For all $m \ge 1$ and $k \in \mathbb{N}$,
$\alpha(m + k) \le \alpha(m) + \alpha(k + 1)$. -/
theorem alpha_add_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : alpha (m + k) ≤ alpha m + alpha (k + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [add_comm 1 m']
  obtain ⟨𝒮, h𝒮_id, h𝒮_card⟩ := exists_optimal_family (m' + 1)
  obtain ⟨𝒯, h𝒯_id, h𝒯_card⟩ := exists_optimal_family (k + 1)
  let inlEmb : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩
  let 𝒮L : Finset (Finset (ℕ ⊕ ℕ)) := 𝒮.image (fun S ↦ S.map inlEmb)
  let 𝒯R : Finset (Finset (ℕ ⊕ ℕ)) := 𝒯.image (fun T ↦ T.map inrEmb)
  have h𝒮L_id : (idealGen 𝒮L).card = m' + 1 := by
    rw [← h𝒮_id]
    refine Finset.card_bij (fun (A : Finset (ℕ ⊕ ℕ)) _ ↦ A.preimage Sum.inl
        (Set.injOn_of_injective Sum.inl_injective)) ?_ ?_ ?_
    · intro A hA
      rw [mem_idealGen_iff] at hA ⊢
      rcases hA with ⟨SL, hSL, hASL⟩
      rcases Finset.mem_image.mp hSL with ⟨S, hS, rfl⟩
      refine ⟨S, hS, fun x hx ↦ ?_⟩
      rw [Finset.mem_preimage] at hx
      have hmem := hASL hx
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      exact Sum.inl.inj hyx ▸ hy
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [mem_idealGen_iff] at hA₁ hA₂
      rcases hA₁ with ⟨SL₁, hSL₁, hASL₁⟩
      rcases hA₂ with ⟨SL₂, hSL₂, hASL₂⟩
      rcases Finset.mem_image.mp hSL₁ with ⟨S₁, _, rfl⟩
      rcases Finset.mem_image.mp hSL₂ with ⟨S₂, _, rfl⟩
      ext z
      cases z with
      | inr y =>
        have h1 : Sum.inr y ∉ A₁ := fun h ↦ by
          rcases Finset.mem_map.mp (hASL₁ h) with ⟨_, _, hcon⟩
          cases hcon
        have h2 : Sum.inr y ∉ A₂ := fun h ↦ by
          rcases Finset.mem_map.mp (hASL₂ h) with ⟨_, _, hcon⟩
          cases hcon
        simp [h1, h2]
      | inl x =>
        have hiff : x ∈ A₁.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) ↔
            x ∈ A₂.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) := by
          rw [heq]
        simpa using hiff
    · intro B hB
      rw [mem_idealGen_iff] at hB
      rcases hB with ⟨S, hS, hBS⟩
      refine ⟨B.map inlEmb, ?_, ?_⟩
      · rw [mem_idealGen_iff]
        exact ⟨S.map inlEmb, Finset.mem_image_of_mem _ hS, Finset.map_subset_map.mpr hBS⟩
      · ext x
        simp [inlEmb]
  have h𝒯R_id : (idealGen 𝒯R).card = k + 1 := by
    rw [← h𝒯_id]
    refine Finset.card_bij (fun (A : Finset (ℕ ⊕ ℕ)) _ ↦ A.preimage Sum.inr
        (Set.injOn_of_injective Sum.inr_injective)) ?_ ?_ ?_
    · intro A hA
      rw [mem_idealGen_iff] at hA ⊢
      rcases hA with ⟨TR, hTR, hATR⟩
      rcases Finset.mem_image.mp hTR with ⟨T, hT, rfl⟩
      refine ⟨T, hT, fun x hx ↦ ?_⟩
      rw [Finset.mem_preimage] at hx
      have hmem := hATR hx
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      exact Sum.inr.inj hyx ▸ hy
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [mem_idealGen_iff] at hA₁ hA₂
      rcases hA₁ with ⟨TR₁, hTR₁, hATR₁⟩
      rcases hA₂ with ⟨TR₂, hTR₂, hATR₂⟩
      rcases Finset.mem_image.mp hTR₁ with ⟨T₁, _, rfl⟩
      rcases Finset.mem_image.mp hTR₂ with ⟨T₂, _, rfl⟩
      ext z
      cases z with
      | inl x =>
        have h1 : Sum.inl x ∉ A₁ := fun h ↦ by
          rcases Finset.mem_map.mp (hATR₁ h) with ⟨_, _, hcon⟩
          cases hcon
        have h2 : Sum.inl x ∉ A₂ := fun h ↦ by
          rcases Finset.mem_map.mp (hATR₂ h) with ⟨_, _, hcon⟩
          cases hcon
        simp [h1, h2]
      | inr y =>
        have hiff : y ∈ A₁.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) ↔
            y ∈ A₂.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) := by
          rw [heq]
        simpa using hiff
    · intro B hB
      rw [mem_idealGen_iff] at hB
      rcases hB with ⟨T, hT, hBT⟩
      refine ⟨B.map inrEmb, ?_, ?_⟩
      · rw [mem_idealGen_iff]
        exact ⟨T.map inrEmb, Finset.mem_image_of_mem _ hT, Finset.map_subset_map.mpr hBT⟩
      · ext x
        simp [inrEmb]
  have hinter : idealGen 𝒮L ∩ idealGen 𝒯R = {∅} := by
    ext A
    simp only [Finset.mem_inter, mem_idealGen_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨SL, hSL, hASL⟩, ⟨TR, hTR, hATR⟩⟩
      rcases Finset.mem_image.mp hSL with ⟨S, _, rfl⟩
      rcases Finset.mem_image.mp hTR with ⟨T, _, rfl⟩
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      cases z with
      | inl x =>
        rcases Finset.mem_map.mp (hATR hz) with ⟨_, _, hcon⟩
        cases hcon
      | inr y =>
        rcases Finset.mem_map.mp (hASL hz) with ⟨_, _, hcon⟩
        cases hcon
    · rintro rfl
      have h𝒮_ne : 𝒮.Nonempty := by
        rw [← Finset.card_pos]
        by_contra h0
        have hemp : 𝒮 = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hemp] at h𝒮_id
      have h𝒯_ne : 𝒯.Nonempty := by
        rw [← Finset.card_pos]
        by_contra h0
        have hemp : 𝒯 = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [hemp] at h𝒯_id
      rcases h𝒮_ne with ⟨S, hS⟩
      rcases h𝒯_ne with ⟨T, hT⟩
      exact ⟨⟨S.map inlEmb, Finset.mem_image_of_mem _ hS, Finset.empty_subset _⟩,
        ⟨T.map inrEmb, Finset.mem_image_of_mem _ hT, Finset.empty_subset _⟩⟩
  have hunion_card : (idealGen (𝒮L ∪ 𝒯R)).card = (m' + 1) + k := by
    have hcard_eq := Finset.card_union_add_card_inter (idealGen 𝒮L) (idealGen 𝒯R)
    rw [← idealGen_union, hinter, Finset.card_singleton, h𝒮L_id, h𝒯R_id] at hcard_eq
    omega
  calc alpha ((m' + 1) + k) = alpha (idealGen (𝒮L ∪ 𝒯R)).card := by rw [hunion_card]
    _ ≤ (𝒮L ∪ 𝒯R).card := alpha_le_of_family (𝒮L ∪ 𝒯R)
    _ ≤ 𝒮L.card + 𝒯R.card := Finset.card_union_le _ _
    _ ≤ 𝒮.card + 𝒯.card :=
        Nat.add_le_add (Finset.card_image_le (s := 𝒮)) (Finset.card_image_le (s := 𝒯))
    _ = alpha (m' + 1) + alpha (k + 1) := by rw [h𝒮_card, h𝒯_card]

/-- Sharpness of `1 ≤ m` in `alpha_add_le` under 0-based `ℕ`: at `m = 0, k = 3`,
`alpha (0 + 3) = alpha 3 = 2 > 1 = alpha 0 + alpha (3 + 1)`. -/
theorem not_alpha_add_le_at_zero :
    ¬ ∀ m k : ℕ, alpha (m + k) ≤ alpha m + alpha (k + 1) := by
  intro hall
  have h03 := hall 0 3
  have halpha4 : alpha 4 ≤ 1 := by
    have hfam := alpha_le_of_family ({Finset.range 2} : Finset (Finset ℕ))
    have hcard : (idealGen ({Finset.range 2} : Finset (Finset ℕ))).card = 4 := by
      rw [idealGen_singleton, Finset.card_powerset, Finset.card_range]
      norm_num
    rw [hcard] at hfam
    simpa using hfam
  have halpha3 : 2 ≤ alpha 3 := by
    obtain ⟨𝒮, hid, hcard⟩ := exists_optimal_family 3
    by_contra hlt
    have hle1 : 𝒮.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hemp : 𝒮 = ∅ := Finset.card_eq_zero.mp h0
      simp [hemp] at hid
    · obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp h1
      rw [idealGen_singleton, Finset.card_powerset] at hid
      have hc : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card := by omega
      rcases hc with hc0 | hc1 | hc2
      · simp [hc0] at hid
      · simp [hc1] at hid
      · have h4 : 4 ≤ 2 ^ S.card := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hc2
        omega
  simp only [zero_add, Nat.reduceAdd, alpha_zero] at h03
  omega

/-- **Lifting Lemma**: For every $t, k \in \mathbb{N}$,
$\alpha(2^t \cdot k) \le \alpha(k)$. -/
theorem alpha_two_pow_mul_le (t k : ℕ) : alpha (2 ^ t * k) ≤ alpha k := by
  cases k with
  | zero => simp
  | succ m =>
    obtain ⟨𝒮, h𝒮_id, h𝒮_card⟩ := exists_optimal_family (m + 1)
    let inlEmb : ℕ ↪ ℕ ⊕ Fin t := ⟨Sum.inl, Sum.inl_injective⟩
    let inrEmb : Fin t ↪ ℕ ⊕ Fin t := ⟨Sum.inr, Sum.inr_injective⟩
    let X : Finset (ℕ ⊕ Fin t) := Finset.univ.map inrEmb
    let 𝒮' : Finset (Finset (ℕ ⊕ Fin t)) := 𝒮.image (fun S ↦ S.map inlEmb ∪ X)
    have hbij : (idealGen 𝒮').card =
        ((idealGen 𝒮) ×ˢ (Finset.univ : Finset (Finset (Fin t)))).card := by
      refine Finset.card_bij
        (fun (U : Finset (ℕ ⊕ Fin t)) _ ↦
          (U.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective),
           U.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective))) ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        rw [mem_idealGen_iff] at hU ⊢
        rcases hU with ⟨S', hS', hUS'⟩
        rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
        refine ⟨S, hS, fun x hx ↦ ?_⟩
        rw [Finset.mem_preimage] at hx
        rcases Finset.mem_union.mp (hUS' hx) with hmap | hX
        · rcases Finset.mem_map.mp hmap with ⟨y, hy, hyx⟩
          exact Sum.inl.inj hyx ▸ hy
        · rcases Finset.mem_map.mp hX with ⟨_, _, hcon⟩
          cases hcon
      · intro U₁ _ U₂ _ heq
        have h1 : U₁.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) =
            U₂.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) :=
          (Prod.ext_iff.mp heq).1
        have h2 : U₁.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) =
            U₂.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) :=
          (Prod.ext_iff.mp heq).2
        ext z
        cases z with
        | inl x =>
          have hiff : x ∈ U₁.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) ↔
              x ∈ U₂.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective) := by rw [h1]
          simpa using hiff
        | inr y =>
          have hiff : y ∈ U₁.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) ↔
              y ∈ U₂.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective) := by rw [h2]
          simpa using hiff
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hA, _⟩
        rw [mem_idealGen_iff] at hA
        rcases hA with ⟨S, hS, hAS⟩
        refine ⟨p.1.map inlEmb ∪ p.2.map inrEmb, ?_, ?_⟩
        · rw [mem_idealGen_iff]
          refine ⟨S.map inlEmb ∪ X, Finset.mem_image_of_mem _ hS, ?_⟩
          refine Finset.union_subset_union (Finset.map_subset_map.mpr hAS) ?_
          exact Finset.map_subset_map.mpr (Finset.subset_univ _)
        · ext <;> simp [inlEmb, inrEmb]
    have hcard_id' : (idealGen 𝒮').card = 2 ^ t * (m + 1) := by
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
        h𝒮_id, mul_comm]
    calc alpha (2 ^ t * (m + 1)) = alpha (idealGen 𝒮').card := by rw [hcard_id']
      _ ≤ 𝒮'.card := alpha_le_of_family 𝒮'
      _ ≤ 𝒮.card := Finset.card_image_le (s := 𝒮)
      _ = alpha (m + 1) := h𝒮_card

end SplittingAndLifting

/-! ### Simple Upper Bound Based on Block Count -/

section SimpleUpperBound

/-- Base case of Lemma 4.4: any single-block number
$k = \mathbf{1}_{q_1} \mathbf{0}_{l_1} = (2^{q_1} - 1) \cdot 2^{l_1}$ with $q_1 \ge 1$ satisfies
$\alpha((2^{q_1} - 1) \cdot 2^{l_1}) \le 2$. -/
theorem alpha_two_pow_sub_one_mul_two_pow_le {q₁ l₁ : ℕ} (hq₁ : 1 ≤ q₁) :
    alpha ((2 ^ q₁ - 1) * 2 ^ l₁) ≤ 2 := by
  let inlEmb : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩
  let S₁ : Finset (ℕ ⊕ ℕ) := (Finset.range (q₁ + l₁ - 1)).map inlEmb
  let S₂ : Finset (ℕ ⊕ ℕ) :=
    (Finset.range l₁).map inlEmb ∪ (Finset.range (q₁ - 1)).map inrEmb
  let 𝒮 : Finset (Finset (ℕ ⊕ ℕ)) := {S₁, S₂}
  have hinter_sets : S₁ ∩ S₂ = (Finset.range l₁).map inlEmb := by
    ext z
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_union, Finset.mem_map, Finset.mem_range,
      inlEmb, inrEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩ | ⟨b, _, hcon⟩⟩
      · exact ⟨b, hb, hba⟩
      · cases hcon
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, by omega, rfl⟩, Or.inl ⟨a, ha, rfl⟩⟩
  have hcard_S₁ : S₁.card = q₁ + l₁ - 1 := by simp [S₁]
  have hcard_S₂ : S₂.card = q₁ + l₁ - 1 := by
    have hdisj : Disjoint ((Finset.range l₁).map inlEmb) ((Finset.range (q₁ - 1)).map inrEmb) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_map.mp hz₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨_, _, hcon⟩
      cases hcon
    rw [Finset.card_union_of_disjoint hdisj]
    simp only [Finset.card_map, Finset.card_range]
    omega
  have hcard_inter : (S₁ ∩ S₂).card = l₁ := by simp [hinter_sets]
  have hinter_pow : S₁.powerset ∩ S₂.powerset = (S₁ ∩ S₂).powerset := by
    ext T
    simp
  have hideal : idealGen 𝒮 = S₁.powerset ∪ S₂.powerset := by
    ext T
    simp only [𝒮, mem_idealGen_iff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_powerset]
    aesop
  have hcard_ideal : (idealGen 𝒮).card = (2 ^ q₁ - 1) * 2 ^ l₁ := by
    have hsum := Finset.card_union_add_card_inter S₁.powerset S₂.powerset
    rw [← hideal, hinter_pow, Finset.card_powerset, Finset.card_powerset, Finset.card_powerset,
      hcard_S₁, hcard_S₂, hcard_inter] at hsum
    have hpow_split : 2 ^ (q₁ + l₁ - 1) + 2 ^ (q₁ + l₁ - 1) = 2 ^ (q₁ + l₁) := by
      have hexp : q₁ + l₁ = (q₁ + l₁ - 1) + 1 := by omega
      conv_rhs => rw [hexp, pow_succ]
      ring
    have hpow_mul : 2 ^ (q₁ + l₁) = (2 ^ q₁ - 1) * 2 ^ l₁ + 2 ^ l₁ := by
      have h1 : 1 ≤ 2 ^ q₁ := Nat.one_le_two_pow
      rw [pow_add, Nat.sub_mul, one_mul]
      have hle : 2 ^ l₁ ≤ 2 ^ q₁ * 2 ^ l₁ := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q₁)
      omega
    omega
  calc alpha ((2 ^ q₁ - 1) * 2 ^ l₁) = alpha (idealGen 𝒮).card := by rw [hcard_ideal]
    _ ≤ 𝒮.card := alpha_le_of_family 𝒮
    _ ≤ 2 := Finset.card_insert_le _ _

/-- **Simple Upper Bound Based on Block Count**: For every
$k \in \mathbb{N}$, $\alpha(k) \le bl(k) + 1$. -/
theorem alpha_le_blockCount_add_one (k : ℕ) : alpha k ≤ blockCount k + 1 := by
  cases k with
  | zero => simp
  | succ m =>
    obtain ⟨rs, hrs, heval⟩ := exists_validBlockRepr (Nat.succ_pos m)
    obtain ⟨_, hbl⟩ := blockCount_evalBlockRuns hrs
    have heval' : evalBlockRuns rs = m + 1 := heval
    rw [← heval', hbl]
    clear heval heval' hbl m
    induction rs with
    | nil => simp at hrs
    | cons r rs ih =>
      cases rs with
      | nil =>
        simp only [isValidBlockRepr_singleton] at hrs
        simp only [evalBlockRuns_cons, evalBlockRuns_nil, zero_mul, zero_add, List.length_singleton]
        exact alpha_two_pow_sub_one_mul_two_pow_le hrs
      | cons r' rs =>
        rcases hrs with ⟨hones, hzeros, htail⟩
        have hih := ih htail (blockCount_evalBlockRuns htail).1
        simp only [List.length_cons] at hih ⊢
        change alpha (evalBlockRuns (r' :: rs) * 2 ^ (r.ones + r.zeros) +
          (2 ^ r.ones - 1) * 2 ^ r.zeros) ≤ rs.length + 1 + 1 + 1
        have hfactor :
            evalBlockRuns (r' :: rs) * 2 ^ (r.ones + r.zeros) + (2 ^ r.ones - 1) * 2 ^ r.zeros =
              2 ^ r.zeros * (evalBlockRuns (r' :: rs) * 2 ^ r.ones + (2 ^ r.ones - 1)) := by
          rw [pow_add]
          ring
        rw [hfactor]
        calc alpha (2 ^ r.zeros * (evalBlockRuns (r' :: rs) * 2 ^ r.ones + (2 ^ r.ones - 1)))
              ≤ alpha (evalBlockRuns (r' :: rs) * 2 ^ r.ones + (2 ^ r.ones - 1)) :=
                alpha_two_pow_mul_le _ _
          _ ≤ alpha (evalBlockRuns (r' :: rs) * 2 ^ r.ones) +
                alpha ((2 ^ r.ones - 1) + 1) :=
                alpha_add_le (Nat.mul_pos (blockCount_evalBlockRuns htail).1
                  (Nat.two_pow_pos r.ones)) _
          _ = alpha (2 ^ r.ones * evalBlockRuns (r' :: rs)) + alpha (2 ^ r.ones * 1) := by
                have hsub : 2 ^ r.ones - 1 + 1 = 2 ^ r.ones * 1 := by
                  have : 1 ≤ 2 ^ r.ones := Nat.one_le_two_pow
                  omega
                rw [mul_comm (evalBlockRuns (r' :: rs)), hsub]
          _ ≤ alpha (evalBlockRuns (r' :: rs)) + alpha 1 :=
                Nat.add_le_add (alpha_two_pow_mul_le _ _) (alpha_two_pow_mul_le _ _)
          _ ≤ (rs.length + 1 + 1) + 1 := by
                rw [alpha_one]
                exact Nat.add_le_add_right hih 1

/-- Every positive integer $k \ge 1$ satisfies $bl(k) \le \lfloor \log_2 k \rfloor / 2 + 1$,
because each block after the top contributes at least two binary digits (`1` and `0`). -/
theorem blockCount_le_half_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    blockCount k ≤ Nat.log 2 k / 2 + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.lt_or_ge k 4 with hlt4 | hk4
    · rcases Nat.eq_or_lt_of_le hk with rfl | hgt1
      · simp
      · rcases Nat.eq_or_lt_of_le hgt1 with rfl | hgt2
        · change blockCount (2 * 1) ≤ Nat.log 2 (Nat.succ 1) / 2 + 1
          rw [blockCount_two_mul]
          simp
        · have hk3 : k = 3 := by omega
          subst hk3
          have h3 : (3 : ℕ) = 2 * 1 + 1 := rfl
          rw [h3, blockCount_two_mul_add_one]
          simp
    · have hlog_ge2 : 2 ≤ Nat.log 2 k := by
        rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
        norm_num
        omega
      have hlog_step1 : Nat.log 2 (k / 2) = Nat.log 2 k - 1 := Nat.log_div_base 2 k
      have hlog_step2 : Nat.log 2 (k / 4) = Nat.log 2 (k / 2) - 1 := by
        have hdiv4 : k / 4 = (k / 2) / 2 := (Nat.div_div_eq_div_mul k 2 2).symm
        rw [hdiv4]
        exact Nat.log_div_base 2 (k / 2)
      have hlog_sub : Nat.log 2 (k / 4) + 2 = Nat.log 2 k := by omega
      have hk4_pos : 1 ≤ k / 4 := by omega
      have hk4_lt : k / 4 < k := by omega
      have hih := ih (k / 4) hk4_lt hk4_pos
      have hstep : blockCount k ≤ blockCount (k / 4) + 1 := by
        have h1 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        have h2 : k / 2 = 2 * (k / 4) + (k / 2) % 2 := by
          have := (Nat.div_add_mod (k / 2) 2).symm
          have hdiv4 : (k / 2) / 2 = k / 4 := Nat.div_div_eq_div_mul k 2 2
          omega
        have hmod1 : k % 2 = 0 ∨ k % 2 = 1 := by omega
        have hmod2 : (k / 2) % 2 = 0 ∨ (k / 2) % 2 = 1 := by omega
        rcases hmod1 with hm1 | hm1 <;> rcases hmod2 with hm2 | hm2
        · calc blockCount k = blockCount (2 * (2 * (k / 4))) := by congr 1; omega
            _ = blockCount (k / 4) := by rw [blockCount_two_mul, blockCount_two_mul]
            _ ≤ blockCount (k / 4) + 1 := Nat.le_succ _
        · calc blockCount k = blockCount (2 * (2 * (k / 4) + 1)) := by congr 1; omega
            _ = blockCount (k / 4) + if (k / 4) % 2 = 0 then 1 else 0 := by
                  rw [blockCount_two_mul, blockCount_two_mul_add_one]
            _ ≤ blockCount (k / 4) + 1 := by split_ifs <;> omega
        · calc blockCount k = blockCount (2 * (2 * (k / 4)) + 1) := by congr 1; omega
            _ = blockCount (k / 4) + if (2 * (k / 4)) % 2 = 0 then 1 else 0 := by
                  rw [blockCount_two_mul_add_one, blockCount_two_mul]
            _ ≤ blockCount (k / 4) + 1 := by split_ifs <;> omega
        · calc blockCount k = blockCount (2 * (2 * (k / 4) + 1) + 1) := by congr 1; omega
            _ = blockCount (2 * (k / 4) + 1) + if (2 * (k / 4) + 1) % 2 = 0 then 1 else 0 :=
                  blockCount_two_mul_add_one _
            _ = blockCount (k / 4) + (if (k / 4) % 2 = 0 then 1 else 0) +
                  (if (2 * (k / 4) + 1) % 2 = 0 then 1 else 0) := by
                  rw [blockCount_two_mul_add_one]
            _ ≤ blockCount (k / 4) + 1 := by
                  have hodd : ¬ (2 * (k / 4) + 1) % 2 = 0 := by omega
                  split_ifs <;> omega
      omega

end SimpleUpperBound

end Papers.arxiv_2506_07268
