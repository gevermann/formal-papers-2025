module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Bjarne Schülke, "Hypergraphs
   accumulate infinitely often", arXiv:2506.03080, https://arxiv.org/abs/2506.03080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Blowup

/-!
# Hypergraph Ladder, Zycle, and Glued Constructions (`arXiv:2506.03080` §3)

Section 3 constructions (`ladder`, `zycle`, `ladderZycle`, `gluedLadder`, `uniformGluedLadder`,
`gluedLadderZycle`) and structural embeddings/homomorphisms under standard Lean axioms.

## Source correspondence

- `main.tex`, Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03080

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Ladders `L_ℓ^{(k)}` -/

section Ladder

/-- The `i`-th rung `{v_{i,1}, ..., v_{i,k-1}}` of `ladder k ℓ`. -/
def ladderRung (k ℓ : ℕ) (i : Fin ℓ) : Finset ((Fin ℓ × Fin (k - 1)) ⊕ Unit) :=
  (univ : Finset (Fin (k - 1))).image fun j ↦ Sum.inl (i, j)

/-- Definitional unfolding of `ladderRung k ℓ i`. -/
lemma ladderRung_def (k ℓ : ℕ) (i : Fin ℓ) :
    ladderRung k ℓ i = (univ : Finset (Fin (k - 1))).image fun j ↦ Sum.inl (i, j) := by rfl

/-- Membership characterization for `ladderRung k ℓ i`. -/
@[simp, grind =] lemma mem_ladderRung_iff {k ℓ : ℕ} {i : Fin ℓ}
    {v : (Fin ℓ × Fin (k - 1)) ⊕ Unit} :
    v ∈ ladderRung k ℓ i ↔ ∃ j : Fin (k - 1), v = Sum.inl (i, j) := by
  simp only [ladderRung_def, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩

private lemma card_ladderRung {k ℓ : ℕ} (i : Fin ℓ) : #(ladderRung k ℓ i) = k - 1 := by
  rw [ladderRung_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)]
  simp

/-- The starting `(k - 1)`-set `{v_{1,1}, ..., v_{1,k-1}}` of `ladder k ℓ`. -/
def ladderStart (k ℓ : ℕ) : Finset ((Fin ℓ × Fin (k - 1)) ⊕ Unit) :=
  if h : 1 ≤ ℓ then ladderRung k ℓ ⟨0, h⟩ else ∅

/-- Definitional unfolding of `ladderStart k ℓ`. -/
lemma ladderStart_def (k ℓ : ℕ) :
    ladderStart k ℓ = if h : 1 ≤ ℓ then ladderRung k ℓ ⟨0, h⟩ else ∅ := by rfl

/-- When `1 ≤ ℓ`, `ladderStart k ℓ` is `ladderRung k ℓ ⟨0, hℓ⟩`. -/
@[simp, grind =] lemma ladderStart_eq {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ladderStart k ℓ = ladderRung k ℓ ⟨0, hℓ⟩ := by rw [ladderStart_def]; split_ifs; rfl

/-- The `k`-uniform ladder `L_ℓ^{(k)}` of length `ℓ` (empty when `k < 2` or `ℓ = 0`). -/
def ladder (k ℓ : ℕ) : UniformHypergraph k ((Fin ℓ × Fin (k - 1)) ⊕ Unit) where
  edges :=
    if h : 2 ≤ k ∧ 1 ≤ ℓ then
      ((univ : Finset (Fin (ℓ - 1) × Fin (k - 1))).image fun p ↦
        insert (Sum.inl (⟨p.1.1 + 1, Nat.add_lt_of_lt_sub p.1.isLt⟩, p.2))
          (ladderRung k ℓ ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt (Nat.sub_le ℓ 1)⟩)) ∪
      {insert (Sum.inr ()) (ladderRung k ℓ ⟨ℓ - 1, Nat.sub_lt h.2 Nat.one_pos⟩)}
    else ∅
  edge_card e he := by
    split_ifs at he with h
    · simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton] at he
      rcases he with ⟨p, rfl⟩ | rfl
      · rw [card_insert_of_notMem, card_ladderRung]; · omega
        rw [mem_ladderRung_iff]; rintro ⟨_, hEq⟩
        have hv := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1; simp at hv
      · rw [card_insert_of_notMem, card_ladderRung]; · omega
        rw [mem_ladderRung_iff]; rintro ⟨_, hEq⟩; exact Sum.inr_ne_inl hEq
    · simp at he

/-- Definitional unfolding of `(ladder k ℓ).edges`. -/
lemma ladder_def (k ℓ : ℕ) :
    (ladder k ℓ).edges =
      if h : 2 ≤ k ∧ 1 ≤ ℓ then
        ((univ : Finset (Fin (ℓ - 1) × Fin (k - 1))).image fun p ↦
          insert (Sum.inl (⟨p.1.1 + 1, Nat.add_lt_of_lt_sub p.1.isLt⟩, p.2))
            (ladderRung k ℓ ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt (Nat.sub_le ℓ 1)⟩)) ∪
        {insert (Sum.inr ()) (ladderRung k ℓ ⟨ℓ - 1, Nat.sub_lt h.2 Nat.one_pos⟩)}
      else ∅ := by rfl

/-- Membership characterization for hyperedges of `ladder k ℓ` when `2 ≤ k` and `1 ≤ ℓ`. -/
@[simp, grind =] lemma mem_edges_ladder_iff {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {e : Finset ((Fin ℓ × Fin (k - 1)) ⊕ Unit)} :
    e ∈ (ladder k ℓ).edges ↔
      (∃ (i : Fin (ℓ - 1)) (j : Fin (k - 1)),
        e = insert (Sum.inl (⟨i.1 + 1, Nat.add_lt_of_lt_sub i.isLt⟩, j))
          (ladderRung k ℓ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩)) ∨
      e = insert (Sum.inr ()) (ladderRung k ℓ ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩) := by
  have h : 2 ≤ k ∧ 1 ≤ ℓ := ⟨hk, hℓ⟩
  simp only [ladder_def, h, ↓reduceDIte, mem_union, mem_image, mem_univ, true_and,
    mem_singleton, Prod.exists]
  exact or_congr ⟨fun ⟨a, b, hEq⟩ ↦ ⟨a, b, hEq.symm⟩, fun ⟨a, b, hEq⟩ ↦ ⟨a, b, hEq.symm⟩⟩ Iff.rfl

/-- `ladder k ℓ` has no edges when `k < 2` or `ℓ = 0`. -/
lemma edges_ladder_eq_empty {k ℓ : ℕ} (h : ¬ (2 ≤ k ∧ 1 ≤ ℓ)) : (ladder k ℓ).edges = ∅ := by
  rw [ladder_def]; exact dite_eq_right_iff.mpr fun hh ↦ absurd hh h

private def ladderMonoMap {k ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ ≤ ℓ₂) :
    ((Fin ℓ₁ × Fin (k - 1)) ⊕ Unit) → ((Fin ℓ₂ × Fin (k - 1)) ⊕ Unit)
  | Sum.inl (i, j) => Sum.inl (Fin.castLE h12 i, j)
  | Sum.inr () =>
    if hlt : ℓ₁ < ℓ₂ then
      if hk : 2 ≤ k then Sum.inl (⟨ℓ₁, hlt⟩, ⟨0, Nat.sub_pos_of_lt hk⟩) else Sum.inr ()
    else Sum.inr ()

private lemma ladderMonoMap_injective {k ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ ≤ ℓ₂) :
    Function.Injective (ladderMonoMap (k := k) h12) := by
  rintro (⟨i₁, j₁⟩ | ⟨⟩) (⟨i₂, j₂⟩ | ⟨⟩) hEq <;> dsimp only [ladderMonoMap] at hEq
  · have h := Prod.mk.inj (Sum.inl.inj hEq)
    exact congrArg Sum.inl (Prod.ext (Fin.castLE_injective h12 h.1) h.2)
  · split_ifs at hEq
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1; simp at this; omega
  · split_ifs at hEq
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj hEq)).1; simp at this; omega
  · rfl

private lemma image_ladderRung_ladderMonoMap {k ℓ₁ ℓ₂ : ℕ} (h12 : ℓ₁ ≤ ℓ₂) (i : Fin ℓ₁) :
    (ladderRung k ℓ₁ i).image (ladderMonoMap h12) = ladderRung k ℓ₂ (Fin.castLE h12 i) := by
  rw [ladderRung_def, ladderRung_def, image_image]; exact image_congr fun _ _ ↦ rfl

private lemma ladderMonoMap_isEmbed {k ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) :
    (ladder k ℓ₁).IsEmbed (ladder k ℓ₂) (ladderMonoMap h12) := by
  refine isEmbed_iff.mpr ⟨ladderMonoMap_injective h12, isHom_iff.mpr fun e he ↦ ?_⟩
  by_cases hk : 2 ≤ k
  · have h2 : 1 ≤ ℓ₂ := le_trans h1 h12
    rw [mem_edges_ladder_iff hk h1] at he; rw [mem_edges_ladder_iff hk h2]
    rcases he with ⟨i, j, rfl⟩ | rfl
    · refine Or.inl ⟨⟨i.1, by omega⟩, j, ?_⟩
      rw [image_insert, image_ladderRung_ladderMonoMap]; rfl
    · by_cases hlt : ℓ₁ < ℓ₂
      · refine Or.inl ⟨⟨ℓ₁ - 1, by omega⟩, ⟨0, Nat.sub_pos_of_lt hk⟩, ?_⟩
        rw [image_insert, image_ladderRung_ladderMonoMap]
        rw [show (⟨(⟨ℓ₁ - 1, by omega⟩ : Fin (ℓ₂ - 1)).1 + 1, by omega⟩ : Fin ℓ₂) = ⟨ℓ₁, hlt⟩
            from Fin.ext (by dsimp; omega),
          show (⟨(⟨ℓ₁ - 1, by omega⟩ : Fin (ℓ₂ - 1)).1, by omega⟩ : Fin ℓ₂) =
            Fin.castLE h12 ⟨ℓ₁ - 1, Nat.sub_lt h1 Nat.one_pos⟩ from Fin.ext rfl]
        simp [ladderMonoMap, hlt, hk]
      · refine Or.inr ?_; rw [image_insert, image_ladderRung_ladderMonoMap]
        rw [show Fin.castLE h12 ⟨ℓ₁ - 1, Nat.sub_lt h1 Nat.one_pos⟩ =
          ⟨ℓ₂ - 1, Nat.sub_lt h2 Nat.one_pos⟩ from Fin.ext (by dsimp; omega)]
        simp [ladderMonoMap, hlt]
  · rw [edges_ladder_eq_empty (by intro h; exact hk h.1)] at he; exact absurd he (notMem_empty _)

/-- If `1 ≤ ℓ₁ ≤ ℓ₂`, then `ladder k ℓ₁` embeds into `ladder k ℓ₂` fixing the starting set
pointwise and setwise. -/
theorem ladder_embeds_of_le {k ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ ℓ₂) :
    ∃ f : ((Fin ℓ₁ × Fin (k - 1)) ⊕ Unit) → ((Fin ℓ₂ × Fin (k - 1)) ⊕ Unit),
      (ladder k ℓ₁).IsEmbed (ladder k ℓ₂) f ∧
      (∀ j : Fin (k - 1),
        f (Sum.inl (⟨0, h1⟩, j)) = Sum.inl (⟨0, lt_of_lt_of_le h1 h12⟩, j)) ∧
      (ladderStart k ℓ₁).image f = ladderStart k ℓ₂ := by
  refine ⟨ladderMonoMap h12, ladderMonoMap_isEmbed h1 h12, fun _ ↦ rfl, ?_⟩
  rw [ladderStart_eq h1, ladderStart_eq (le_trans h1 h12), image_ladderRung_ladderMonoMap]; rfl

end Ladder

/-! ### 2. Zycles `Z_ℓ^{(k)}` -/

section Zycle

/-- The `i`-th rung of `zycle k ℓ`. -/
def zycleRung (k ℓ : ℕ) (i : Fin ℓ) : Finset (Fin ℓ × Fin (k - 1)) :=
  (univ : Finset (Fin (k - 1))).image fun j ↦ (i, j)

/-- Definitional unfolding of `zycleRung k ℓ i`. -/
lemma zycleRung_def (k ℓ : ℕ) (i : Fin ℓ) :
    zycleRung k ℓ i = (univ : Finset (Fin (k - 1))).image fun j ↦ (i, j) := by rfl

/-- Membership characterization for `zycleRung k ℓ i`. -/
@[simp, grind =] lemma mem_zycleRung_iff {k ℓ : ℕ} {i : Fin ℓ} {v : Fin ℓ × Fin (k - 1)} :
    v ∈ zycleRung k ℓ i ↔ ∃ j : Fin (k - 1), v = (i, j) := by
  simp only [zycleRung_def, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩

private lemma card_zycleRung {k ℓ : ℕ} (i : Fin ℓ) : #(zycleRung k ℓ i) = k - 1 := by
  rw [zycleRung_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]; simp

/-- The starting `(k - 1)`-set `{v_{1,1}, ..., v_{1,k-1}}` of `zycle k ℓ`. -/
def zycleStart (k ℓ : ℕ) : Finset (Fin ℓ × Fin (k - 1)) :=
  if h : 1 ≤ ℓ then zycleRung k ℓ ⟨0, h⟩ else ∅

/-- Definitional unfolding of `zycleStart k ℓ`. -/
lemma zycleStart_def (k ℓ : ℕ) :
    zycleStart k ℓ = if h : 1 ≤ ℓ then zycleRung k ℓ ⟨0, h⟩ else ∅ := by rfl

/-- When `1 ≤ ℓ`, `zycleStart k ℓ` is `zycleRung k ℓ ⟨0, hℓ⟩`. -/
@[simp, grind =] lemma zycleStart_eq {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    zycleStart k ℓ = zycleRung k ℓ ⟨0, hℓ⟩ := by rw [zycleStart_def]; split_ifs; rfl

private lemma zycleNext_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    (⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) ≠ i := by
  intro hEq; have hval : (i.1 + 1) % ℓ = i.1 := congrArg Fin.val hEq
  by_cases hi : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · rw [show i.1 + 1 = ℓ by omega, Nat.mod_self] at hval; omega

/-- The `k`-uniform zycle `Z_ℓ^{(k)}` of length `ℓ` (empty when `k < 2` or `ℓ < 2`). -/
def zycle (k ℓ : ℕ) : UniformHypergraph k (Fin ℓ × Fin (k - 1)) where
  edges :=
    if h : 2 ≤ k ∧ 2 ≤ ℓ then
      (univ : Finset (Fin ℓ × Fin (k - 1))).image fun p ↦
        insert (⟨(p.1.1 + 1) % ℓ, Nat.mod_lt (p.1.1 + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two h.2)⟩,
          p.2) (zycleRung k ℓ p.1)
    else ∅
  edge_card e he := by
    split_ifs at he with h
    · simp only [mem_image, mem_univ, true_and] at he; rcases he with ⟨p, rfl⟩
      have hne : (⟨(p.1.1 + 1) % ℓ,
          Nat.mod_lt (p.1.1 + 1) (Nat.lt_of_lt_of_le Nat.zero_lt_two h.2)⟩, p.2) ∉
          zycleRung k ℓ p.1 := by
        rw [mem_zycleRung_iff]; rintro ⟨_, hEq⟩; exact zycleNext_ne h.2 p.1 (Prod.mk.inj hEq).1
      rw [card_insert_of_notMem hne, card_zycleRung]; omega
    · simp at he

/-- Definitional unfolding of `(zycle k ℓ).edges`. -/
lemma zycle_def (k ℓ : ℕ) :
    (zycle k ℓ).edges =
      if h : 2 ≤ k ∧ 2 ≤ ℓ then
        (univ : Finset (Fin ℓ × Fin (k - 1))).image fun p ↦
          insert (⟨(p.1.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩, p.2) (zycleRung k ℓ p.1)
      else ∅ := by rfl

/-- Membership characterization for hyperedges of `zycle k ℓ` when `2 ≤ k` and `2 ≤ ℓ`. -/
@[simp, grind =] lemma mem_edges_zycle_iff {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    {e : Finset (Fin ℓ × Fin (k - 1))} :
    e ∈ (zycle k ℓ).edges ↔
      ∃ (i : Fin ℓ) (j : Fin (k - 1)),
        e = insert (⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩, j) (zycleRung k ℓ i) := by
  have h : 2 ≤ k ∧ 2 ≤ ℓ := ⟨hk, hℓ⟩
  simp only [zycle_def, h, ↓reduceDIte, mem_image, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨a, b, hEq⟩ ↦ ⟨a, b, hEq.symm⟩, fun ⟨a, b, hEq⟩ ↦ ⟨a, b, hEq.symm⟩⟩

/-- `zycle k ℓ` has no edges when `k < 2` or `ℓ < 2`. -/
lemma edges_zycle_eq_empty {k ℓ : ℕ} (h : ¬ (2 ≤ k ∧ 2 ≤ ℓ)) : (zycle k ℓ).edges = ∅ := by
  rw [zycle_def]; exact dite_eq_right_iff.mpr fun hh ↦ absurd hh h

/-- If `2 ≤ d` and `d ∣ L`, wrapping `Fin L → Fin d` modulo `d` yields a homomorphism
`zycle k L → zycle k d` preserving the starting set pointwise and setwise. -/
theorem zycle_isHom_of_dvd {k d L : ℕ} (hd : 2 ≤ d) (hdL : d ∣ L) :
    ∃ φ : (Fin L × Fin (k - 1)) → (Fin d × Fin (k - 1)),
      (zycle k L).IsHom (zycle k d) φ ∧
      (∀ (hL : 1 ≤ L) (j : Fin (k - 1)), φ (⟨0, hL⟩, j) = (⟨0, by omega⟩, j)) ∧
      (1 ≤ L → (zycleStart k L).image φ = zycleStart k d) := by
  let φ : (Fin L × Fin (k - 1)) → (Fin d × Fin (k - 1)) :=
    fun p ↦ (⟨p.1.1 % d, Nat.mod_lt _ (by omega)⟩, p.2)
  refine ⟨φ, isHom_iff.mpr fun e he ↦ ?_, fun _ _ ↦ Prod.ext (Fin.ext (Nat.zero_mod d)) rfl,
    fun hL ↦ ?_⟩
  · by_cases h : 2 ≤ k ∧ 2 ≤ L
    · rcases (mem_edges_zycle_iff h.1 h.2).mp he with ⟨i, j, rfl⟩
      refine (mem_edges_zycle_iff h.1 hd).mpr ⟨⟨i.1 % d, Nat.mod_lt _ (by omega)⟩, j, ?_⟩
      rw [image_insert]; congr 1
      · refine Prod.ext (Fin.ext ?_) rfl
        change ((i.1 + 1) % L) % d = ((i.1 % d) + 1) % d
        rw [Nat.mod_mod_of_dvd _ hdL, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
      · rw [zycleRung_def, zycleRung_def, image_image]; exact image_congr fun _ _ ↦ rfl
    · rw [edges_zycle_eq_empty h] at he; exact absurd he (notMem_empty _)
  · rw [zycleStart_eq hL, zycleStart_eq (by omega), zycleRung_def, zycleRung_def, image_image]
    exact image_congr fun _ _ ↦ Prod.ext (Fin.ext (Nat.zero_mod d)) rfl

end Zycle

/-! ### 3. Ladder-zycles `LZ^{(k)}(m, ℓ)` -/

section LadderZycle

/-- The `x`-th rung of `ladderZycle k m ℓ`. -/
def ladderZycleRung (k m ℓ : ℕ) (x : Fin m ⊕ Fin (ℓ - 1)) :
    Finset ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) :=
  (univ : Finset (Fin (k - 1))).image fun j ↦ (x, j)

/-- Definitional unfolding of `ladderZycleRung k m ℓ x`. -/
lemma ladderZycleRung_def (k m ℓ : ℕ) (x : Fin m ⊕ Fin (ℓ - 1)) :
    ladderZycleRung k m ℓ x = (univ : Finset (Fin (k - 1))).image fun j ↦ (x, j) := by rfl

/-- Membership characterization for `ladderZycleRung k m ℓ x`. -/
@[simp, grind =] lemma mem_ladderZycleRung_iff {k m ℓ : ℕ} {x : Fin m ⊕ Fin (ℓ - 1)}
    {v : (Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)} :
    v ∈ ladderZycleRung k m ℓ x ↔ ∃ j : Fin (k - 1), v = (x, j) := by
  simp only [ladderZycleRung_def, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩

private lemma card_ladderZycleRung {k m ℓ : ℕ} (x : Fin m ⊕ Fin (ℓ - 1)) :
    #(ladderZycleRung k m ℓ x) = k - 1 := by
  rw [ladderZycleRung_def, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]; simp

/-- The starting `(k - 1)`-set `{v_{1,1}, ..., v_{1,k-1}}` of `ladderZycle k m ℓ`. -/
def ladderZycleStart (k m ℓ : ℕ) : Finset ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) :=
  if h : 1 ≤ m then ladderZycleRung k m ℓ (Sum.inl ⟨0, h⟩) else ∅

/-- Definitional unfolding of `ladderZycleStart k m ℓ`. -/
lemma ladderZycleStart_def (k m ℓ : ℕ) :
    ladderZycleStart k m ℓ =
      if h : 1 ≤ m then ladderZycleRung k m ℓ (Sum.inl ⟨0, h⟩) else ∅ := by rfl

/-- When `1 ≤ m`, `ladderZycleStart k m ℓ` is `ladderZycleRung k m ℓ (Sum.inl ⟨0, hm⟩)`. -/
@[simp, grind =] lemma ladderZycleStart_eq {k m ℓ : ℕ} (hm : 1 ≤ m) :
    ladderZycleStart k m ℓ = ladderZycleRung k m ℓ (Sum.inl ⟨0, hm⟩) := by
  rw [ladderZycleStart_def]; split_ifs; rfl

/-- Unified rung successor in `LZ^{(k)}(m, ℓ)` for `1 ≤ m` and `2 ≤ ℓ`. -/
def rungNext {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) :
    (Fin m ⊕ Fin (ℓ - 1)) → (Fin m ⊕ Fin (ℓ - 1))
  | Sum.inl i =>
    if hi : i.1 + 1 < m then Sum.inl ⟨i.1 + 1, hi⟩ else Sum.inr ⟨0, Nat.sub_pos_of_lt hℓ⟩
  | Sum.inr i =>
    if hi : i.1 + 1 < ℓ - 1 then Sum.inr ⟨i.1 + 1, hi⟩
    else Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- Definitional unfolding of `rungNext hm hℓ`. -/
lemma rungNext_def {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) :
    rungNext hm hℓ = fun x ↦ match x with
    | Sum.inl i =>
      if hi : i.1 + 1 < m then Sum.inl ⟨i.1 + 1, hi⟩ else Sum.inr ⟨0, Nat.sub_pos_of_lt hℓ⟩
    | Sum.inr i =>
      if hi : i.1 + 1 < ℓ - 1 then Sum.inr ⟨i.1 + 1, hi⟩
      else Sum.inl ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by rfl

private lemma rungNext_ne {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) (x : Fin m ⊕ Fin (ℓ - 1)) :
    rungNext hm hℓ x ≠ x := by
  cases x with
  | inl i =>
    dsimp only [rungNext]; split_ifs
    · intro hEq; have h := congrArg Fin.val (Sum.inl.inj hEq); simp at h
    · exact Sum.inr_ne_inl
  | inr i =>
    dsimp only [rungNext]; split_ifs
    · intro hEq; have h := congrArg Fin.val (Sum.inr.inj hEq); simp at h
    · exact Sum.inl_ne_inr

/-- The `k`-uniform ladder-zycle `LZ^{(k)}(m, ℓ)` (empty when `k < 2`, `m = 0`, or `ℓ < 2`). -/
def ladderZycle (k m ℓ : ℕ) : UniformHypergraph k ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) where
  edges :=
    if h : 2 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ then
      (univ : Finset ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1))).image fun p ↦
        insert (rungNext h.2.1 h.2.2 p.1, p.2) (ladderZycleRung k m ℓ p.1)
    else ∅
  edge_card e he := by
    split_ifs at he with h
    · simp only [mem_image, mem_univ, true_and] at he; rcases he with ⟨p, rfl⟩
      rw [card_insert_of_notMem, card_ladderZycleRung]; · omega
      rw [mem_ladderZycleRung_iff]; rintro ⟨_, hEq⟩
      exact rungNext_ne h.2.1 h.2.2 p.1 (Prod.mk.inj hEq).1
    · simp at he

/-- Definitional unfolding of `(ladderZycle k m ℓ).edges`. -/
lemma ladderZycle_def (k m ℓ : ℕ) :
    (ladderZycle k m ℓ).edges =
      if h : 2 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ then
        (univ : Finset ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1))).image fun p ↦
          insert (rungNext h.2.1 h.2.2 p.1, p.2) (ladderZycleRung k m ℓ p.1)
      else ∅ := by rfl

/-- Membership characterization for hyperedges of `ladderZycle k m ℓ`. -/
@[simp, grind =] lemma mem_edges_ladderZycle_iff {k m ℓ : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hℓ : 2 ≤ ℓ) {e : Finset ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1))} :
    e ∈ (ladderZycle k m ℓ).edges ↔
      ∃ (x : Fin m ⊕ Fin (ℓ - 1)) (j : Fin (k - 1)),
        e = insert (rungNext hm hℓ x, j) (ladderZycleRung k m ℓ x) := by
  have h : 2 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ := ⟨hk, hm, hℓ⟩
  simp only [ladderZycle_def, h, ↓reduceDIte, mem_image, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨a, b, hEq⟩ ↦ ⟨a, b, hEq.symm⟩, fun ⟨a, b, hEq⟩ ↦ ⟨a, b, hEq.symm⟩⟩

/-- `ladderZycle k m ℓ` has no edges when `k < 2`, `m = 0`, or `ℓ < 2`. -/
lemma edges_ladderZycle_eq_empty {k m ℓ : ℕ} (h : ¬ (2 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ)) :
    (ladderZycle k m ℓ).edges = ∅ := by
  rw [ladderZycle_def]; exact dite_eq_right_iff.mpr fun hh ↦ absurd hh h

private def lzRung {j m : ℕ} (hj : 1 ≤ j) (hm : 2 ≤ m) (n : ℕ) : Fin j ⊕ Fin (m - 1) :=
  if _ : n < j - 1 then Sum.inl ⟨n, by omega⟩
  else if _ : (n - (j - 1)) % m = 0 then Sum.inl ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩
  else Sum.inr ⟨(n - (j - 1)) % m - 1,
    by have := Nat.mod_lt (n - (j - 1)) (by omega : 0 < m); omega⟩

private lemma lzRung_zero {j m : ℕ} (hj : 1 ≤ j) (hm : 2 ≤ m) :
    lzRung hj hm 0 = Sum.inl ⟨0, hj⟩ := by
  by_cases h1 : (0 : ℕ) < j - 1
  · simp [lzRung, h1]
  · have hj1 : j = 1 := by omega
    subst hj1; simp [lzRung]

private lemma rungNext_lzRung {j m : ℕ} (hj : 1 ≤ j) (hm : 2 ≤ m) (n : ℕ) :
    rungNext hj hm (lzRung hj hm n) = lzRung hj hm (n + 1) := by
  by_cases h1 : n + 1 < j - 1
  · simp only [lzRung, show n < j - 1 by omega, h1, ↓reduceDIte, rungNext]
    split_ifs <;> first | rfl | omega
  · by_cases h0 : n < j - 1
    · simp only [lzRung, h0, h1, ↓reduceDIte, show n + 1 - (j - 1) = 0 by omega, Nat.zero_mod,
        rungNext]
      split_ifs <;> first | (congr 1; exact Fin.ext (by dsimp; omega)) | omega
    · have hsucc : (n + 1 - (j - 1)) % m = ((n - (j - 1)) % m + 1) % m := by
        rw [show n + 1 - (j - 1) = (n - (j - 1)) + 1 by omega, Nat.add_mod,
          Nat.mod_eq_of_lt (by omega : 1 < m)]
      by_cases hm0 : (n - (j - 1)) % m = 0
      · have hs : (n + 1 - (j - 1)) % m = 1 := by
          rw [hsucc, hm0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
        simp only [lzRung, h0, h1, hm0, hs, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega,
          Nat.sub_self, rungNext]
        split_ifs <;> first | rfl | omega
      · have hmod := Nat.mod_lt (n - (j - 1)) (by omega : 0 < m)
        by_cases hlast : (n - (j - 1)) % m = m - 1
        · have hs0 : (n + 1 - (j - 1)) % m = 0 := by
            rw [hsucc, hlast, show m - 1 + 1 = m by omega, Nat.mod_self]
          simp only [lzRung, h0, h1, hm0, hs0, ↓reduceDIte, rungNext]
          split_ifs <;> first | rfl | omega
        · have hs : (n + 1 - (j - 1)) % m = (n - (j - 1)) % m + 1 := by
            rw [hsucc, Nat.mod_eq_of_lt (by omega)]
          have hsne : (n + 1 - (j - 1)) % m ≠ 0 := by omega
          have hlt : (n - (j - 1)) % m - 1 + 1 < m - 1 := by omega
          simp only [lzRung, h0, h1, hm0, hsne, ↓reduceDIte, rungNext, hlt]
          congr 2; omega

private def lzIndex {j' m : ℕ} : Fin j' ⊕ Fin (m - 1) → ℕ
  | Sum.inl i => i.1
  | Sum.inr r => j' + r.1

private lemma rungNext_lzIndex {j j' m : ℕ} (hj : 1 ≤ j) (hjj' : j ≤ j') (hm : 2 ≤ m)
    (x : Fin j' ⊕ Fin (m - 1)) :
    lzRung hj hm (lzIndex (rungNext (le_trans hj hjj') hm x)) =
      rungNext hj hm (lzRung hj hm (lzIndex x)) := by
  rw [rungNext_lzRung]
  cases x with
  | inl i =>
    dsimp only [rungNext]; split_ifs
    · rfl
    · simp only [lzIndex, show i.1 + 1 = j' by omega, add_zero]
  | inr r =>
    dsimp only [rungNext]; split_ifs
    · simp only [lzIndex, Nat.add_assoc]
    · have ha : ¬ (j' + r.1 + 1 < j - 1) := by omega
      have hb : ¬ (j' - 1 < j - 1) := by omega
      have hmod : (j' + r.1 + 1 - (j - 1)) % m = (j' - 1 - (j - 1)) % m := by
        rw [show j' + r.1 + 1 - (j - 1) = (j' - 1 - (j - 1)) + m by omega, Nat.add_mod_right]
      by_cases hm0 : (j' - 1 - (j - 1)) % m = 0
      · simp [lzIndex, lzRung, ha, hb, hm0, hmod]
      · simp [lzIndex, lzRung, ha, hb, hm0, hmod]

/-- If `1 ≤ j ≤ j'` and `2 ≤ m`, there is a homomorphism `ladderZycle k j' m → ladderZycle k j m`
fixing the starting set pointwise and setwise. -/
theorem ladderZycle_isHom_of_le {k j j' m : ℕ} (hj : 1 ≤ j) (hjj' : j ≤ j') (hm : 2 ≤ m) :
    ∃ φ : ((Fin j' ⊕ Fin (m - 1)) × Fin (k - 1)) →
          ((Fin j ⊕ Fin (m - 1)) × Fin (k - 1)),
      (ladderZycle k j' m).IsHom (ladderZycle k j m) φ ∧
      (∀ c : Fin (k - 1),
        φ (Sum.inl ⟨0, lt_of_lt_of_le hj hjj'⟩, c) = (Sum.inl ⟨0, hj⟩, c)) ∧
      (ladderZycleStart k j' m).image φ = ladderZycleStart k j m := by
  let φ : ((Fin j' ⊕ Fin (m - 1)) × Fin (k - 1)) → ((Fin j ⊕ Fin (m - 1)) × Fin (k - 1)) :=
    fun p ↦ (lzRung hj hm (lzIndex p.1), p.2)
  have hzero : lzRung (j := j) hj hm
      (lzIndex (j' := j') (m := m) (Sum.inl ⟨0, lt_of_lt_of_le hj hjj'⟩)) =
      Sum.inl ⟨0, hj⟩ := lzRung_zero hj hm
  refine ⟨φ, isHom_iff.mpr fun e he ↦ ?_, fun _ ↦ Prod.ext hzero rfl, ?_⟩
  · by_cases hk : 2 ≤ k
    · rcases (mem_edges_ladderZycle_iff hk (le_trans hj hjj') hm).mp he with ⟨x, c, rfl⟩
      refine (mem_edges_ladderZycle_iff hk hj hm).mpr ⟨lzRung hj hm (lzIndex x), c, ?_⟩
      rw [image_insert]; congr 1
      · dsimp only [φ]; rw [rungNext_lzIndex hj hjj' hm x]
      · rw [ladderZycleRung_def, ladderZycleRung_def, image_image]; exact image_congr fun _ _ ↦ rfl
    · rw [edges_ladderZycle_eq_empty (by intro h; exact hk h.1)] at he
      exact absurd he (notMem_empty _)
  · rw [ladderZycleStart_eq (le_trans hj hjj'), ladderZycleStart_eq hj, ladderZycleRung_def,
      ladderZycleRung_def, image_image]
    exact image_congr fun _ _ ↦ Prod.ext hzero rfl

/-- For `2 ≤ k`, `1 ≤ ℓ`, `1 ≤ i`, and `2 ≤ m`, there is a homomorphism
`ladder k ℓ → ladderZycle k i m` mapping the starting set onto `ladderZycleStart k i m`. -/
theorem ladder_isHom_ladderZycle {k ℓ i m : ℕ}
    (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) (hi : 1 ≤ i) (hm : 2 ≤ m) :
    ∃ φ : ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → ((Fin i ⊕ Fin (m - 1)) × Fin (k - 1)),
      (ladder k ℓ).IsHom (ladderZycle k i m) φ ∧
      (∀ c : Fin (k - 1), φ (Sum.inl (⟨0, hℓ⟩, c)) = (Sum.inl ⟨0, hi⟩, c)) ∧
      (ladderStart k ℓ).image φ = ladderZycleStart k i m := by
  let φ : ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → ((Fin i ⊕ Fin (m - 1)) × Fin (k - 1))
    | Sum.inl (r, c) => (lzRung hi hm r.1, c)
    | Sum.inr () => (lzRung hi hm ℓ, ⟨0, Nat.sub_pos_of_lt hk⟩)
  have hzero : ∀ c : Fin (k - 1), φ (Sum.inl (⟨0, hℓ⟩, c)) = (Sum.inl ⟨0, hi⟩, c) := fun _ ↦
    Prod.ext (lzRung_zero hi hm) rfl
  refine ⟨φ, isHom_iff.mpr fun e he ↦ ?_, hzero, ?_⟩
  · rcases (mem_edges_ladder_iff hk hℓ).mp he with ⟨r, c, rfl⟩ | rfl
    · refine (mem_edges_ladderZycle_iff hk hi hm).mpr ⟨lzRung hi hm r.1, c, ?_⟩
      rw [image_insert]; congr 1
      · dsimp only [φ]; rw [rungNext_lzRung]
      · rw [ladderRung_def, ladderZycleRung_def, image_image]; exact image_congr fun _ _ ↦ rfl
    · refine (mem_edges_ladderZycle_iff hk hi hm).mpr
        ⟨lzRung hi hm (ℓ - 1), ⟨0, Nat.sub_pos_of_lt hk⟩, ?_⟩
      rw [image_insert]; congr 1
      · dsimp only [φ]; rw [rungNext_lzRung, show ℓ - 1 + 1 = ℓ by omega]
      · rw [ladderRung_def, ladderZycleRung_def, image_image]; exact image_congr fun _ _ ↦ rfl
  · rw [ladderStart_eq hℓ, ladderZycleStart_eq hi, ladderRung_def, ladderZycleRung_def, image_image]
    exact image_congr fun c _ ↦ hzero c

end LadderZycle

/-! ### 4. Glued Ladders `GL^{(k)}(s; ℓ₁, …)` and `GL^{(k)}(s, ℓ)` -/

section GluedLadder

private def pairSuccEquiv (s : ℕ) :
    {p : Fin (s + 1) × Fin (s + 1) // p.1 < p.2} ≃
      ({p : Fin s × Fin s // p.1 < p.2} ⊕ Fin s) where
  toFun p :=
    if h : p.1.2.1 < s then
      Sum.inl ⟨(⟨p.1.1.1, lt_trans p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
    else Sum.inr ⟨p.1.1.1, Nat.lt_of_lt_of_le p.2 (Nat.le_of_lt_succ p.1.2.isLt)⟩
  invFun
    | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩
    | Sum.inr a => ⟨(a.castSucc, Fin.last s), a.isLt⟩
  left_inv p := by
    dsimp only; split_ifs with h
    · rfl
    · exact Subtype.ext (Prod.ext rfl (Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ p.1.2.isLt) (not_lt.mp h)).symm))
  right_inv x := by
    cases x with
    | inl p => have h : p.1.2.castSucc.1 < s := p.1.2.isLt; simp only [h, ↓reduceDIte]; rfl
    | inr a => have h : ¬ (Fin.last s).1 < s := by simp
               simp only [h, ↓reduceDIte]; rfl

private instance instIsEmptyPairZero : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} :=
  ⟨fun p ↦ Fin.elim0 p.1.1⟩

private instance instIsEmptyFinChooseZero : IsEmpty (Fin (Nat.choose 0 2)) :=
  ⟨fun x ↦ absurd x.isLt (by simp)⟩

/-- Canonical enumeration of unordered pairs `{p : Fin s × Fin s // p.1 < p.2}` by
`Fin (s.choose 2)`. -/
def pairEnum : (s : ℕ) → Fin (s.choose 2) ≃ {p : Fin s × Fin s // p.1 < p.2}
  | 0 => Equiv.equivOfIsEmpty (Fin (Nat.choose 0 2)) {p : Fin 0 × Fin 0 // p.1 < p.2}
  | s + 1 =>
    (finCongr (by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm])).trans
      (finSumFinEquiv.symm.trans
        ((Equiv.sumCongr (pairEnum s) (Equiv.refl (Fin s))).trans (pairSuccEquiv s).symm))

/-- Vertex type of `gluedLadder k s ℓ`: shared base `Fin s`, starting private vertices
`Fin (k - 3)` per pair `r`, rung vertices `(i, j)` for `2 ≤ i ≤ ℓ r`, and terminal `t^r`. -/
inductive GluedLadderVertex (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ) : Type
  | base (x : Fin s)
  | startPriv (r : Fin (s.choose 2)) (j : Fin (k - 3))
  | rung (r : Fin (s.choose 2)) (i : Fin (ℓ r - 1)) (j : Fin (k - 1))
  | term (r : Fin (s.choose 2))
  deriving DecidableEq

/-- `GluedLadderVertex k s ℓ` is finite. -/
instance instFintypeGluedLadderVertex (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ) :
    Fintype (GluedLadderVertex k s ℓ) :=
  Fintype.ofEquiv
    (Fin s ⊕ Σ r : Fin (s.choose 2), Fin (k - 3) ⊕ (Fin (ℓ r - 1) × Fin (k - 1)) ⊕ Unit)
    { toFun
        | Sum.inl x => .base x
        | Sum.inr ⟨r, Sum.inl j⟩ => .startPriv r j
        | Sum.inr ⟨r, Sum.inr (Sum.inl (i, j))⟩ => .rung r i j
        | Sum.inr ⟨r, Sum.inr (Sum.inr ())⟩ => .term r
      invFun
        | .base x => Sum.inl x
        | .startPriv r j => Sum.inr ⟨r, Sum.inl j⟩
        | .rung r i j => Sum.inr ⟨r, Sum.inr (Sum.inl (i, j))⟩
        | .term r => Sum.inr ⟨r, Sum.inr (Sum.inr ())⟩
      left_inv x := by rcases x with _ | ⟨_, _ | ⟨_, _⟩ | ⟨⟩⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Canonical embedding of the `r`-th ladder `ladder k (ℓ r)` into `gluedLadder k s ℓ`, gluing the
last two vertices of its starting set onto the `r`-th pair in `Fin s`. -/
def ladderEmbed (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ) (r : Fin (s.choose 2)) :
    ((Fin (ℓ r) × Fin (k - 1)) ⊕ Unit) → GluedLadderVertex k s ℓ
  | Sum.inr () => .term r
  | Sum.inl (i, j) =>
    if hi : i.1 = 0 then
      if hj : j.1 < k - 3 then .startPriv r ⟨j.1, hj⟩
      else if j.1 = k - 3 then .base (pairEnum s r).1.1
      else .base (pairEnum s r).1.2
    else .rung r ⟨i.1 - 1, by omega⟩ j

/-- Definitional unfolding of `ladderEmbed k s ℓ r`. -/
lemma ladderEmbed_def (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ) (r : Fin (s.choose 2)) :
    ladderEmbed k s ℓ r = fun x ↦ match x with
    | Sum.inr () => .term r
    | Sum.inl (i, j) =>
      if hi : i.1 = 0 then
        if hj : j.1 < k - 3 then .startPriv r ⟨j.1, hj⟩
        else if j.1 = k - 3 then .base (pairEnum s r).1.1
        else .base (pairEnum s r).1.2
      else .rung r ⟨i.1 - 1, by omega⟩ j := by rfl

/-- Image of the terminal vertex `Sum.inr ()` under `ladderEmbed`. -/
@[simp, grind =] lemma ladderEmbed_inr (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ)
    (r : Fin (s.choose 2)) : ladderEmbed k s ℓ r (Sum.inr ()) = .term r := by rfl

/-- Image of a non-initial ladder vertex (`0 < i.1`) under `ladderEmbed`. -/
lemma ladderEmbed_inl_pos {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {r : Fin (s.choose 2)}
    {i : Fin (ℓ r)} {j : Fin (k - 1)} (hi : 0 < i.1) :
    ladderEmbed k s ℓ r (Sum.inl (i, j)) = .rung r ⟨i.1 - 1, by omega⟩ j := by
  simp [ladderEmbed_def, show i.1 ≠ 0 by omega]

/-- Image of a private starting-set vertex (`i.1 = 0`, `j.1 < k - 3`) under `ladderEmbed`. -/
lemma ladderEmbed_inl_zero_lt {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {r : Fin (s.choose 2)}
    {i : Fin (ℓ r)} {j : Fin (k - 1)} (h0 : i.1 = 0) (hj : j.1 < k - 3) :
    ladderEmbed k s ℓ r (Sum.inl (i, j)) = .startPriv r ⟨j.1, hj⟩ := by
  rw [ladderEmbed_def]; simp [h0, hj]

/-- Image of the `(k - 3)`-th starting-set vertex (`i.1 = 0`, `j.1 = k - 3`) under
`ladderEmbed`. -/
lemma ladderEmbed_inl_zero_fst {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {r : Fin (s.choose 2)}
    {i : Fin (ℓ r)} {j : Fin (k - 1)} (h0 : i.1 = 0) (hj : j.1 = k - 3) :
    ladderEmbed k s ℓ r (Sum.inl (i, j)) = .base (pairEnum s r).1.1 := by
  rw [ladderEmbed_def]; simp [h0, hj]

/-- Image of the `(k - 2)`-th starting-set vertex (`i.1 = 0`, `j.1 = k - 2`) under
`ladderEmbed`. -/
lemma ladderEmbed_inl_zero_snd {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {r : Fin (s.choose 2)}
    {i : Fin (ℓ r)} {j : Fin (k - 1)} (hk : 3 ≤ k) (h0 : i.1 = 0) (hj : j.1 = k - 2) :
    ladderEmbed k s ℓ r (Sum.inl (i, j)) = .base (pairEnum s r).1.2 := by
  rw [ladderEmbed_def]; simp [h0, show ¬ (j.1 < k - 3) by omega, show j.1 ≠ k - 3 by omega]

/-- For `3 ≤ k`, `ladderEmbed k s ℓ r` is injective. -/
theorem ladderEmbed_injective {k s : ℕ} (hk : 3 ≤ k) (ℓ : Fin (s.choose 2) → ℕ)
    (r : Fin (s.choose 2)) : Function.Injective (ladderEmbed k s ℓ r) := by
  have hne : (pairEnum s r).1.1 ≠ (pairEnum s r).1.2 := (pairEnum s r).2.ne
  rintro (⟨i₁, j₁⟩ | ⟨⟩) (⟨i₂, j₂⟩ | ⟨⟩) hEq <;> dsimp only [ladderEmbed] at hEq
  · by_cases hi1 : i₁.1 = 0 <;> by_cases hi2 : i₂.1 = 0 <;> simp only [hi1, hi2, ↓reduceDIte] at hEq
    · have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hj : j₁ = j₂ := by
        split_ifs at hEq <;>
          first
          | exact Fin.ext (by omega)
          | exact Fin.ext
              (by simpa using congrArg Fin.val (GluedLadderVertex.startPriv.inj hEq).2)
          | exact absurd (GluedLadderVertex.base.inj hEq) hne
          | exact absurd (GluedLadderVertex.base.inj hEq).symm hne
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) hj)
    · split_ifs at hEq
    · split_ifs at hEq
    · rcases GluedLadderVertex.rung.inj hEq with ⟨_, hi, hj⟩
      have hv := congrArg Fin.val (eq_of_heq hi); simp at hv
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) hj)
  · split_ifs at hEq
  · split_ifs at hEq
  · rfl

/-- The glued ladder `GL^{(k)}(s; ℓ₁, ..., ℓ_{binom(s,2)})` (empty when `k < 3` or some
`ℓ r = 0`). -/
def gluedLadder (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ) :
    UniformHypergraph k (GluedLadderVertex k s ℓ) where
  edges :=
    if 3 ≤ k ∧ ∀ r, 1 ≤ ℓ r then
      (univ : Finset (Fin (s.choose 2))).biUnion fun r ↦
        (ladder k (ℓ r)).edges.image (Finset.image (ladderEmbed k s ℓ r))
    else ∅
  edge_card e he := by
    split_ifs at he with h
    · simp only [mem_biUnion, mem_univ, true_and, mem_image] at he
      rcases he with ⟨r, e₀, he₀, rfl⟩
      rw [card_image_of_injective _ (ladderEmbed_injective h.1 ℓ r),
        (ladder k (ℓ r)).edge_card e₀ he₀]
    · simp at he

/-- Definitional unfolding of `(gluedLadder k s ℓ).edges`. -/
lemma gluedLadder_def (k s : ℕ) (ℓ : Fin (s.choose 2) → ℕ) :
    (gluedLadder k s ℓ).edges =
      if 3 ≤ k ∧ ∀ r, 1 ≤ ℓ r then
        (univ : Finset (Fin (s.choose 2))).biUnion fun r ↦
          (ladder k (ℓ r)).edges.image (Finset.image (ladderEmbed k s ℓ r))
      else ∅ := by rfl

/-- Membership characterization for hyperedges of `gluedLadder k s ℓ`. -/
@[simp, grind =] lemma mem_edges_gluedLadder_iff {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ}
    (hk : 3 ≤ k) (hℓ : ∀ r, 1 ≤ ℓ r) {e : Finset (GluedLadderVertex k s ℓ)} :
    e ∈ (gluedLadder k s ℓ).edges ↔
      ∃ (r : Fin (s.choose 2)) (e₀ : Finset ((Fin (ℓ r) × Fin (k - 1)) ⊕ Unit)),
        e₀ ∈ (ladder k (ℓ r)).edges ∧ e₀.image (ladderEmbed k s ℓ r) = e := by
  rw [gluedLadder_def]; split_ifs with hh
  · simp only [mem_biUnion, mem_univ, true_and, mem_image]
  · exact absurd ⟨hk, hℓ⟩ hh

/-- `gluedLadder k s ℓ` has no edges when `k < 3` or `∃ r, ℓ r = 0`. -/
lemma edges_gluedLadder_eq_empty {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ}
    (h : ¬ (3 ≤ k ∧ ∀ r, 1 ≤ ℓ r)) : (gluedLadder k s ℓ).edges = ∅ := by
  rw [gluedLadder_def]; exact ite_eq_right_iff.mpr fun hh ↦ absurd hh h

/-- For `3 ≤ k` and `∀ r, 1 ≤ ℓ r`, `ladderEmbed k s ℓ r` embeds `ladder k (ℓ r)` into
`gluedLadder k s ℓ`. -/
theorem ladderEmbed_isEmbed {k s : ℕ} (hk : 3 ≤ k) {ℓ : Fin (s.choose 2) → ℕ}
    (hℓ : ∀ r, 1 ≤ ℓ r) (r : Fin (s.choose 2)) :
    (ladder k (ℓ r)).IsEmbed (gluedLadder k s ℓ) (ladderEmbed k s ℓ r) :=
  isEmbed_iff.mpr ⟨ladderEmbed_injective hk ℓ r, isHom_iff.mpr fun e he ↦
    (mem_edges_gluedLadder_iff hk hℓ).mpr ⟨r, e, he, rfl⟩⟩

/-- The uniform glued ladder `GL^{(k)}(s, ℓ) := GL^{(k)}(s; ℓ, ..., ℓ)`. -/
def uniformGluedLadder (k s ℓ : ℕ) :
    UniformHypergraph k (GluedLadderVertex k s (fun _ ↦ ℓ)) :=
  gluedLadder k s (fun _ ↦ ℓ)

/-- Definitional unfolding of `uniformGluedLadder k s ℓ`. -/
lemma uniformGluedLadder_def (k s ℓ : ℕ) :
    uniformGluedLadder k s ℓ = gluedLadder k s (fun _ ↦ ℓ) := by rfl

/-- Membership characterization for hyperedges of `uniformGluedLadder k s ℓ`. -/
@[simp, grind =] lemma mem_edges_uniformGluedLadder_iff {k s ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ)
    {e : Finset (GluedLadderVertex k s (fun _ ↦ ℓ))} :
    e ∈ (uniformGluedLadder k s ℓ).edges ↔
      ∃ (r : Fin (s.choose 2)) (e₀ : Finset ((Fin ℓ × Fin (k - 1)) ⊕ Unit)),
        e₀ ∈ (ladder k ℓ).edges ∧ e₀.image (ladderEmbed k s (fun _ ↦ ℓ) r) = e := by
  rw [uniformGluedLadder_def, mem_edges_gluedLadder_iff hk (fun _ ↦ hℓ)]

/-- Gluing a base map `b : Fin s → W` and per-pair ladder maps `g r` into a single map on
`GluedLadderVertex k s ℓ`. -/
def glueLadderMap {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {W : Type*}
    (hk : 3 ≤ k) (hℓ : ∀ r, 1 ≤ ℓ r) (b : Fin s → W)
    (g : ∀ r : Fin (s.choose 2), ((Fin (ℓ r) × Fin (k - 1)) ⊕ Unit) → W) :
    GluedLadderVertex k s ℓ → W
  | .base x => b x
  | .startPriv r j => g r (Sum.inl (⟨0, hℓ r⟩, ⟨j.1, by omega⟩))
  | .rung r i j => g r (Sum.inl (⟨i.1 + 1, by omega⟩, j))
  | .term r => g r (Sum.inr ())

/-- When each `g r` matches `b` on `(pairEnum s r).1.{1,2}`, `glueLadderMap hk hℓ b g` agrees
with `g r` along `ladderEmbed k s ℓ r`. -/
lemma glueLadderMap_comp_ladderEmbed {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {W : Type*}
    (hk : 3 ≤ k) (hℓ : ∀ r, 1 ≤ ℓ r) {b : Fin s → W}
    {g : ∀ r : Fin (s.choose 2), ((Fin (ℓ r) × Fin (k - 1)) ⊕ Unit) → W}
    (hg1 : ∀ r, g r (Sum.inl (⟨0, hℓ r⟩, ⟨k - 3, by omega⟩)) = b (pairEnum s r).1.1)
    (hg2 : ∀ r, g r (Sum.inl (⟨0, hℓ r⟩, ⟨k - 2, by omega⟩)) = b (pairEnum s r).1.2)
    (r : Fin (s.choose 2)) (x : (Fin (ℓ r) × Fin (k - 1)) ⊕ Unit) :
    glueLadderMap hk hℓ b g (ladderEmbed k s ℓ r x) = g r x := by
  rcases x with ⟨i, j⟩ | ⟨⟩
  · have hjlt := j.isLt
    by_cases hi : i.1 = 0
    · by_cases hj1 : j.1 < k - 3
      · rw [show (i, j) = (⟨0, hℓ r⟩, ⟨j.1, hjlt⟩) from Prod.ext (Fin.ext hi) rfl,
          ladderEmbed_inl_zero_lt rfl hj1]; rfl
      · by_cases hj2 : j.1 = k - 3
        · rw [show (i, j) = (⟨0, hℓ r⟩, ⟨k - 3, by omega⟩) from
            Prod.ext (Fin.ext hi) (Fin.ext hj2), ladderEmbed_inl_zero_fst rfl rfl]
          exact (hg1 r).symm
        · have hj3 : j.1 = k - 2 := by omega
          rw [show (i, j) = (⟨0, hℓ r⟩, ⟨k - 2, by omega⟩) from
            Prod.ext (Fin.ext hi) (Fin.ext hj3), ladderEmbed_inl_zero_snd hk rfl rfl]
          exact (hg2 r).symm
    · rw [ladderEmbed_inl_pos (by omega)]; dsimp only [glueLadderMap]
      congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · rfl

/-- If each `g r` is a homomorphism `ladder k (ℓ r) → H` agreeing with `b` on the glued vertices,
then `glueLadderMap hk hℓ b g` is a homomorphism `gluedLadder k s ℓ → H`. -/
theorem glueLadderMap_isHom {k s : ℕ} {ℓ : Fin (s.choose 2) → ℕ} {W : Type*} [DecidableEq W]
    {H : UniformHypergraph k W} (hk : 3 ≤ k) (hℓ : ∀ r, 1 ≤ ℓ r) {b : Fin s → W}
    {g : ∀ r : Fin (s.choose 2), ((Fin (ℓ r) × Fin (k - 1)) ⊕ Unit) → W}
    (hg1 : ∀ r, g r (Sum.inl (⟨0, hℓ r⟩, ⟨k - 3, by omega⟩)) = b (pairEnum s r).1.1)
    (hg2 : ∀ r, g r (Sum.inl (⟨0, hℓ r⟩, ⟨k - 2, by omega⟩)) = b (pairEnum s r).1.2)
    (hhom : ∀ r, (ladder k (ℓ r)).IsHom H (g r)) :
    (gluedLadder k s ℓ).IsHom H (glueLadderMap hk hℓ b g) := isHom_iff.mpr fun e he ↦ by
  rcases (mem_edges_gluedLadder_iff hk hℓ).mp he with ⟨r, e₀, he₀, rfl⟩
  rw [image_image, show e₀.image (glueLadderMap hk hℓ b g ∘ ladderEmbed k s ℓ r) = e₀.image (g r)
    from image_congr fun x _ ↦ glueLadderMap_comp_ladderEmbed hk hℓ hg1 hg2 r x]
  exact (isHom_iff.mp (hhom r)) e₀ he₀

/-- If `1 ≤ ℓ₁ r ≤ ℓ₂ r` for all `r : Fin (s.choose 2)`, then `gluedLadder k s ℓ₁` embeds into
`gluedLadder k s ℓ₂`. -/
theorem gluedLadder_embeds_of_le {k s : ℕ} {ℓ₁ ℓ₂ : Fin (s.choose 2) → ℕ}
    (h1 : ∀ r, 1 ≤ ℓ₁ r) (h12 : ∀ r, ℓ₁ r ≤ ℓ₂ r) :
    (gluedLadder k s ℓ₁).Embeds (gluedLadder k s ℓ₂) := by
  let φ : GluedLadderVertex k s ℓ₁ → GluedLadderVertex k s ℓ₂
    | .base x => .base x
    | .startPriv r j => .startPriv r j
    | .rung r i j => .rung r (Fin.castLE (Nat.sub_le_sub_right (h12 r) 1) i) j
    | .term r =>
      if hlt : ℓ₁ r < ℓ₂ r then
        if hk : 2 ≤ k then .rung r ⟨ℓ₁ r - 1, by have := h1 r; omega⟩ ⟨0, by omega⟩
        else .term r
      else .term r
  have hinj : Function.Injective φ := fun x₁ x₂ hEq ↦ by
    cases x₁ with
    | base x₁ => cases x₂ with
      | base x₂ => exact congrArg GluedLadderVertex.base (GluedLadderVertex.base.inj hEq)
      | term r₂ => dsimp only [φ] at hEq; split_ifs at hEq
      | _ => nomatch hEq
    | startPriv r₁ j₁ => cases x₂ with
      | startPriv r₂ j₂ => rcases GluedLadderVertex.startPriv.inj hEq with ⟨rfl, rfl⟩; rfl
      | term r₂ => dsimp only [φ] at hEq; split_ifs at hEq
      | _ => nomatch hEq
    | rung r₁ i₁ j₁ => cases x₂ with
      | rung r₂ i₂ j₂ =>
        rcases GluedLadderVertex.rung.inj hEq with ⟨rfl, hi, hj⟩
        cases hj; have hv := congrArg Fin.val (eq_of_heq hi)
        exact congrArg (fun a ↦ GluedLadderVertex.rung _ a _) (Fin.ext (by simpa using hv))
      | term r₂ =>
        dsimp only [φ] at hEq; split_ifs at hEq
        rcases GluedLadderVertex.rung.inj hEq with ⟨rfl, hi, _⟩
        have hv := congrArg Fin.val (eq_of_heq hi); simp at hv; omega
      | _ => nomatch hEq
    | term r₁ => cases x₂ with
      | rung r₂ i₂ j₂ =>
        dsimp only [φ] at hEq; split_ifs at hEq
        rcases GluedLadderVertex.rung.inj hEq with ⟨rfl, hi, _⟩
        have hv := congrArg Fin.val (eq_of_heq hi); simp at hv; omega
      | term r₂ =>
        dsimp only [φ] at hEq; split_ifs at hEq <;>
          first
          | exact congrArg GluedLadderVertex.term (GluedLadderVertex.rung.inj hEq).1
          | exact congrArg GluedLadderVertex.term (GluedLadderVertex.term.inj hEq)
      | _ => dsimp only [φ] at hEq; split_ifs at hEq
  refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  by_cases hk : 3 ≤ k
  · have h2 : ∀ r, 1 ≤ ℓ₂ r := fun r ↦ le_trans (h1 r) (h12 r)
    rcases (mem_edges_gluedLadder_iff hk h1).mp he with ⟨r, e₀, he₀, rfl⟩
    refine (mem_edges_gluedLadder_iff hk h2).mpr ⟨r, e₀.image (ladderMonoMap (h12 r)),
      isHom_iff.mp (isEmbed_iff.mp (ladderMonoMap_isEmbed (h1 r) (h12 r))).2 e₀ he₀, ?_⟩
    rw [image_image, image_image]; refine image_congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]
    rcases x with ⟨i, j⟩ | u
    · dsimp only [ladderMonoMap]
      by_cases hi : i.1 = 0
      · by_cases hj1 : j.1 < k - 3
        · rw [ladderEmbed_inl_zero_lt (by simpa using hi) hj1, ladderEmbed_inl_zero_lt hi hj1]
        · by_cases hj2 : j.1 = k - 3
          · rw [ladderEmbed_inl_zero_fst (by simpa using hi) hj2, ladderEmbed_inl_zero_fst hi hj2]
          · have hj3 : j.1 = k - 2 := by omega
            rw [ladderEmbed_inl_zero_snd hk (by simpa using hi) hj3,
              ladderEmbed_inl_zero_snd hk hi hj3]
      · have hi2 : 0 < (Fin.castLE (h12 r) i).1 := Nat.pos_of_ne_zero hi
        rw [ladderEmbed_inl_pos hi2, ladderEmbed_inl_pos (Nat.pos_of_ne_zero hi)]; rfl
    · cases u; change ladderEmbed k s ℓ₂ r (ladderMonoMap (h12 r) (Sum.inr ())) =
        φ (ladderEmbed k s ℓ₁ r (Sum.inr ()))
      rw [ladderEmbed_inr]; dsimp only [φ, ladderMonoMap]
      split_ifs with hlt hk'
      · rw [ladderEmbed_inl_pos (by dsimp; exact h1 r)]
      · exact absurd (by omega) hk'
      · rw [ladderEmbed_inr]
  · rw [edges_gluedLadder_eq_empty (by intro h; exact hk h.1)] at he
    exact absurd he (notMem_empty _)

/-- Adding a vertex to the base `Fin s` embeds `uniformGluedLadder k s ℓ` into
`uniformGluedLadder k (s + 1) ℓ`. -/
theorem uniformGluedLadder_embeds_succ_s (k s ℓ : ℕ) :
    (uniformGluedLadder k s ℓ).Embeds (uniformGluedLadder k (s + 1) ℓ) := by
  let shiftPair (r : Fin (s.choose 2)) : Fin ((s + 1).choose 2) :=
    (pairEnum (s + 1)).symm
      ⟨((pairEnum s r).1.1.castSucc, (pairEnum s r).1.2.castSucc), (pairEnum s r).2⟩
  have hshift_inj : Function.Injective shiftPair := fun r₁ r₂ hEq ↦ by
    have hp := Prod.mk.inj (Subtype.mk.inj ((pairEnum (s + 1)).symm.injective hEq))
    exact (pairEnum s).injective (Subtype.ext (Prod.ext
      (Fin.castSucc_injective s hp.1) (Fin.castSucc_injective s hp.2)))
  let φ : GluedLadderVertex k s (fun _ ↦ ℓ) → GluedLadderVertex k (s + 1) (fun _ ↦ ℓ)
    | .base x => .base x.castSucc
    | .startPriv r j => .startPriv (shiftPair r) j
    | .rung r i j => .rung (shiftPair r) i j
    | .term r => .term (shiftPair r)
  have hinj : Function.Injective φ := fun x₁ x₂ hEq ↦ by
    cases x₁ <;> cases x₂ <;> dsimp only [φ] at hEq <;>
      first
      | cases hEq
      | exact congrArg GluedLadderVertex.base
          (Fin.castSucc_injective s (GluedLadderVertex.base.inj hEq))
      | (rcases GluedLadderVertex.startPriv.inj hEq with ⟨hr, rfl⟩; rw [hshift_inj hr])
      | (rcases GluedLadderVertex.rung.inj hEq with ⟨hr, rfl, rfl⟩; rw [hshift_inj hr])
      | exact congrArg GluedLadderVertex.term (hshift_inj (GluedLadderVertex.term.inj hEq))
  refine embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [uniformGluedLadder_def, gluedLadder_def] at he; split_ifs at he with h
  · simp only [mem_biUnion, mem_univ, true_and, mem_image] at he
    rcases he with ⟨r, e₀, he₀, rfl⟩
    rw [uniformGluedLadder_def, mem_edges_gluedLadder_iff h.1 (fun _ ↦ h.2 r)]
    refine ⟨shiftPair r, e₀, he₀, ?_⟩
    rw [image_image]; refine image_congr fun x _ ↦ ?_
    rcases x with ⟨i, j⟩ | ⟨⟩
    · dsimp only [Function.comp_apply, ladderEmbed]; split_ifs
      · rfl
      · simp [shiftPair, φ]
      · simp [shiftPair, φ]
      · rfl
    · rfl
  · simp at he

/-- Every `uniformGluedLadder k s ℓ` (`3 ≤ k`, `1 ≤ ℓ`) admits a homomorphism into the complete
`k`-graph on `s + s.choose 2 * (2 * k - 4)` vertices. -/
theorem uniformGluedLadder_isHom_complete {k s ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ φ : GluedLadderVertex k s (fun _ ↦ ℓ) → Fin (s + s.choose 2 * (2 * k - 4)),
      (uniformGluedLadder k s ℓ).IsHom
        (complete k (Fin (s + s.choose 2 * (2 * k - 4)))) φ := by
  let M := s + s.choose 2 * (2 * k - 4)
  let base (r : Fin (s.choose 2)) : ℕ := s + r.1 * (2 * k - 4)
  have hbase_le : ∀ r : Fin (s.choose 2), base r + (2 * k - 4) ≤ M := fun r ↦ by
    have hmul : (r.1 + 1) * (2 * k - 4) ≤ s.choose 2 * (2 * k - 4) :=
      Nat.mul_le_mul_right _ r.isLt
    dsimp only [base, M]; linarith
  let oddColor (r : Fin (s.choose 2)) (j : Fin (k - 1)) : Fin M :=
    if j.1 < k - 3 then ⟨base r + j.1, by have := hbase_le r; omega⟩
    else if j.1 = k - 3 then ⟨(pairEnum s r).1.1.1, by omega⟩
    else ⟨(pairEnum s r).1.2.1, by omega⟩
  let evenColor (r : Fin (s.choose 2)) (j : Fin (k - 1)) : Fin M :=
    ⟨base r + (k - 3) + j.1, by have := hbase_le r; omega⟩
  have hdisj : ∀ r j₁ j₂, oddColor r j₁ ≠ evenColor r j₂ := fun r j₁ j₂ hEq ↦ by
    have hv := congrArg Fin.val hEq; dsimp only [oddColor, evenColor] at hv
    have hp1 := (pairEnum s r).1.1.isLt; have hp2 := (pairEnum s r).1.2.isLt
    have hb : s ≤ base r := Nat.le_add_right _ _
    split_ifs at hv <;> simp only at hv <;> omega
  have hodd_inj : ∀ r, Function.Injective (oddColor r) := fun r j₁ j₂ hEq ↦ by
    have hv := congrArg Fin.val hEq; dsimp only [oddColor] at hv
    have hp := Fin.lt_def.mp (pairEnum s r).2
    have hp1 := (pairEnum s r).1.1.isLt; have hp2 := (pairEnum s r).1.2.isLt
    have hb : s ≤ base r := Nat.le_add_right _ _
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    split_ifs at hv <;> simp only at hv <;> exact Fin.ext (by omega)
  have heven_inj : ∀ r, Function.Injective (evenColor r) := fun r j₁ j₂ hEq ↦
    Fin.ext (by have hv := congrArg Fin.val hEq; dsimp [evenColor] at hv; omega)
  let col : ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → Bool × Fin (k - 1)
    | Sum.inl (i, j) => (decide (i.1 % 2 = 0), j)
    | Sum.inr () => (decide (ℓ % 2 = 0), if ℓ % 2 = 0 then ⟨k - 3, by omega⟩ else ⟨0, by omega⟩)
  let g (r : Fin (s.choose 2)) (x : (Fin ℓ × Fin (k - 1)) ⊕ Unit) : Fin M :=
    if (col x).1 then oddColor r (col x).2 else evenColor r (col x).2
  have hg_inj : ∀ r x₁ x₂, g r x₁ = g r x₂ → col x₁ = col x₂ := fun r x₁ x₂ hEq ↦ by
    dsimp only [g] at hEq
    cases h1 : (col x₁).1 <;> cases h2 : (col x₂).1 <;> simp only [h1, h2] at hEq
    · exact Prod.ext (h1.trans h2.symm) (heven_inj r (by simpa using hEq))
    · exact absurd hEq.symm (hdisj r _ _)
    · exact absurd hEq (hdisj r _ _)
    · exact Prod.ext (h1.trans h2.symm) (hodd_inj r (by simpa using hEq))
  let b : Fin s → Fin M := fun x ↦ ⟨x.1, by omega⟩
  refine ⟨glueLadderMap hk (fun _ ↦ hℓ) b g, glueLadderMap_isHom hk (fun _ ↦ hℓ) ?_ ?_ ?_⟩
  · intro r; simp [g, col, oddColor, b]
  · intro r
    simp [g, col, oddColor, show ¬ (k - 2 < k - 3) by omega, show k - 2 ≠ k - 3 by omega, b]
  · intro r; rw [isHom_complete_right_iff]; intro e₀ he₀ x₁ hx₁ x₂ hx₂ hEq
    have hc := hg_inj r x₁ x₂ hEq
    have mem_check : ∀ (next : (Fin ℓ × Fin (k - 1)) ⊕ Unit) (i₀ : Fin ℓ),
        (col next).1 ≠ (decide (i₀.1 % 2 = 0)) →
        x₁ ∈ insert next (ladderRung k ℓ i₀) → x₂ ∈ insert next (ladderRung k ℓ i₀) →
        x₁ = x₂ := fun next i₀ hpar hx₁' hx₂' ↦ by
      rcases mem_insert.mp hx₁' with rfl | h1 <;> rcases mem_insert.mp hx₂' with rfl | h2
      · rfl
      · rcases mem_ladderRung_iff.mp h2 with ⟨j₂, rfl⟩
        exact absurd (congrArg Prod.fst hc) (by simp [col, hpar])
      · rcases mem_ladderRung_iff.mp h1 with ⟨j₁, rfl⟩
        exact absurd (congrArg Prod.fst hc) (by simp [col, hpar.symm])
      · rcases mem_ladderRung_iff.mp h1 with ⟨j₁, rfl⟩
        rcases mem_ladderRung_iff.mp h2 with ⟨j₂, rfl⟩
        exact congrArg (fun c ↦ Sum.inl (i₀, c)) (congrArg Prod.snd hc)
    rcases (mem_edges_ladder_iff (by omega) hℓ).mp he₀ with ⟨i, j, rfl⟩ | rfl
    · exact mem_check _ _ (by simp [col]; omega) hx₁ hx₂
    · exact mem_check _ _ (by simp [col]; omega) hx₁ hx₂

end GluedLadder

/-! ### 5. Glued Ladder-Zycles `GLZ^{(k)}(s, m, ℓ)` -/

section GluedLadderZycle

/-- Vertex type of `gluedLadderZycle k s m ℓ`: shared base `Fin s`, starting private vertices
`Fin (k - 3)` per pair `r`, and rung vertices `(i, j)` for the ladder and zycle pieces. -/
inductive GluedLadderZycleVertex (k s m ℓ : ℕ) : Type
  | base (x : Fin s)
  | startPriv (r : Fin (s.choose 2)) (j : Fin (k - 3))
  | rung (r : Fin (s.choose 2)) (i : Fin (m - 1) ⊕ Fin (ℓ - 1)) (j : Fin (k - 1))
  deriving DecidableEq, Fintype

/-- Canonical embedding of the `r`-th copy `ladderZycle k m ℓ` into `gluedLadderZycle k s m ℓ`,
gluing the last two vertices of its starting set onto the `r`-th pair in `Fin s`. -/
def ladderZycleEmbed (k s m ℓ : ℕ) (r : Fin (s.choose 2)) :
    ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) → GluedLadderZycleVertex k s m ℓ
  | (Sum.inl i, j) =>
    if hi : i.1 = 0 then
      if hj : j.1 < k - 3 then .startPriv r ⟨j.1, hj⟩
      else if j.1 = k - 3 then .base (pairEnum s r).1.1
      else .base (pairEnum s r).1.2
    else .rung r (Sum.inl ⟨i.1 - 1, by omega⟩) j
  | (Sum.inr i, j) => .rung r (Sum.inr i) j

/-- Definitional unfolding of `ladderZycleEmbed k s m ℓ r`. -/
lemma ladderZycleEmbed_def (k s m ℓ : ℕ) (r : Fin (s.choose 2)) :
    ladderZycleEmbed k s m ℓ r = fun p ↦ match p with
    | (Sum.inl i, j) =>
      if hi : i.1 = 0 then
        if hj : j.1 < k - 3 then .startPriv r ⟨j.1, hj⟩
        else if j.1 = k - 3 then .base (pairEnum s r).1.1
        else .base (pairEnum s r).1.2
      else .rung r (Sum.inl ⟨i.1 - 1, by omega⟩) j
    | (Sum.inr i, j) => .rung r (Sum.inr i) j := by rfl

/-- Image of a zycle vertex `(Sum.inr i, j)` under `ladderZycleEmbed`. -/
@[simp, grind =] lemma ladderZycleEmbed_inr (k s m ℓ : ℕ) (r : Fin (s.choose 2))
    (i : Fin (ℓ - 1)) (j : Fin (k - 1)) :
    ladderZycleEmbed k s m ℓ r (Sum.inr i, j) = .rung r (Sum.inr i) j := by rfl

/-- Image of a non-initial ladder vertex `(Sum.inl i, j)` (`0 < i.1`) under
`ladderZycleEmbed`. -/
lemma ladderZycleEmbed_inl_pos {k s m ℓ : ℕ} {r : Fin (s.choose 2)}
    {i : Fin m} {j : Fin (k - 1)} (hi : 0 < i.1) :
    ladderZycleEmbed k s m ℓ r (Sum.inl i, j) =
      .rung r (Sum.inl ⟨i.1 - 1, by omega⟩) j := by
  simp [ladderZycleEmbed_def, show i.1 ≠ 0 by omega]

/-- Image of a private starting-set vertex (`i.1 = 0`, `j.1 < k - 3`) under
`ladderZycleEmbed`. -/
lemma ladderZycleEmbed_inl_zero_lt {k s m ℓ : ℕ} {r : Fin (s.choose 2)}
    {i : Fin m} {j : Fin (k - 1)} (h0 : i.1 = 0) (hj : j.1 < k - 3) :
    ladderZycleEmbed k s m ℓ r (Sum.inl i, j) = .startPriv r ⟨j.1, hj⟩ := by
  rw [ladderZycleEmbed_def]; simp [h0, hj]

/-- Image of the `(k - 3)`-th starting-set vertex (`i.1 = 0`, `j.1 = k - 3`) under
`ladderZycleEmbed`. -/
lemma ladderZycleEmbed_inl_zero_fst {k s m ℓ : ℕ} {r : Fin (s.choose 2)}
    {i : Fin m} {j : Fin (k - 1)} (h0 : i.1 = 0) (hj : j.1 = k - 3) :
    ladderZycleEmbed k s m ℓ r (Sum.inl i, j) = .base (pairEnum s r).1.1 := by
  rw [ladderZycleEmbed_def]; simp [h0, hj]

/-- Image of the `(k - 2)`-th starting-set vertex (`i.1 = 0`, `j.1 = k - 2`) under
`ladderZycleEmbed`. -/
lemma ladderZycleEmbed_inl_zero_snd {k s m ℓ : ℕ} {r : Fin (s.choose 2)}
    {i : Fin m} {j : Fin (k - 1)} (hk : 3 ≤ k) (h0 : i.1 = 0) (hj : j.1 = k - 2) :
    ladderZycleEmbed k s m ℓ r (Sum.inl i, j) = .base (pairEnum s r).1.2 := by
  rw [ladderZycleEmbed_def]; simp [h0, show ¬ (j.1 < k - 3) by omega, show j.1 ≠ k - 3 by omega]

/-- For `3 ≤ k`, `ladderZycleEmbed k s m ℓ r` is injective. -/
theorem ladderZycleEmbed_injective {k s m ℓ : ℕ} (hk : 3 ≤ k) (r : Fin (s.choose 2)) :
    Function.Injective (ladderZycleEmbed k s m ℓ r) := by
  have hne : (pairEnum s r).1.1 ≠ (pairEnum s r).1.2 := (pairEnum s r).2.ne
  rintro ⟨i₁ | i₁, j₁⟩ ⟨i₂ | i₂, j₂⟩ hEq <;> dsimp only [ladderZycleEmbed] at hEq
  · by_cases hi1 : i₁.1 = 0 <;> by_cases hi2 : i₂.1 = 0 <;> simp only [hi1, hi2, ↓reduceDIte] at hEq
    · have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hj : j₁ = j₂ := by
        split_ifs at hEq <;>
          first
          | exact Fin.ext (by omega)
          | exact Fin.ext
              (by simpa using congrArg Fin.val (GluedLadderZycleVertex.startPriv.inj hEq).2)
          | exact absurd (GluedLadderZycleVertex.base.inj hEq) hne
          | exact absurd (GluedLadderZycleVertex.base.inj hEq).symm hne
      exact Prod.ext (congrArg Sum.inl (Fin.ext (by omega))) hj
    · split_ifs at hEq
    · split_ifs at hEq
    · rcases GluedLadderZycleVertex.rung.inj hEq with ⟨_, hi, hj⟩
      have hv := congrArg Fin.val (Sum.inl.inj hi); simp at hv
      exact Prod.ext (congrArg Sum.inl (Fin.ext (by omega))) hj
  · split_ifs at hEq; exact absurd (GluedLadderZycleVertex.rung.inj hEq).2.1 Sum.inl_ne_inr
  · split_ifs at hEq; exact absurd (GluedLadderZycleVertex.rung.inj hEq).2.1 Sum.inr_ne_inl
  · rcases GluedLadderZycleVertex.rung.inj hEq with ⟨_, hi, hj⟩
    exact Prod.ext (congrArg Sum.inr (Sum.inr.inj hi)) hj

/-- The glued ladder-zycle `GLZ^{(k)}(s, m, ℓ)` (empty when `k < 3`, `m = 0`, or `ℓ < 2`). -/
def gluedLadderZycle (k s m ℓ : ℕ) :
    UniformHypergraph k (GluedLadderZycleVertex k s m ℓ) where
  edges :=
    if 3 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ then
      (univ : Finset (Fin (s.choose 2))).biUnion fun r ↦
        (ladderZycle k m ℓ).edges.image (Finset.image (ladderZycleEmbed k s m ℓ r))
    else ∅
  edge_card e he := by
    split_ifs at he with h
    · simp only [mem_biUnion, mem_univ, true_and, mem_image] at he
      rcases he with ⟨r, e₀, he₀, rfl⟩
      rw [card_image_of_injective _ (ladderZycleEmbed_injective h.1 r),
        (ladderZycle k m ℓ).edge_card e₀ he₀]
    · simp at he

/-- Definitional unfolding of `(gluedLadderZycle k s m ℓ).edges`. -/
lemma gluedLadderZycle_def (k s m ℓ : ℕ) :
    (gluedLadderZycle k s m ℓ).edges =
      if 3 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ then
        (univ : Finset (Fin (s.choose 2))).biUnion fun r ↦
          (ladderZycle k m ℓ).edges.image (Finset.image (ladderZycleEmbed k s m ℓ r))
      else ∅ := by rfl

/-- Membership characterization for hyperedges of `gluedLadderZycle k s m ℓ`. -/
@[simp, grind =] lemma mem_edges_gluedLadderZycle_iff {k s m ℓ : ℕ}
    (hk : 3 ≤ k) (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ)
    {e : Finset (GluedLadderZycleVertex k s m ℓ)} :
    e ∈ (gluedLadderZycle k s m ℓ).edges ↔
      ∃ (r : Fin (s.choose 2)) (e₀ : Finset ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1))),
        e₀ ∈ (ladderZycle k m ℓ).edges ∧ e₀.image (ladderZycleEmbed k s m ℓ r) = e := by
  rw [gluedLadderZycle_def]; split_ifs with hh
  · simp only [mem_biUnion, mem_univ, true_and, mem_image]
  · exact absurd ⟨hk, hm, hℓ⟩ hh

/-- `gluedLadderZycle k s m ℓ` has no edges when `k < 3`, `m = 0`, or `ℓ < 2`. -/
lemma edges_gluedLadderZycle_eq_empty {k s m ℓ : ℕ} (h : ¬ (3 ≤ k ∧ 1 ≤ m ∧ 2 ≤ ℓ)) :
    (gluedLadderZycle k s m ℓ).edges = ∅ := by
  rw [gluedLadderZycle_def]; exact ite_eq_right_iff.mpr fun hh ↦ absurd hh h

/-- For `3 ≤ k`, `1 ≤ m`, and `2 ≤ ℓ`, `ladderZycleEmbed k s m ℓ r` embeds `ladderZycle k m ℓ`
into `gluedLadderZycle k s m ℓ`. -/
theorem ladderZycleEmbed_isEmbed {k s m ℓ : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ)
    (r : Fin (s.choose 2)) :
    (ladderZycle k m ℓ).IsEmbed (gluedLadderZycle k s m ℓ) (ladderZycleEmbed k s m ℓ r) :=
  isEmbed_iff.mpr ⟨ladderZycleEmbed_injective hk r, isHom_iff.mpr fun e he ↦
    (mem_edges_gluedLadderZycle_iff hk hm hℓ).mpr ⟨r, e, he, rfl⟩⟩

/-- Gluing a base map `b : Fin s → W` and per-pair ladder-zycle maps `g r` into a single map on
`GluedLadderZycleVertex k s m ℓ`. -/
def glueZycleMap {k s m ℓ : ℕ} {W : Type*} (hk : 3 ≤ k) (hm : 1 ≤ m) (b : Fin s → W)
    (g : Fin (s.choose 2) → ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) → W) :
    GluedLadderZycleVertex k s m ℓ → W
  | .base x => b x
  | .startPriv r j => g r (Sum.inl ⟨0, hm⟩, ⟨j.1, by omega⟩)
  | .rung r (Sum.inl i) j => g r (Sum.inl ⟨i.1 + 1, by omega⟩, j)
  | .rung r (Sum.inr i) j => g r (Sum.inr i, j)

/-- When each `g r` matches `b` on `(pairEnum s r).1.{1,2}`, `glueZycleMap hk hm b g` agrees
with `g r` along `ladderZycleEmbed k s m ℓ r`. -/
lemma glueZycleMap_comp_ladderZycleEmbed {k s m ℓ : ℕ} {W : Type*}
    (hk : 3 ≤ k) (hm : 1 ≤ m) {b : Fin s → W}
    {g : Fin (s.choose 2) → ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) → W}
    (hg1 : ∀ r, g r (Sum.inl ⟨0, hm⟩, ⟨k - 3, by omega⟩) = b (pairEnum s r).1.1)
    (hg2 : ∀ r, g r (Sum.inl ⟨0, hm⟩, ⟨k - 2, by omega⟩) = b (pairEnum s r).1.2)
    (r : Fin (s.choose 2)) (x : (Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) :
    glueZycleMap hk hm b g (ladderZycleEmbed k s m ℓ r x) = g r x := by
  rcases x with ⟨i | i, j⟩
  · have hjlt := j.isLt
    by_cases hi : i.1 = 0
    · by_cases hj1 : j.1 < k - 3
      · rw [show (Sum.inl i, j) = (Sum.inl ⟨0, hm⟩, ⟨j.1, hjlt⟩) from
          Prod.ext (congrArg Sum.inl (Fin.ext hi)) rfl, ladderZycleEmbed_inl_zero_lt rfl hj1]; rfl
      · by_cases hj2 : j.1 = k - 3
        · rw [show (Sum.inl i, j) = (Sum.inl ⟨0, hm⟩, ⟨k - 3, by omega⟩) from
            Prod.ext (congrArg Sum.inl (Fin.ext hi)) (Fin.ext hj2),
            ladderZycleEmbed_inl_zero_fst rfl rfl]
          exact (hg1 r).symm
        · have hj3 : j.1 = k - 2 := by omega
          rw [show (Sum.inl i, j) = (Sum.inl ⟨0, hm⟩, ⟨k - 2, by omega⟩) from
            Prod.ext (congrArg Sum.inl (Fin.ext hi)) (Fin.ext hj3),
            ladderZycleEmbed_inl_zero_snd hk rfl rfl]
          exact (hg2 r).symm
    · rw [ladderZycleEmbed_inl_pos (by omega)]; dsimp only [glueZycleMap]
      congr 1; exact Prod.ext (congrArg Sum.inl (Fin.ext (by dsimp; omega))) rfl
  · rfl

/-- If each `g r` is a homomorphism `ladderZycle k m ℓ → H` agreeing with `b` on the glued
vertices, then `glueZycleMap hk hm b g` is a homomorphism `gluedLadderZycle k s m ℓ → H`. -/
theorem glueZycleMap_isHom {k s m ℓ : ℕ} {W : Type*} [DecidableEq W]
    {H : UniformHypergraph k W} (hk : 3 ≤ k) (hm : 1 ≤ m) (hℓ : 2 ≤ ℓ) {b : Fin s → W}
    {g : Fin (s.choose 2) → ((Fin m ⊕ Fin (ℓ - 1)) × Fin (k - 1)) → W}
    (hg1 : ∀ r, g r (Sum.inl ⟨0, hm⟩, ⟨k - 3, by omega⟩) = b (pairEnum s r).1.1)
    (hg2 : ∀ r, g r (Sum.inl ⟨0, hm⟩, ⟨k - 2, by omega⟩) = b (pairEnum s r).1.2)
    (hhom : ∀ r, (ladderZycle k m ℓ).IsHom H (g r)) :
    (gluedLadderZycle k s m ℓ).IsHom H (glueZycleMap hk hm b g) := isHom_iff.mpr fun e he ↦ by
  rcases (mem_edges_gluedLadderZycle_iff hk hm hℓ).mp he with ⟨r, e₀, he₀, rfl⟩
  rw [image_image, show e₀.image (glueZycleMap hk hm b g ∘ ladderZycleEmbed k s m ℓ r) =
    e₀.image (g r) from image_congr fun x _ ↦ glueZycleMap_comp_ladderZycleEmbed hk hm hg1 hg2 r x]
  exact (isHom_iff.mp (hhom r)) e₀ he₀

/-- For `3 ≤ k`, `1 ≤ ℓ`, `1 ≤ i`, and `2 ≤ m`, there is a homomorphism
`uniformGluedLadder k s ℓ → gluedLadderZycle k s i m`. -/
theorem gluedLadder_isHom_gluedLadderZycle {k s ℓ i m : ℕ}
    (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) (hi : 1 ≤ i) (hm : 2 ≤ m) :
    ∃ φ : GluedLadderVertex k s (fun _ ↦ ℓ) → GluedLadderZycleVertex k s i m,
      (uniformGluedLadder k s ℓ).IsHom (gluedLadderZycle k s i m) φ := by
  obtain ⟨φ₀, hφ₀_hom, hφ₀_zero, _⟩ := ladder_isHom_ladderZycle (k := k) (by omega) hℓ hi hm
  let g (r : Fin (s.choose 2)) :
      ((Fin ℓ × Fin (k - 1)) ⊕ Unit) → GluedLadderZycleVertex k s i m :=
    fun x ↦ ladderZycleEmbed k s i m r (φ₀ x)
  refine ⟨glueLadderMap hk (fun _ ↦ hℓ) .base g, glueLadderMap_isHom hk (fun _ ↦ hℓ) ?_ ?_ ?_⟩
  · intro r; dsimp only [g]; rw [hφ₀_zero ⟨k - 3, by omega⟩]
    exact ladderZycleEmbed_inl_zero_fst rfl rfl
  · intro r; dsimp only [g]; rw [hφ₀_zero ⟨k - 2, by omega⟩]
    exact ladderZycleEmbed_inl_zero_snd hk rfl rfl
  · intro r; exact (isEmbed_iff.mp (ladderZycleEmbed_isEmbed hk hi hm r)).2.comp hφ₀_hom

end GluedLadderZycle

end Papers.arxiv_2506_03080
