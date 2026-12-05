module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.MainTransduction
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Non-Definability of Parity on Stars and Laminar Set Systems

This module proves the non-definability theorems of Section 4 (`main.tex:630-661`) and Section 1
(`main.tex:207-209`) of `arXiv:2512.02617`, together with an unconditional proof of Libkin's
parity non-definability theorem (Proposition 7.12, `main.tex:636`), via Venn-atom threshold
equivalence on stars.

## Main definitions

- `starCell`, `StarEqUpTo`: free-leaf Venn cells and threshold equivalence up to `t` on a star.
- `closeSetVar0WithColor`: converting a 1-set-variable formula into a 1-colour sentence.

## Main results

- `realize_iff_of_starEqUpTo`: `MSO`-invariance of `StarEqUpTo` at threshold `2 ^ φ.qRank`.
- `thm_no_even_leaf_stars` (§4 unnumbered, `main.tex:630-661`).
- `thm_no_even_laminar_stars` (§1 unnumbered, `main.tex:207-209`).
- `not_msoDefinable_even_emptyVocab` (Libkin Proposition 7.12, `main.tex:636`).
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Venn-Atom Threshold Equivalence on Stars & Non-Definability (`main.tex:630-661`) -/

/-- Free-leaf Venn cell of a star valuation `(v, V)` indexed by `c : Fin n → Bool`. -/
def starCell {V : Type u} [Fintype V] (T : RootedTree V) {m n : ℕ}
    (v : Fin m → V) (Vset : Fin n → Set V) (c : Fin n → Bool) : Set V :=
  {x : V | x ≠ T.root ∧ (∀ i : Fin m, v i ≠ x) ∧ ∀ j : Fin n, (x ∈ Vset j) ↔ c j = true}

/-- Threshold equivalence up to `t` between valuations `(v₁, V₁)` and `(v₂, V₂)` on a star `T`. -/
def StarEqUpTo {V : Type u} [Fintype V] (T : RootedTree V) (t : ℕ) {m n : ℕ}
    (v₁ v₂ : Fin m → V) (V₁ V₂ : Fin n → Set V) : Prop :=
  (∀ i : Fin m, v₁ i = T.root ↔ v₂ i = T.root) ∧
  (∀ j : Fin n, T.root ∈ V₁ j ↔ T.root ∈ V₂ j) ∧
  (∀ i₁ i₂ : Fin m, v₁ i₁ = v₁ i₂ ↔ v₂ i₁ = v₂ i₂) ∧
  (∀ (i : Fin m) (j : Fin n), v₁ i ∈ V₁ j ↔ v₂ i ∈ V₂ j) ∧
  (∀ c : Fin n → Bool, min (starCell T v₁ V₁ c).ncard t = min (starCell T v₂ V₂ c).ncard t)

private theorem StarEqUpTo.mono {V : Type u} [Fintype V] {T : RootedTree V} {t₁ t₂ : ℕ}
    (hle : t₂ ≤ t₁) {m n : ℕ} {v₁ v₂ : Fin m → V} {V₁ V₂ : Fin n → Set V}
    (h : StarEqUpTo T t₁ v₁ v₂ V₁ V₂) : StarEqUpTo T t₂ v₁ v₂ V₁ V₂ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun c ↦ ?_⟩
  have hc := h.2.2.2.2 c
  omega

private theorem StarEqUpTo.symm {V : Type u} [Fintype V] {T : RootedTree V} {t : ℕ}
    {m n : ℕ} {v₁ v₂ : Fin m → V} {V₁ V₂ : Fin n → Set V}
    (h : StarEqUpTo T t v₁ v₂ V₁ V₂) : StarEqUpTo T t v₂ v₁ V₂ V₁ :=
  ⟨fun i ↦ (h.1 i).symm, fun j ↦ (h.2.1 j).symm,
    fun i₁ i₂ ↦ (h.2.2.1 i₁ i₂).symm, fun i j ↦ (h.2.2.2.1 i j).symm,
    fun c ↦ (h.2.2.2.2 c).symm⟩

private theorem realize_congr_vec' {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) :
    φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

private theorem desc_iff_of_isStar {V : Type u} [Fintype V] {T : RootedTree V}
    (hstar : T.IsStar) (x y : V) : T.desc x y ↔ x = y ∨ y = T.root := by
  constructor
  · intro hxy
    by_cases hy : y = T.root
    · exact Or.inr hy
    · exact Or.inl (((T.isStar_iff.1 hstar) y hy).eq_of_desc hxy)
  · rintro (rfl | rfl)
    · exact T.desc_refl _
    · exact T.desc_root _

private theorem starEqUpTo_step_ex {V : Type u} [Fintype V] {T : RootedTree V} {t : ℕ}
    (ht : 1 ≤ t) {m n : ℕ} {v₁ v₂ : Fin m → V} {V₁ V₂ : Fin n → Set V}
    (h : StarEqUpTo T (2 * t) v₁ v₂ V₁ V₂) (a₁ : V) :
    ∃ a₂ : V, StarEqUpTo T t
      (Fin.snoc (α := fun _ ↦ V) v₁ a₁) (Fin.snoc (α := fun _ ↦ V) v₂ a₂) V₁ V₂ := by
  classical
  by_cases ha_root : a₁ = T.root
  · subst ha_root
    refine ⟨T.root, ?_, h.2.1, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last (α := fun _ ↦ V)]
      · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ V), h.1 k]
    · intro i₁ i₂
      refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
      · simp [Fin.snoc_last (α := fun _ ↦ V)]
      · intro k₂
        simp only [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V)]
        exact ⟨fun heq ↦ (h.1 k₂).1 heq.symm |>.symm, fun heq ↦ (h.1 k₂).2 heq.symm |>.symm⟩
      · intro k₁
        simp only [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V)]
        exact h.1 k₁
      · intro k₂ k₁
        simp only [Fin.snoc_castSucc (α := fun _ ↦ V)]
        exact h.2.2.1 k₁ k₂
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last (α := fun _ ↦ V), h.2.1 j]
      · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ V), h.2.2.2.1 k j]
    · intro c
      have heq1 : starCell T (Fin.snoc (α := fun _ ↦ V) v₁ T.root) V₁ c = starCell T v₁ V₁ c := by
        ext x
        simp only [starCell, Set.mem_ofPred_eq]
        refine and_congr_right fun hxr ↦ and_congr_left fun _ ↦ ?_
        constructor
        · intro hall i
          have := hall i.castSucc
          rwa [Fin.snoc_castSucc (α := fun _ ↦ V)] at this
        · intro hall i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last (α := fun _ ↦ V)]; exact Ne.symm hxr
          · intro k; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hall k
      have heq2 : starCell T (Fin.snoc (α := fun _ ↦ V) v₂ T.root) V₂ c = starCell T v₂ V₂ c := by
        ext x
        simp only [starCell, Set.mem_ofPred_eq]
        refine and_congr_right fun hxr ↦ and_congr_left fun _ ↦ ?_
        constructor
        · intro hall i
          have := hall i.castSucc
          rwa [Fin.snoc_castSucc (α := fun _ ↦ V)] at this
        · intro hall i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last (α := fun _ ↦ V)]; exact Ne.symm hxr
          · intro k; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hall k
      rw [heq1, heq2]
      have hc := h.2.2.2.2 c
      omega
  · by_cases ha_hit : ∃ i : Fin m, v₁ i = a₁
    · rcases ha_hit with ⟨i₀, rfl⟩
      refine ⟨v₂ i₀, ?_, h.2.1, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last (α := fun _ ↦ V), h.1 i₀]
        · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ V), h.1 k]
      · intro i₁ i₂
        refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
        · simp [Fin.snoc_last (α := fun _ ↦ V)]
        · intro k₂
          simp only [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact h.2.2.1 i₀ k₂
        · intro k₁
          simp only [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact h.2.2.1 k₁ i₀
        · intro k₂ k₁
          simp only [Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact h.2.2.1 k₁ k₂
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last (α := fun _ ↦ V), h.2.2.2.1 i₀ j]
        · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ V), h.2.2.2.1 k j]
      · intro c
        have heq1 : starCell T (Fin.snoc (α := fun _ ↦ V) v₁ (v₁ i₀)) V₁ c =
            starCell T v₁ V₁ c := by
          ext x
          simp only [starCell, Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
          constructor
          · intro hall i; simpa [Fin.snoc_castSucc (α := fun _ ↦ V)] using hall i.castSucc
          · intro hall i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last (α := fun _ ↦ V)]; exact hall i₀
            · intro k; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hall k
        have heq2 : starCell T (Fin.snoc (α := fun _ ↦ V) v₂ (v₂ i₀)) V₂ c =
            starCell T v₂ V₂ c := by
          ext x
          simp only [starCell, Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
          constructor
          · intro hall i; simpa [Fin.snoc_castSucc (α := fun _ ↦ V)] using hall i.castSucc
          · intro hall i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last (α := fun _ ↦ V)]; exact hall i₀
            · intro k; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hall k
        rw [heq1, heq2]
        have hc := h.2.2.2.2 c
        omega
    · push Not at ha_hit
      let c₀ : Fin n → Bool := fun j ↦ decide (a₁ ∈ V₁ j)
      have ha₁_mem : a₁ ∈ starCell T v₁ V₁ c₀ := by
        refine ⟨ha_root, ha_hit, fun j ↦ ?_⟩
        simp [c₀]
      have hpos1 : 0 < (starCell T v₁ V₁ c₀).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.2 ⟨a₁, ha₁_mem⟩
      have hpos2 : 0 < (starCell T v₂ V₂ c₀).ncard := by
        have hc := h.2.2.2.2 c₀
        omega
      obtain ⟨a₂, ha₂_mem⟩ := (Set.ncard_pos (Set.toFinite _)).1 hpos2
      refine ⟨a₂, ?_, h.2.1, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last (α := fun _ ↦ V), ha_root, ha₂_mem.1]
        · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ V), h.1 k]
      · intro i₁ i₂
        refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
        · simp [Fin.snoc_last (α := fun _ ↦ V)]
        · intro k₂
          simp only [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact ⟨fun heq ↦ (ha_hit k₂ heq.symm).elim, fun heq ↦ (ha₂_mem.2.1 k₂ heq.symm).elim⟩
        · intro k₁
          simp only [Fin.snoc_last (α := fun _ ↦ V), Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact ⟨fun heq ↦ (ha_hit k₁ heq).elim, fun heq ↦ (ha₂_mem.2.1 k₁ heq).elim⟩
        · intro k₂ k₁
          simp only [Fin.snoc_castSucc (α := fun _ ↦ V)]
          exact h.2.2.1 k₁ k₂
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last (α := fun _ ↦ V)]
          exact (ha₁_mem.2.2 j).trans (ha₂_mem.2.2 j).symm
        · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ V), h.2.2.2.1 k j]
      · intro c
        have hdiff1 : starCell T (Fin.snoc (α := fun _ ↦ V) v₁ a₁) V₁ c =
            starCell T v₁ V₁ c \ {a₁} := by
          ext x
          simp only [starCell, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hxr, hall, hc⟩
            refine ⟨⟨hxr, fun i ↦ ?_, hc⟩, ?_⟩
            · simpa [Fin.snoc_castSucc (α := fun _ ↦ V)] using hall i.castSucc
            · have := hall (Fin.last m)
              rw [Fin.snoc_last (α := fun _ ↦ V)] at this
              exact Ne.symm this
          · rintro ⟨⟨hxr, hall, hc⟩, hne⟩
            refine ⟨hxr, fun i ↦ ?_, hc⟩
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last (α := fun _ ↦ V)]; exact Ne.symm hne
            · intro k; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hall k
        have hdiff2 : starCell T (Fin.snoc (α := fun _ ↦ V) v₂ a₂) V₂ c =
            starCell T v₂ V₂ c \ {a₂} := by
          ext x
          simp only [starCell, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hxr, hall, hc⟩
            refine ⟨⟨hxr, fun i ↦ ?_, hc⟩, ?_⟩
            · simpa [Fin.snoc_castSucc (α := fun _ ↦ V)] using hall i.castSucc
            · have := hall (Fin.last m)
              rw [Fin.snoc_last (α := fun _ ↦ V)] at this
              exact Ne.symm this
          · rintro ⟨⟨hxr, hall, hc⟩, hne⟩
            refine ⟨hxr, fun i ↦ ?_, hc⟩
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last (α := fun _ ↦ V)]; exact Ne.symm hne
            · intro k; rw [Fin.snoc_castSucc (α := fun _ ↦ V)]; exact hall k
        rw [hdiff1, hdiff2]
        by_cases hcc : c = c₀
        · subst hcc
          rw [Set.ncard_sdiff_singleton_of_mem ha₁_mem,
              Set.ncard_sdiff_singleton_of_mem ha₂_mem]
          have hc := h.2.2.2.2 c₀
          omega
        · have hna₁ : a₁ ∉ starCell T v₁ V₁ c := by
            intro hmem
            apply hcc; funext j
            have h1 := (hmem.2.2 j).symm.trans (ha₁_mem.2.2 j)
            cases hcj : c j <;> cases hc0j : c₀ j <;> simp_all
          have hna₂ : a₂ ∉ starCell T v₂ V₂ c := by
            intro hmem
            apply hcc; funext j
            have h1 := (hmem.2.2 j).symm.trans (ha₂_mem.2.2 j)
            cases hcj : c j <;> cases hc0j : c₀ j <;> simp_all
          rw [Set.sdiff_singleton_eq_self hna₁, Set.sdiff_singleton_eq_self hna₂]
          have hc := h.2.2.2.2 c
          omega

private theorem starEqUpTo_step_exSet {V : Type u} [Fintype V] {T : RootedTree V} {t : ℕ}
    {m n : ℕ} {v₁ v₂ : Fin m → V} {V₁ V₂ : Fin n → Set V}
    (h : StarEqUpTo T (2 * t) v₁ v₂ V₁ V₂) (S₁ : Set V) :
    ∃ S₂ : Set V, StarEqUpTo T t v₁ v₂
      (Fin.snoc (α := fun _ ↦ Set V) V₁ S₁) (Fin.snoc (α := fun _ ↦ Set V) V₂ S₂) := by
  classical
  -- For each Venn cell `c`, choose a subset `A₂ c ⊆ starCell T v₂ V₂ c` realizing matching
  -- threshold counts `(p₂, n₂ - p₂)`.
  have hcell_split : ∀ c : Fin n → Bool,
      ∃ A₂ : Finset V, (A₂ : Set V) ⊆ starCell T v₂ V₂ c ∧
        min (starCell T v₁ V₁ c ∩ S₁).ncard t = min (A₂ : Set V).ncard t ∧
        min (starCell T v₁ V₁ c \ S₁).ncard t =
          min (starCell T v₂ V₂ c \ (A₂ : Set V)).ncard t := by
    intro c
    let C₁ := (starCell T v₁ V₁ c).toFinset
    let C₂ := (starCell T v₂ V₂ c).toFinset
    let p₁ := (starCell T v₁ V₁ c ∩ S₁).ncard
    let q₁ := (starCell T v₁ V₁ c \ S₁).ncard
    have hsum : p₁ + q₁ = C₁.card := by
      have hd : Disjoint (starCell T v₁ V₁ c ∩ S₁) (starCell T v₁ V₁ c \ S₁) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
      have hu : (starCell T v₁ V₁ c ∩ S₁) ∪ (starCell T v₁ V₁ c \ S₁) = starCell T v₁ V₁ c :=
        Set.inter_union_sdiff _ _
      rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu,
        Set.ncard_eq_toFinset_card']
    have hmin : min C₁.card (2 * t) = min C₂.card (2 * t) := by
      simpa [C₁, C₂, Set.ncard_eq_toFinset_card'] using h.2.2.2.2 c
    let p₂ : ℕ :=
      if C₁.card < 2 * t then p₁
      else if p₁ ≤ t then p₁
      else if q₁ ≤ t then C₂.card - q₁
      else t
    have hp₂_le : p₂ ≤ C₂.card := by
      dsimp only [p₂]
      split_ifs <;> omega
    obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hp₂_le
    refine ⟨A₂, fun x hx ↦ Set.mem_toFinset.1 (hA₂sub hx), ?_, ?_⟩
    · have hA₂ncard : (A₂ : Set V).ncard = p₂ := by
        rw [Set.ncard_coe_finset, hA₂card]
      rw [hA₂ncard]
      dsimp only [p₂]
      split_ifs <;> omega
    · have hdiff : (starCell T v₂ V₂ c \ (A₂ : Set V)).ncard = C₂.card - p₂ := by
        have hsub' : (A₂ : Set V) ⊆ starCell T v₂ V₂ c := fun x hx ↦ Set.mem_toFinset.1 (hA₂sub hx)
        rw [Set.ncard_sdiff hsub' (Set.toFinite _), Set.ncard_eq_toFinset_card',
          Set.ncard_coe_finset, hA₂card]
      rw [hdiff]
      dsimp only [p₂]
      split_ifs <;> omega
  choose A₂ hA₂sub hA₂in hA₂out using hcell_split
  let S₂ : Set V :=
    {x : V | (x = T.root ∧ T.root ∈ S₁) ∨
      (∃ i : Fin m, x = v₂ i ∧ v₁ i ∈ S₁) ∨
      (∃ c : Fin n → Bool, x ∈ (A₂ c : Set V))}
  have hS₂_root : T.root ∈ S₂ ↔ T.root ∈ S₁ := by
    simp only [S₂, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, h1⟩ | ⟨i, hr, h1⟩ | ⟨c, hc⟩)
      · exact h1
      · exact ((h.1 i).2 hr.symm) ▸ h1
      · exact ((hA₂sub c hc).1 rfl).elim
    · intro h1; exact Or.inl ⟨trivial, h1⟩
  have hS₂_pt : ∀ i : Fin m, v₂ i ∈ S₂ ↔ v₁ i ∈ S₁ := by
    intro i
    simp only [S₂, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hr, h1⟩ | ⟨j, hij, h1⟩ | ⟨c, hc⟩)
      · exact ((h.1 i).2 hr).symm ▸ h1
      · exact ((h.2.2.1 i j).2 hij).symm ▸ h1
      · exact ((hA₂sub c hc).2.1 i rfl).elim
    · intro h1; exact Or.inr (Or.inl ⟨i, rfl, h1⟩)
  have hS₂_cell : ∀ (c : Fin n → Bool) (x : V), x ∈ starCell T v₂ V₂ c →
      (x ∈ S₂ ↔ x ∈ (A₂ c : Set V)) := by
    intro c x hx
    simp only [S₂, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hr, _⟩ | ⟨i, hxi, _⟩ | ⟨c', hc'⟩)
      · exact (hx.1 hr).elim
      · exact (hx.2.1 i hxi.symm).elim
      · have hcc' : c' = c := by
          funext j
          have h1 := ((hA₂sub c' hc').2.2 j).symm.trans (hx.2.2 j)
          cases hc'j : c' j <;> cases hcj : c j <;> simp_all
        rwa [← hcc']
    · intro hxA; exact Or.inr (Or.inr ⟨c, hxA⟩)
  refine ⟨S₂, h.1, ?_, h.2.2.1, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last (α := fun _ ↦ Set V)]; exact hS₂_root.symm
    · intro k; simp only [Fin.snoc_castSucc (α := fun _ ↦ Set V)]; exact h.2.1 k
  · intro i j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last (α := fun _ ↦ Set V)]; exact (hS₂_pt i).symm
    · intro k; simp only [Fin.snoc_castSucc (α := fun _ ↦ Set V)]; exact h.2.2.2.1 i k
  · intro c'
    let c : Fin n → Bool := fun j ↦ c' j.castSucc
    cases hb : c' (Fin.last n) with
    | true =>
      have hc1 : starCell T v₁ (Fin.snoc (α := fun _ ↦ Set V) V₁ S₁) c' =
          starCell T v₁ V₁ c ∩ S₁ := by
        ext x
        simp only [starCell, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxr, hpt, hall⟩
          refine ⟨⟨hxr, hpt, fun j ↦ ?_⟩, ?_⟩
          · simpa [c, Fin.snoc_castSucc (α := fun _ ↦ Set V)] using hall j.castSucc
          · have := hall (Fin.last n)
            simpa [Fin.snoc_last (α := fun _ ↦ Set V), hb] using this
        · rintro ⟨⟨hxr, hpt, hall⟩, hxS⟩
          refine ⟨hxr, hpt, fun j ↦ ?_⟩
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last (α := fun _ ↦ Set V), hb, hxS]
          · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ Set V), c, hall k]
      have hc2 : starCell T v₂ (Fin.snoc (α := fun _ ↦ Set V) V₂ S₂) c' = (A₂ c : Set V) := by
        ext x
        simp only [starCell, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxr, hpt, hall⟩
          have hxcell : x ∈ starCell T v₂ V₂ c :=
            ⟨hxr, hpt, fun j ↦ by
              simpa [c, Fin.snoc_castSucc (α := fun _ ↦ Set V)] using hall j.castSucc⟩
          have hxS₂ : x ∈ S₂ := by
            have := hall (Fin.last n)
            simpa [Fin.snoc_last (α := fun _ ↦ Set V), hb] using this
          exact (hS₂_cell c x hxcell).1 hxS₂
        · intro hxA
          have hxcell := hA₂sub c hxA
          refine ⟨hxcell.1, hxcell.2.1, fun j ↦ ?_⟩
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last (α := fun _ ↦ Set V), hb, (hS₂_cell c x hxcell).2 hxA]
          · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ Set V), c, hxcell.2.2 k]
      rw [hc1, hc2]
      exact hA₂in c
    | false =>
      have hc1 : starCell T v₁ (Fin.snoc (α := fun _ ↦ Set V) V₁ S₁) c' =
          starCell T v₁ V₁ c \ S₁ := by
        ext x
        simp only [starCell, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxr, hpt, hall⟩
          refine ⟨⟨hxr, hpt, fun j ↦ ?_⟩, ?_⟩
          · simpa [c, Fin.snoc_castSucc (α := fun _ ↦ Set V)] using hall j.castSucc
          · have := hall (Fin.last n)
            simpa [Fin.snoc_last (α := fun _ ↦ Set V), hb] using this
        · rintro ⟨⟨hxr, hpt, hall⟩, hxS⟩
          refine ⟨hxr, hpt, fun j ↦ ?_⟩
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last (α := fun _ ↦ Set V), hb, hxS]
          · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ Set V), c, hall k]
      have hc2 : starCell T v₂ (Fin.snoc (α := fun _ ↦ Set V) V₂ S₂) c' =
          starCell T v₂ V₂ c \ (A₂ c : Set V) := by
        ext x
        simp only [starCell, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxr, hpt, hall⟩
          have hxcell : x ∈ starCell T v₂ V₂ c :=
            ⟨hxr, hpt, fun j ↦ by
              simpa [c, Fin.snoc_castSucc (α := fun _ ↦ Set V)] using hall j.castSucc⟩
          have hxS₂ : x ∉ S₂ := by
            have := hall (Fin.last n)
            simpa [Fin.snoc_last (α := fun _ ↦ Set V), hb] using this
          exact ⟨hxcell, fun hxA ↦ hxS₂ ((hS₂_cell c x hxcell).2 hxA)⟩
        · rintro ⟨hxcell, hxA⟩
          refine ⟨hxcell.1, hxcell.2.1, fun j ↦ ?_⟩
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last (α := fun _ ↦ Set V), hb, Bool.false_eq_true, iff_false]
            intro hxS₂; exact hxA ((hS₂_cell c x hxcell).1 hxS₂)
          · intro k; simp [Fin.snoc_castSucc (α := fun _ ↦ Set V), c, hxcell.2.2 k]
      rw [hc1, hc2]
      exact hA₂out c

/-- Fundamental threshold-equivalence invariance lemma on stars: two valuations on a star `T`
satisfying `StarEqUpTo T (2 ^ φ.qRank)` agree on every `{desc}`-formula `φ`. -/
theorem realize_iff_of_starEqUpTo {V : Type u} [Fintype V] {T : RootedTree V}
    (hstar : T.IsStar) {m n : ℕ} (φ : MSOFormula descVocab m n)
    {v₁ v₂ : Fin m → V} {V₁ V₂ : Fin n → Set V}
    (h : StarEqUpTo T (2 ^ φ.qRank) v₁ v₂ V₁ V₂) :
    φ.Realize T.toExtStructure v₁ V₁ ↔ φ.Realize T.toExtStructure v₂ V₂ := by
  induction φ with
  | eq x y => exact h.2.2.1 x y
  | mem x X => exact h.2.2.2.1 x X
  | rel R xs =>
    cases R
    change T.desc (v₁ (xs 0)) (v₁ (xs 1)) ↔ T.desc (v₂ (xs 0)) (v₂ (xs 1))
    rw [desc_iff_of_isStar hstar, desc_iff_of_isStar hstar]
    exact or_congr (h.2.2.1 (xs 0) (xs 1)) (h.1 (xs 1))
  | setPred P _ => exact nomatch P
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [MSOFormula.qRank_imp] at h
    have hq₁ : 2 ^ φ.qRank ≤ 2 ^ (max φ.qRank ψ.qRank) :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hq₂ : 2 ^ ψ.qRank ≤ 2 ^ (max φ.qRank ψ.qRank) :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    exact imp_congr (ih₁ (h.mono hq₁)) (ih₂ (h.mono hq₂))
  | ex φ ih =>
    simp only [MSOFormula.qRank_ex] at h
    have hq : 2 ^ (φ.qRank + 1) = 2 * 2 ^ φ.qRank := by ring
    have h2 : StarEqUpTo T (2 * 2 ^ φ.qRank) v₁ v₂ V₁ V₂ := hq ▸ h
    have ht : 1 ≤ 2 ^ φ.qRank := Nat.one_le_two_pow
    change (∃ a₁ : V, φ.Realize T.toExtStructure (Fin.snoc v₁ a₁) V₁) ↔
      (∃ a₂ : V, φ.Realize T.toExtStructure (Fin.snoc v₂ a₂) V₂)
    constructor
    · rintro ⟨a₁, ha₁⟩
      obtain ⟨a₂, ha₂⟩ := starEqUpTo_step_ex ht h2 a₁
      exact ⟨a₂, (ih ha₂).1 ha₁⟩
    · rintro ⟨a₂, ha₂⟩
      obtain ⟨a₁, ha₁⟩ := starEqUpTo_step_ex ht h2.symm a₂
      exact ⟨a₁, (ih ha₁.symm).2 ha₂⟩
  | exSet φ ih =>
    simp only [MSOFormula.qRank_exSet] at h
    have hq : 2 ^ (φ.qRank + 1) = 2 * 2 ^ φ.qRank := by ring
    have h2 : StarEqUpTo T (2 * 2 ^ φ.qRank) v₁ v₂ V₁ V₂ := hq ▸ h
    change (∃ S₁ : Set V, φ.Realize T.toExtStructure v₁ (Fin.snoc V₁ S₁)) ↔
      (∃ S₂ : Set V, φ.Realize T.toExtStructure v₂ (Fin.snoc V₂ S₂))
    constructor
    · rintro ⟨S₁, hS₁⟩
      obtain ⟨S₂, hS₂⟩ := starEqUpTo_step_exSet h2 S₁
      exact ⟨S₂, (ih hS₂).1 hS₁⟩
    · rintro ⟨S₂, hS₂⟩
      obtain ⟨S₁, hS₁⟩ := starEqUpTo_step_exSet h2.symm S₂
      exact ⟨S₁, (ih hS₁.symm).2 hS₂⟩

/-- **Theorem** (§4 unnumbered theorem, `main.tex:630-661`):
for any class `𝒯` of finite rooted trees containing arbitrarily large stars, there is no
`MSO`-formula `φ(X)` over `{desc}` defining even cardinality of leaf subsets `X` across all
trees in `𝒯`. -/
theorem thm_no_even_leaf_stars
    (𝒯 : ∀ (V : Type u) [Fintype V], RootedTree V → Prop)
    (hstars : ∀ N : ℕ, ∃ (V : Type u) (_ : Fintype V) (T : RootedTree V),
      𝒯 V T ∧ T.IsStar ∧ N ≤ ({v : V | T.IsLeaf v}).ncard) :
    ¬ ∃ φ : MSOFormula descVocab 0 1,
      ∀ (V : Type u) [Fintype V] (T : RootedTree V), 𝒯 V T →
        ∀ X : Set V, (∀ x ∈ X, T.IsLeaf x) →
          (φ.Realize T.toExtStructure Fin.elim0 ![X] ↔ Even X.ncard) := by
  classical
  rintro ⟨φ, hφ⟩
  let t : ℕ := 2 ^ φ.qRank
  have ht : 1 ≤ t := Nat.one_le_two_pow
  obtain ⟨V, hfin, T, hTmem, hstar, hcard⟩ := hstars (3 * t + 1)
  let leaves : Finset V := ({v : V | T.IsLeaf v}).toFinset
  have hleaves_card : 3 * t + 1 ≤ leaves.card := by
    simpa [leaves, Set.ncard_eq_toFinset_card'] using hcard
  have hroot_not_leaf : ¬ T.IsLeaf T.root := by
    intro hrl
    have hsub : leaves ⊆ {T.root} := by
      intro v hv
      have hvl : T.IsLeaf v := Set.mem_toFinset.1 hv
      have hvr : v = T.root := hrl.eq_of_desc (T.desc_root v)
      simp [hvr]
    have hle1 : leaves.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨X₁f, hX₁sub, hX₁card⟩ := Finset.exists_subset_card_eq (show 2 * t ≤ leaves.card by omega)
  obtain ⟨X₂f, hX₂sub, hX₂card⟩ :=
    Finset.exists_subset_card_eq (show 2 * t + 1 ≤ leaves.card by omega)
  let X₁ : Set V := (X₁f : Set V)
  let X₂ : Set V := (X₂f : Set V)
  have hX₁_leaf : ∀ x ∈ X₁, T.IsLeaf x := fun x hx ↦ Set.mem_toFinset.1 (hX₁sub hx)
  have hX₂_leaf : ∀ x ∈ X₂, T.IsLeaf x := fun x hx ↦ Set.mem_toFinset.1 (hX₂sub hx)
  have hX₁_nr : T.root ∉ X₁ := fun hr ↦ hroot_not_leaf (hX₁_leaf T.root hr)
  have hX₂_nr : T.root ∉ X₂ := fun hr ↦ hroot_not_leaf (hX₂_leaf T.root hr)
  have heq_up : StarEqUpTo T t Fin.elim0 Fin.elim0 ![X₁] ![X₂] := by
    refine ⟨fun i ↦ i.elim0, fun j ↦ by fin_cases j; simp [hX₁_nr, hX₂_nr],
      fun i _ ↦ i.elim0, fun i _ ↦ i.elim0, fun c ↦ ?_⟩
    cases hc : c 0 with
    | true =>
      have hc1 : starCell T Fin.elim0 ![X₁] c = X₁ := by
        ext x
        simp only [starCell, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, hall⟩; simpa [hc] using hall 0
        · intro hx
          refine ⟨fun hxr ↦ hX₁_nr (hxr ▸ hx), fun i ↦ i.elim0, fun j ↦ ?_⟩
          fin_cases j; simp [hc, hx]
      have hc2 : starCell T Fin.elim0 ![X₂] c = X₂ := by
        ext x
        simp only [starCell, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, hall⟩; simpa [hc] using hall 0
        · intro hx
          refine ⟨fun hxr ↦ hX₂_nr (hxr ▸ hx), fun i ↦ i.elim0, fun j ↦ ?_⟩
          fin_cases j; simp [hc, hx]
      rw [hc1, hc2, Set.ncard_coe_finset, Set.ncard_coe_finset, hX₁card, hX₂card]
      omega
    | false =>
      have hc1 : starCell T Fin.elim0 ![X₁] c = (leaves : Set V) \ X₁ := by
        ext x
        simp only [starCell, Set.mem_sdiff, Finset.mem_coe, leaves, Set.mem_toFinset,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxr, _, hall⟩
          exact ⟨(T.isStar_iff.1 hstar) x hxr, by simpa [hc] using hall 0⟩
        · rintro ⟨hxl, hnx⟩
          refine ⟨fun hxr ↦ hroot_not_leaf (hxr ▸ hxl), fun i ↦ i.elim0, fun j ↦ ?_⟩
          fin_cases j; simp [hc, hnx]
      have hc2 : starCell T Fin.elim0 ![X₂] c = (leaves : Set V) \ X₂ := by
        ext x
        simp only [starCell, Set.mem_sdiff, Finset.mem_coe, leaves, Set.mem_toFinset,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hxr, _, hall⟩
          exact ⟨(T.isStar_iff.1 hstar) x hxr, by simpa [hc] using hall 0⟩
        · rintro ⟨hxl, hnx⟩
          refine ⟨fun hxr ↦ hroot_not_leaf (hxr ▸ hxl), fun i ↦ i.elim0, fun j ↦ ?_⟩
          fin_cases j; simp [hc, hnx]
      rw [hc1, hc2,
        Set.ncard_sdiff (Finset.coe_subset.2 hX₁sub) (Set.toFinite _),
        Set.ncard_sdiff (Finset.coe_subset.2 hX₂sub) (Set.toFinite _),
        Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset, hX₁card, hX₂card]
      omega
  have hiff := realize_iff_of_starEqUpTo hstar φ heq_up
  have h1 := hφ V T hTmem X₁ hX₁_leaf
  have h2 := hφ V T hTmem X₂ hX₂_leaf
  have hev1 : Even X₁.ncard := by
    rw [Set.ncard_coe_finset, hX₁card]; exact ⟨t, by ring⟩
  have hodd2 : ¬ Even X₂.ncard := by
    rw [Set.ncard_coe_finset, hX₂card, Nat.even_iff]; omega
  exact hodd2 (h2.1 (hiff.1 (h1.2 hev1)))

/-! ### Non-Definability on Laminar Set Systems (`main.tex:207-209`) & Libkin Prop 7.12 -/

/-- Convert any `{SET}`-formula `φ(X)` into a sentence over `setVocab.addColors 1` evaluating `φ`
on the single colour predicate `col 0`. -/
def closeSetVar0WithColor {L : ExtVocab} (φ : MSOFormula L 0 1) :
    MSOSentence (L.addColors 1) :=
  .exSet (.and
    (.all (.iff (.mem 0 0) (.rel (.col 0) ![0])))
    (φ.mapVocab (VocabHom.toAddColors L 1)))

private theorem models_closeSetVar0WithColor {L : ExtVocab} (A : ExtStructure.{u} L)
    (X : Set A.Univ) (φ : MSOFormula L 0 1) :
    (closeSetVar0WithColor φ).Models (A.withColors ![X]) ↔ φ.Realize A Fin.elim0 ![X] := by
  simp only [MSOFormula.models_iff_realize, closeSetVar0WithColor, MSOFormula.realize_exSet,
    MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_iff, MSOFormula.realize_mem]
  have hcol : ∀ (Y : Set A.Univ),
      (∀ x : A.Univ,
        (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
          Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 Y 0) ↔
        (A.withColors ![X]).relMap (.col 0)
          (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x ∘ ![0])) ↔ Y = X := by
    intro Y
    have hx : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x :=
      fun x ↦ Fin.snoc_last (α := fun _ ↦ A.Univ) x Fin.elim0
    have hY : Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 Y 0 = Y :=
      Fin.snoc_last (α := fun _ ↦ Set A.Univ) Y Fin.elim0
    constructor
    · intro hall
      ext x
      have := hall x
      change (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
        Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 Y 0) ↔
        Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈ X at this
      rwa [hx, hY] at this
    · rintro rfl x
      change (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈
        Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 Y 0) ↔
        Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 ∈ Y
      rw [hx, hY]
  change (∃ Y : Set A.Univ, _) ↔ φ.Realize A Fin.elim0 ![X]
  constructor
  · rintro ⟨Y, hYeq, hφ⟩
    have hEq : Y = X := (hcol Y).1 hYeq
    subst hEq
    have hlift := (realize_mapVocab_toAddColors A ![Y] φ Fin.elim0
      (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 Y)).1 hφ
    have hvec : Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 Y = ![Y] := by
      funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Set A.Univ) Y Fin.elim0
    exact (realize_congr_vec' A φ rfl hvec).1 hlift
  · intro hφ
    refine ⟨X, (hcol X).2 rfl, ?_⟩
    refine (realize_mapVocab_toAddColors A ![X] φ Fin.elim0
      (Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 X)).2 ?_
    have hvec : Fin.snoc (α := fun _ ↦ Set A.Univ) Fin.elim0 X = ![X] := by
      funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Set A.Univ) X Fin.elim0
    exact (realize_congr_vec' A φ rfl hvec).2 hφ

/-- **Theorem** (§1 unnumbered theorem, `main.tex:207-209`):
for any class `𝒞` of finite laminar set systems whose laminar trees contain arbitrarily large
stars, there is no `MSO`-formula `φ(X)` over `{SET}` defining even subset cardinality across `𝒞`. -/
theorem thm_no_even_laminar_stars
    (𝒞 : ∀ (U : Type u) [Fintype U] [DecidableEq U], LaminarSystem U → Prop)
    (hstars : ∀ N : ℕ, ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (L : LaminarSystem U),
      𝒞 U L ∧ L.laminarTree.IsStar ∧ N ≤ Fintype.card U) :
    ¬ ∃ φ : MSOFormula setVocab 0 1,
      ∀ (U : Type u) [Fintype U] [DecidableEq U] (L : LaminarSystem U), 𝒞 U L →
        ∀ X : Set U, φ.Realize L.toExtStructure Fin.elim0 ![X] ↔ Even X.ncard := by
  rintro ⟨φ, hφ⟩
  -- Pull `closeSetVar0WithColor φ` back through `backwardsDirectionInterpWithColor`.
  let τ : MSOTransduction (descVocab.addColors 1) (setVocab.addColors 1) :=
    MSOTransduction.single (.interpretation backwardsDirectionInterpWithColor)
  obtain ⟨ψ_col, hψ_col⟩ := thm_backwards_translation τ (closeSetVar0WithColor φ)
  let ψ : MSOFormula descVocab 0 1 := MSOFormula.toUnarySetPred ψ_col
  -- Apply `thm_no_even_leaf_stars` to the class of laminar trees of systems in `𝒞`.
  let 𝒯 : ∀ (V : Type u) [Fintype V], RootedTree V → Prop :=
    fun V _ T ↦ ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (L : LaminarSystem U),
      𝒞 U L ∧ Nonempty (ExtIso L.laminarTree.toExtStructure T.toExtStructure)
  apply thm_no_even_leaf_stars 𝒯
  · intro N
    obtain ⟨U, hfin, hdec, L, hCL, hstar, hcard⟩ := hstars N
    refine ⟨L.Node, inferInstance, L.laminarTree,
      ⟨U, hfin, hdec, L, hCL, ⟨ExtIso.refl _⟩⟩, hstar, ?_⟩
    have hleaves : {v : L.Node | L.laminarTree.IsLeaf v} = Set.range L.leafEmb := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range, L.isLeaf_laminarTree_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩, fun ⟨u, hu⟩ ↦ ⟨u, hu.symm⟩⟩
    rw [hleaves, Set.ncard_range_of_injective L.leafEmb.injective, Nat.card_eq_fintype_card]
    exact hcard
  · refine ⟨ψ, fun V _ T hT Y hYleaf ↦ ?_⟩
    rcases hT with ⟨U, hfin, hdec, L, hCL, ⟨eIso⟩⟩
    let _ : Fintype U := hfin
    let _ : DecidableEq U := hdec
    -- Pull `Y` across `eIso` to a leaf subset `Y_L = L.leafEmb '' X` of `L.laminarTree`.
    let Y_L : Set L.Node := eIso.toEquiv.symm '' Y
    have hYL_leaf : ∀ b ∈ Y_L, L.laminarTree.IsLeaf b := by
      rintro b ⟨y, hy, rfl⟩
      refine L.laminarTree.isLeaf_iff.2 fun z hzb ↦ ?_
      have hdesc : T.desc (eIso.toEquiv z) y := by
        have hrel := (eIso.map_rel .desc ![z, eIso.toEquiv.symm y]).2 hzb
        change T.desc (eIso.toEquiv z) (eIso.toEquiv (eIso.toEquiv.symm y)) at hrel
        simpa using hrel
      have heq : eIso.toEquiv z = y := (hYleaf y hy).eq_of_desc hdesc
      exact eIso.toEquiv.injective (by simpa using heq)
    let X : Set U := {u : U | L.leafEmb u ∈ Y_L}
    have hYL_eq : Y_L = L.leafEmb '' X := by
      ext b
      constructor
      · intro hb
        rcases (L.isLeaf_laminarTree_iff b).1 (hYL_leaf b hb) with ⟨u, rfl⟩
        exact ⟨u, hb, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact hu
    have hψ_iso : ψ.Realize T.toExtStructure Fin.elim0 ![Y] ↔
        ψ.Realize L.laminarTree.toExtStructure Fin.elim0 ![Y_L] := by
      have h := MSOFormula.realize_iff_of_iso eIso ψ Fin.elim0 ![Y_L]
      have hv : eIso.toEquiv ∘ (Fin.elim0 : Fin 0 → L.Node) = Fin.elim0 := by
        funext i; exact i.elim0
      have hV : (fun j : Fin 1 ↦ eIso.toEquiv '' (![Y_L] j)) = ![Y] := by
        funext j; fin_cases j
        ext y
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hy; exact ⟨eIso.toEquiv.symm y, ⟨y, hy, rfl⟩, by simp⟩
      exact (realize_congr_vec' T.toExtStructure ψ hv.symm hV.symm).trans h
    have hyl_vec : ψ.Realize L.laminarTree.toExtStructure Fin.elim0 ![Y_L] ↔
        ψ.Realize L.laminarTree.toExtStructure Fin.elim0 ![L.leafEmb '' X] :=
      realize_congr_vec' L.laminarTree.toExtStructure ψ rfl (congrArg (fun S ↦ ![S]) hYL_eq)
    have h1 : ψ.Realize L.laminarTree.toExtStructure Fin.elim0 ![L.leafEmb '' X] ↔
        ψ_col.Models (L.laminarTree.toExtStructure.withColors ![L.leafEmb '' X]) :=
      MSOFormula.realize_toUnarySetPred L.laminarTree.toExtStructure ψ_col (L.leafEmb '' X)
    have h2 : ψ_col.Models (L.laminarTree.toExtStructure.withColors ![L.leafEmb '' X]) ↔
        (closeSetVar0WithColor φ).Models
          (backwardsDirectionInterpWithColor.apply
            (L.laminarTree.toExtStructure.withColors ![L.leafEmb '' X])) := by
      rw [hψ_col]
      simp [τ, MSOTransduction.relates_single]
    have h3 : (closeSetVar0WithColor φ).Models
          (backwardsDirectionInterpWithColor.apply
            (L.laminarTree.toExtStructure.withColors ![L.leafEmb '' X])) ↔
        (closeSetVar0WithColor φ).Models (L.toExtStructure.withColors ![X]) :=
      MSOFormula.models_iff_of_iso (backwardsDirectionWithColorIso L X) _
    have h4 : (closeSetVar0WithColor φ).Models (L.toExtStructure.withColors ![X]) ↔
        φ.Realize L.toExtStructure Fin.elim0 ![X] :=
      models_closeSetVar0WithColor L.toExtStructure X φ
    have hcard_eq : X.ncard = Y.ncard := by
      rw [← Set.ncard_image_of_injective X L.leafEmb.injective, ← hYL_eq]
      exact Set.ncard_image_of_injective Y eIso.toEquiv.symm.injective
    exact hψ_iso.trans (hyl_vec.trans (h1.trans (h2.trans (h3.trans (h4.trans
      ((hφ U L hCL X).trans (by rw [hcard_eq])))))))

/-- The pure-set extended structure on a finite type `U` over the empty vocabulary `emptyVocab`. -/
@[expose] def emptyStruct (U : Type u) [Fintype U] : ExtStructure.{u} emptyVocab where
  Univ := U
  fintypeUniv := inferInstance
  relMap R := nomatch R
  setPredMap P := nomatch P

/-- **Libkin Proposition 7.12** (`main.tex:636`):
even cardinality is not `MSO`-definable on the class of all finite sets over the empty
vocabulary. -/
theorem not_msoDefinable_even_emptyVocab :
    ¬ ∃ φ : MSOFormula emptyVocab 0 1,
      ∀ (U : Type u) [Fintype U] (X : Set U),
        φ.Realize (emptyStruct U) Fin.elim0 ![X] ↔ Even X.ncard := by
  rintro ⟨φ, hφ⟩
  -- Lift `φ` into a `{SET}`-formula over `setVocab` via `emptyVocab → setVocab`.
  let ιSet : VocabHom emptyVocab setVocab :=
    { rel := fun R ↦ nomatch R
      setPred := fun P ↦ nomatch P }
  let φSet : MSOFormula setVocab 0 1 := φ.mapVocab ιSet
  have hreal : ∀ (U : Type u) [Fintype U] [DecidableEq U] (L : LaminarSystem U) (X : Set U),
      φSet.Realize L.toExtStructure Fin.elim0 ![X] ↔
        φ.Realize (emptyStruct U) Fin.elim0 ![X] := by
    intro U _ _ L X
    have hgen : ∀ {m n : ℕ} (ψ : MSOFormula emptyVocab m n)
        (v : Fin m → U) (V : Fin n → Set U),
        (ψ.mapVocab ιSet).Realize L.toExtStructure v V ↔
          ψ.Realize (emptyStruct U) v V := by
      intro m n ψ
      induction ψ with
      | eq x y => intro _ _; rfl
      | mem x Y => intro _ _; rfl
      | rel R _ => exact nomatch R
      | setPred P _ => exact nomatch P
      | falsum => intro _ _; rfl
      | imp _ _ ih₁ ih₂ => intro v V; exact imp_congr (ih₁ v V) (ih₂ v V)
      | ex _ ih => intro v V; exact exists_congr fun a ↦ ih (Fin.snoc v a) V
      | exSet _ ih => intro v V; exact exists_congr fun S ↦ ih v (Fin.snoc V S)
    exact hgen φ Fin.elim0 ![X]
  -- Apply `thm_no_even_laminar_stars` to the class of all star laminar systems `{U} ∪ {{u}}`.
  apply thm_no_even_laminar_stars (fun _ _ _ _ ↦ True)
  · intro N
    let U := ULift.{u} (Fin (N + 2))
    let ℱ : Finset (Finset U) := insert Finset.univ (Finset.univ.image fun u : U ↦ ({u} : Finset U))
    let L : LaminarSystem U :=
      { family := ℱ
        univ_mem := Finset.mem_insert_self _ _
        nonempty_of_mem := fun F hF ↦ by
          rcases Finset.mem_insert.1 hF with rfl | hmem
          · exact ⟨ULift.up 0, Finset.mem_univ _⟩
          · rcases Finset.mem_image.1 hmem with ⟨u, _, rfl⟩
            exact Finset.singleton_nonempty u
        singleton_mem := fun u ↦
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        laminar := fun F₁ hF₁ F₂ hF₂ ↦ by
          rw [Finset.nestedOrDisjoint_def]
          rcases Finset.mem_insert.1 hF₁ with rfl | hm₁
          · exact Or.inr (Or.inl (Finset.subset_univ _))
          · rcases Finset.mem_insert.1 hF₂ with rfl | hm₂
            · exact Or.inl (Finset.subset_univ _)
            · rcases Finset.mem_image.1 hm₁ with ⟨u₁, _, rfl⟩
              rcases Finset.mem_image.1 hm₂ with ⟨u₂, _, rfl⟩
              by_cases hu : u₁ = u₂
              · subst hu; exact Or.inl (Finset.Subset.refl _)
              · exact Or.inr (Or.inr (Finset.disjoint_singleton.2 hu)) }
    refine ⟨U, inferInstance, inferInstance, L, trivial, ?_, ?_⟩
    · rw [RootedTree.isStar_iff]
      intro x hx
      rcases Finset.mem_insert.1 x.2 with hxu | hmem
      · exfalso
        exact hx (Subtype.ext hxu)
      · rcases Finset.mem_image.1 hmem with ⟨u, _, hxu⟩
        have hxleaf : x = L.leafEmb u := Subtype.ext hxu.symm
        exact hxleaf ▸ L.isLeaf_leafEmb u
    · simp [U]
  · refine ⟨φSet, fun U _ _ L _ X ↦ ?_⟩
    rw [hreal U L X]
    exact hφ U X

end Papers.arxiv_2512_02617
