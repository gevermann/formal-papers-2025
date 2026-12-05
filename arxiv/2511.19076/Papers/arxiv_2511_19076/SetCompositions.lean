module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matjaž Konvalinka, T. Kyle Petersen, "The
   Eulerian numbers can D.I.E", arXiv:2511.19076, https://arxiv.org/abs/2511.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19076.Basic
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set Compositions and Ordered Stirling Numbers

Formalizes the set-composition carrier and ordered Stirling number enumeration from Section 2.1 of
Konvalinka and Petersen, *The Eulerian numbers can D.I.E.* (`arXiv:2511.19076`, `sec:topology`):
- Set compositions `SetComposition n i` of `Fin n` into `i` nonempty blocks, represented in
  canonical barred-permutation form (listing each block in increasing order with bars separating
  consecutive blocks).
- Canonical bijection `setCompositionEquivOrderedFinpartition` with ordered `Finpartition`s of
  `Finset.univ : Finset (Fin n)` into `i` parts (`1 ≤ n`).
- Enumeration `card_setComposition`: for `1 ≤ n`, the number of set compositions of `Fin n` into
  `i` nonempty blocks equals $\genfrac{\{}{\}}{0pt}{}{n}{i} i!$.

## Main declarations

- `Papers.«arxiv-2511.19076».SetComposition`: set compositions of `Fin n` into `i` blocks.
- `Papers.«arxiv-2511.19076».SetComposition.blockIdx`,
  `Papers.«arxiv-2511.19076».SetComposition.block`: block index and `b`-th block subset.
- `Papers.«arxiv-2511.19076».setCompositionEquivOrderedFinpartition`,
  `Papers.«arxiv-2511.19076».card_setComposition`: bijection with ordered `Finpartition`s and
  ordered Stirling count $\genfrac{\{}{\}}{0pt}{}{n}{i} i!$.

## Source correspondence

Compiled source `EulerianDIE_arxiv.tex` (`arXiv:2511.19076`):
- Set compositions and ordered Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n}{k} k!$ (Section 2.1,
  lines 398–408): `SetComposition`, `setCompositionEquivOrderedFinpartition`,
  `card_setComposition`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19076

open scoped Finset

/-- A set composition (ordered set partition) of `Fin n` into `i` nonempty blocks, encoded in
canonical barred-permutation form by a permutation `perm : Equiv.Perm (Fin n)` (listing each block
in increasing order) and a subset `bars : Finset (Fin (n - 1))` of block-divider positions
containing `descents perm` with `bars.card + 1 = i`. -/
@[ext]
structure SetComposition (n i : ℕ) where
  /-- The underlying permutation obtained by listing elements within each block increasingly. -/
  perm : Equiv.Perm (Fin n)
  /-- The set of adjacent gap positions separating consecutive blocks. -/
  bars : Finset (Fin (n - 1))
  /-- Every descent of `perm` must be separated by a bar. -/
  descents_subset : descents perm ⊆ bars
  /-- The number of blocks `bars.card + 1` equals `i`. -/
  blocks_eq : bars.card + 1 = i

noncomputable instance instFintypeSetComposition (n i : ℕ) : Fintype (SetComposition n i) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _)
    { toFun := fun p :
          {p : Equiv.Perm (Fin n) × Finset (Fin (n - 1)) //
            descents p.1 ⊆ p.2 ∧ p.2.card + 1 = i} ↦
        { perm := p.1.1
          bars := p.1.2
          descents_subset := p.2.1
          blocks_eq := p.2.2 }
      invFun := fun γ ↦ ⟨(γ.perm, γ.bars), γ.descents_subset, γ.blocks_eq⟩
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun γ ↦ by ext <;> rfl }

/-- The block index `0 ≤ blockIdx γ a < i` of position `a : Fin n` in `γ : SetComposition n i`,
counting how many bars lie strictly to the left of position `a`. -/
def SetComposition.blockIdx {n i : ℕ} (γ : SetComposition n i) (a : Fin n) : Fin i :=
  ⟨#(γ.bars.filter fun r : Fin (n - 1) ↦ (r : ℕ) < a), by
    have hle : #(γ.bars.filter fun r : Fin (n - 1) ↦ (r : ℕ) < a) ≤ γ.bars.card :=
      Finset.card_filter_le _ _
    have := γ.blocks_eq
    omega⟩

private lemma setComp_blockIdx_step {n i : ℕ} (γ : SetComposition n i) (r : Fin (n - 1)) :
    (γ.blockIdx (posRight r) : ℕ) =
      (γ.blockIdx (posLeft r) : ℕ) + if r ∈ γ.bars then 1 else 0 := by
  have hL : (γ.blockIdx (posLeft r) : ℕ) =
      #(γ.bars.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r) := by
    simp only [SetComposition.blockIdx, val_posLeft]
    congr 1
  have hR : (γ.blockIdx (posRight r) : ℕ) =
      #(γ.bars.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r + 1) := by
    simp only [SetComposition.blockIdx, val_posRight]
    congr 1
  have hfilt :
      (γ.bars.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r + 1) =
        (γ.bars.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r) ∪
          (γ.bars.filter fun s : Fin (n - 1) ↦ s = r) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hs, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Or.inl ⟨hs, hlt'⟩
      · exact Or.inr ⟨hs, Fin.ext heq⟩
    · rcases h with ⟨hs, hlt⟩ | ⟨hs, rfl⟩
      · exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
      · exact ⟨hs, Nat.lt_succ_self _⟩
  have hdisj :
      Disjoint (γ.bars.filter fun s : Fin (n - 1) ↦ (s : ℕ) < r)
        (γ.bars.filter fun s : Fin (n - 1) ↦ s = r) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by subst h2; omega
  have hsing :
      #(γ.bars.filter fun s : Fin (n - 1) ↦ s = r) = if r ∈ γ.bars then 1 else 0 := by
    by_cases hr : r ∈ γ.bars
    · have heq : (γ.bars.filter fun s : Fin (n - 1) ↦ s = r) = {r} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hr, rfl⟩⟩
      rw [heq, Finset.card_singleton, ite_eq_left hr]
    · have hemp : (γ.bars.filter fun s : Fin (n - 1) ↦ s = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hs hsr
        exact hr (hsr ▸ hs)
      rw [hemp, Finset.card_empty, ite_eq_right hr]
  rw [hR, hL, hfilt, Finset.card_union_of_disjoint hdisj, hsing]

private lemma setComp_blockIdx_mono {n i : ℕ} (γ : SetComposition n i) :
    Monotone (fun a : Fin n ↦ (γ.blockIdx a : ℕ)) := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing a b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have ha1 : (a : ℕ) + 1 < n := by omega
    let a' : Fin n := ⟨a + 1, ha1⟩
    have hstep := setComp_blockIdx_step γ ⟨a, by omega⟩
    have hle1 : (γ.blockIdx a : ℕ) ≤ (γ.blockIdx a' : ℕ) := by
      change (γ.blockIdx (posLeft ⟨a, by omega⟩) : ℕ) ≤ (γ.blockIdx (posRight ⟨a, by omega⟩) : ℕ)
      omega
    exact hle1.trans (ih (Fin.le_def.mpr (by dsimp [a']; omega)) (by dsimp [a']; omega))

private lemma setComp_perm_strictMono_of_blockIdx_eq {n i : ℕ} (γ : SetComposition n i)
    {a b : Fin n} (hab : a < b) (hblk : γ.blockIdx a = γ.blockIdx b) :
    γ.perm a < γ.perm b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
  induction d generalizing a b with
  | zero =>
    have hr_lt : (a : ℕ) < n - 1 := by omega
    let r : Fin (n - 1) := ⟨a, hr_lt⟩
    have ha_eq : a = posLeft r := rfl
    have hb_eq : b = posRight r := Fin.ext (by simp [r]; omega)
    have hstep := setComp_blockIdx_step γ r
    rw [← ha_eq, ← hb_eq, hblk] at hstep
    have hr_not : r ∉ γ.bars := by
      intro hr_in
      rw [ite_eq_left hr_in] at hstep
      omega
    have hr_not_des : r ∉ descents γ.perm := fun hdes ↦ hr_not (γ.descents_subset hdes)
    rw [mem_descents_iff, not_lt] at hr_not_des
    rw [ha_eq, hb_eq]
    exact lt_of_le_of_ne hr_not_des (γ.perm.injective.ne (by simp [Fin.ext_iff]))
  | succ d ih =>
    have ha1 : (a : ℕ) + 1 < n := by omega
    let a' : Fin n := ⟨a + 1, ha1⟩
    have hmono1 : (γ.blockIdx a : ℕ) ≤ (γ.blockIdx a' : ℕ) :=
      setComp_blockIdx_mono γ (Fin.le_def.mpr (by dsimp [a']; omega))
    have hmono2 : (γ.blockIdx a' : ℕ) ≤ (γ.blockIdx b : ℕ) :=
      setComp_blockIdx_mono γ (Fin.le_def.mpr (by dsimp [a']; omega))
    have heq_a' : γ.blockIdx a = γ.blockIdx a' := Fin.ext (by
      have := congrArg Fin.val hblk; omega)
    have hlt1 : γ.perm a < γ.perm a' := by
      have hr_lt : (a : ℕ) < n - 1 := by omega
      let r : Fin (n - 1) := ⟨a, hr_lt⟩
      have hstep := setComp_blockIdx_step γ r
      have ha_eq : a = posLeft r := rfl
      have ha'_eq : a' = posRight r := Fin.ext (by simp [r, a'])
      rw [← ha_eq, ← ha'_eq, heq_a'] at hstep
      have hr_not : r ∉ γ.bars := by
        intro hr_in; rw [ite_eq_left hr_in] at hstep; omega
      have hr_not_des : r ∉ descents γ.perm := fun hdes ↦ hr_not (γ.descents_subset hdes)
      rw [mem_descents_iff, not_lt] at hr_not_des
      rw [ha_eq, ha'_eq]
      exact lt_of_le_of_ne hr_not_des (γ.perm.injective.ne (by simp [Fin.ext_iff]))
    exact hlt1.trans (ih (Fin.lt_def.mpr (by dsimp [a']; omega)) (heq_a'.symm.trans hblk)
      (by dsimp [a']; omega))

private lemma setComp_blockIdx_surjective {n i : ℕ} (hn : 1 ≤ n) (γ : SetComposition n i) :
    Function.Surjective γ.blockIdx := by
  intro b
  obtain ⟨m, hm⟩ : ∃ m, (b : ℕ) = m := ⟨b, rfl⟩
  induction m generalizing b with
  | zero =>
    refine ⟨⟨0, hn⟩, Fin.ext ?_⟩
    simp [SetComposition.blockIdx, hm]
  | succ m ih =>
    have hm_lt : m < i := by omega
    obtain ⟨a, ha⟩ := ih ⟨m, hm_lt⟩ rfl
    have hcard_last : (γ.blockIdx ⟨n - 1, by omega⟩ : ℕ) = γ.bars.card := by
      dsimp only [SetComposition.blockIdx]
      congr 1
      ext r
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact r.isLt
    have hbc := γ.blocks_eq
    have ha_val : (γ.blockIdx a : ℕ) = m := congrArg Fin.val ha
    clear ha
    have ha_lt_last : (a : ℕ) < n - 1 := by
      by_contra hge
      have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 := congrArg (fun x ↦ (γ.blockIdx x : ℕ)) ha_eq
      rw [hcard_last] at h1
      omega
    have hb_lt : m + 1 < i := by have := b.isLt; omega
    have hrec : ∀ (d : ℕ) (hd_lt : (a : ℕ) + d < n),
        m + 1 ≤ (γ.blockIdx ⟨(a : ℕ) + d, hd_lt⟩ : ℕ) →
        ∃ a' : Fin n, (γ.blockIdx a' : ℕ) = m + 1 := by
      intro d
      induction d with
      | zero =>
        intro hd_lt hge
        have ha0 : (⟨(a : ℕ) + 0, hd_lt⟩ : Fin n) = a := Fin.ext (add_zero _)
        rw [ha0] at hge
        omega
      | succ d ihd =>
        intro hd_lt hge
        by_cases hprev_ge : m + 1 ≤ (γ.blockIdx ⟨(a : ℕ) + d, by omega⟩ : ℕ)
        · exact ihd (by omega) hprev_ge
        · let r : Fin (n - 1) := ⟨(a : ℕ) + d, by omega⟩
          have hstep := setComp_blockIdx_step γ r
          have hL : posLeft r = ⟨(a : ℕ) + d, by omega⟩ := rfl
          have hR : posRight r = ⟨(a : ℕ) + (d + 1), hd_lt⟩ :=
            Fin.ext (by rw [val_posRight]; dsimp [r]; omega)
          rw [hL, hR] at hstep
          have hcur : (γ.blockIdx ⟨(a : ℕ) + (d + 1), hd_lt⟩ : ℕ) = m + 1 := by
            split_ifs at hstep <;> omega
          exact ⟨⟨(a : ℕ) + (d + 1), hd_lt⟩, hcur⟩
    have hge_last : m + 1 ≤ (γ.blockIdx ⟨(a : ℕ) + ((n - 1) - (a : ℕ)), by omega⟩ : ℕ) := by
      have heq_last : (⟨(a : ℕ) + ((n - 1) - (a : ℕ)), by omega⟩ : Fin n) =
          ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : (γ.blockIdx ⟨(a : ℕ) + ((n - 1) - (a : ℕ)), by omega⟩ : ℕ) =
          (γ.blockIdx ⟨n - 1, by omega⟩ : ℕ) := congrArg (fun x ↦ (γ.blockIdx x : ℕ)) heq_last
      rw [h1, hcard_last]
      omega
    obtain ⟨a', ha'⟩ := hrec ((n - 1) - (a : ℕ)) (by omega) hge_last
    exact ⟨a', Fin.ext (by omega)⟩

/-- The `b`-th block `B_b ⊆ Fin n` of `γ : SetComposition n i`. -/
def SetComposition.block {n i : ℕ} (γ : SetComposition n i) (b : Fin i) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ γ.blockIdx a = b).image γ.perm

private lemma setComp_block_nonempty {n i : ℕ} (hn : 1 ≤ n) (γ : SetComposition n i) (b : Fin i) :
    (γ.block b).Nonempty := by
  obtain ⟨a, ha⟩ := setComp_blockIdx_surjective hn γ b
  exact ⟨γ.perm a, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩⟩

private lemma setComp_block_disjoint {n i : ℕ} (γ : SetComposition n i) {b₁ b₂ : Fin i}
    (hne : b₁ ≠ b₂) : Disjoint (γ.block b₁) (γ.block b₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, hperm⟩
  have haeq : a₁ = a₂ := γ.perm.injective hperm.symm
  subst haeq
  exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

lemma setComp_block_injective {n i : ℕ} (hn : 1 ≤ n) (γ : SetComposition n i) :
    Function.Injective γ.block := by
  intro b₁ b₂ heq
  by_contra hne
  obtain ⟨x, hx⟩ := setComp_block_nonempty hn γ b₁
  exact Finset.disjoint_left.mp (setComp_block_disjoint γ hne) hx (heq ▸ hx)

/-- Maps `γ : SetComposition n i` (`1 ≤ n`) to its underlying `Finpartition` of `Finset.univ` with
`i` parts together with the block-ordering permutation `Equiv.Perm (Fin i)`. -/
noncomputable def setCompositionToOrderedFinpartition {n i : ℕ} (hn : 1 ≤ n)
    (γ : SetComposition n i) :
    {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = i} × Equiv.Perm (Fin i) :=
  let P : Finpartition (Finset.univ : Finset (Fin n)) :=
    { parts := Finset.univ.image γ.block
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_image]
        intro B₁ hB₁ B₂ hB₂ hne
        rcases hB₁ with ⟨b₁, _, rfl⟩
        rcases hB₂ with ⟨b₂, _, rfl⟩
        exact setComp_block_disjoint γ fun h ↦ hne (congrArg γ.block h)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, iff_true, id_eq]
        refine ⟨γ.block (γ.blockIdx (γ.perm.symm x)), ⟨γ.blockIdx (γ.perm.symm x), rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨γ.perm.symm x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Equiv.apply_symm_apply _ _⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro b hb
        exact (setComp_block_nonempty hn γ b).ne_empty hb }
  have hP : #P.parts = i := by
    rw [Finset.card_image_of_injective _ (setComp_block_injective hn γ), Finset.card_univ,
      Fintype.card_fin]
  let ordEquiv : Fin i ≃ P.parts :=
    Equiv.ofBijective (fun b ↦ ⟨γ.block b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun b₁ b₂ h ↦ setComp_block_injective hn γ (Subtype.mk.inj h), by
          rw [Fintype.card_fin, Fintype.card_coe, hP]⟩)
  (⟨P, hP⟩, ordEquiv.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP)))

/-- Cumulative size `∑_{t < b} #(ord t)` of the blocks preceding block `b`. -/
def cumBlockSize {n i : ℕ} (ord : Fin i → Finset (Fin n)) (b : Fin i) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin i ↦ t < b), #(ord t)

private lemma cumBlockSize_mono {n i : ℕ} (ord : Fin i → Finset (Fin n)) {x y : Fin i}
    (hxy : x ≤ y) : cumBlockSize ord x ≤ cumBlockSize ord y := by
  dsimp only [cumBlockSize]
  exact Finset.sum_le_sum_of_subset fun t ht ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp ht).2 hxy⟩

private lemma cumBlockSize_succ {n i : ℕ} (ord : Fin i → Finset (Fin n)) (b : ℕ)
    (hb : b + 1 < i) :
    cumBlockSize ord ⟨b + 1, hb⟩ = cumBlockSize ord ⟨b, by omega⟩ + #(ord ⟨b, by omega⟩) := by
  dsimp only [cumBlockSize]
  have hfilt :
      (Finset.univ.filter fun t : Fin i ↦ t < ⟨b + 1, hb⟩) =
        insert ⟨b, by omega⟩ (Finset.univ.filter fun t : Fin i ↦ t < ⟨b, by omega⟩) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  have hnot : (⟨b, by omega⟩ : Fin i) ∉
      Finset.univ.filter fun t : Fin i ↦ t < ⟨b, by omega⟩ := by
    simp
  rw [hfilt, Finset.sum_insert hnot, add_comm]

private lemma cumBlockSize_add_last {n i : ℕ} (ord : Fin i → Finset (Fin n)) (hi : 0 < i) :
    cumBlockSize ord ⟨i - 1, by omega⟩ + #(ord ⟨i - 1, by omega⟩) =
      ∑ t : Fin i, #(ord t) := by
  dsimp only [cumBlockSize]
  have huniv :
      (Finset.univ : Finset (Fin i)) =
        insert ⟨i - 1, by omega⟩
          (Finset.univ.filter fun t : Fin i ↦ t < ⟨i - 1, by omega⟩) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.lt_def,
      Fin.ext_iff, true_iff]
    omega
  have hnot : (⟨i - 1, by omega⟩ : Fin i) ∉
      Finset.univ.filter fun t : Fin i ↦ t < ⟨i - 1, by omega⟩ := by
    simp
  conv_rhs => rw [huniv, Finset.sum_insert hnot]
  ring

private lemma cumBlockSize_add_le_of_lt {n i : ℕ} (ord : Fin i → Finset (Fin n)) {x y : Fin i}
    (hxy : x < y) : cumBlockSize ord x + #(ord x) ≤ cumBlockSize ord y := by
  have hx1 : (x : ℕ) + 1 < i := by have := Fin.lt_def.mp hxy; omega
  calc
    cumBlockSize ord x + #(ord x) = cumBlockSize ord ⟨(x : ℕ) + 1, hx1⟩ :=
      (cumBlockSize_succ ord x hx1).symm
    _ ≤ cumBlockSize ord y := cumBlockSize_mono ord (Fin.le_def.mpr (by dsimp; omega))

/-- Existence and uniqueness of the block `b : Fin i` containing index `a : Fin n` in the
interval `[cumBlockSize ord b, cumBlockSize ord b + #(ord b))`. -/
lemma existsUnique_block_of_index {n i : ℕ} (ord : Fin i → Finset (Fin n))
    (hsum : ∑ t : Fin i, #(ord t) = n) (a : Fin n) :
    ∃! b : Fin i, cumBlockSize ord b ≤ a ∧ (a : ℕ) < cumBlockSize ord b + #(ord b) := by
  have ha_pos : 0 < n := a.pos
  have hi : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp at hsum; omega
    · exact hi
  have hex : ∃ b : Fin i, cumBlockSize ord b ≤ a ∧ (a : ℕ) < cumBlockSize ord b + #(ord b) := by
    suffices h : ∀ k : ℕ, (hk : k < i) →
        (a : ℕ) < cumBlockSize ord ⟨k, hk⟩ + #(ord ⟨k, hk⟩) →
        ∃ b : Fin i, cumBlockSize ord b ≤ a ∧ (a : ℕ) < cumBlockSize ord b + #(ord b) by
      refine h (i - 1) (by omega) ?_
      rw [cumBlockSize_add_last ord hi, hsum]
      exact a.isLt
    intro k
    induction k with
    | zero =>
      intro hk hlt
      have hcum0 : cumBlockSize ord ⟨0, hk⟩ = 0 := by
        dsimp only [cumBlockSize]
        convert Finset.sum_empty
        ext t; simp [Fin.lt_def]
      exact ⟨⟨0, hk⟩, by simp [hcum0], hlt⟩
    | succ k ih =>
      intro hk hlt
      by_cases hle : cumBlockSize ord ⟨k + 1, hk⟩ ≤ a
      · exact ⟨⟨k + 1, hk⟩, hle, hlt⟩
      · have hprev : (a : ℕ) < cumBlockSize ord ⟨k, by omega⟩ + #(ord ⟨k, by omega⟩) := by
          rw [cumBlockSize_succ ord k hk] at hle
          omega
        exact ih (by omega) hprev
  obtain ⟨b, hb⟩ := hex
  refine ⟨b, hb, fun b' hb' ↦ ?_⟩
  by_contra hne
  rcases lt_trichotomy b b' with hlt | rfl | hgt
  · have := cumBlockSize_add_le_of_lt ord hlt; omega
  · exact hne rfl
  · have := cumBlockSize_add_le_of_lt ord hgt; omega

/-- Constructs `SetComposition n i` (`1 ≤ n`) from a `Finpartition` of `Finset.univ` into `i`
parts and a block-ordering permutation `σ : Equiv.Perm (Fin i)`. -/
noncomputable def setCompositionOfOrderedFinpartition {n i : ℕ} (hn : 1 ≤ n)
    (p : {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = i} × Equiv.Perm (Fin i)) :
    SetComposition n i :=
  let P := p.1.1
  have hP : #P.parts = i := p.1.2
  let ordEquiv : Fin i ≃ P.parts :=
    p.2.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP)).symm
  let ord : Fin i → Finset (Fin n) := fun b ↦ (ordEquiv b).1
  have hsum : ∑ b : Fin i, #(ord b) = n := by
    have h1 : ∑ b : Fin i, #(ord b) = ∑ B ∈ P.parts, #B := by
      refine Finset.sum_bij (fun b _ ↦ (ordEquiv b).1)
        (fun b _ ↦ (ordEquiv b).2)
        (fun b₁ _ b₂ _ h ↦ ordEquiv.injective (Subtype.ext h))
        (fun B hB ↦ ⟨ordEquiv.symm ⟨B, hB⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [h1, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
  let blkOf : Fin n → Fin i := fun a ↦ Classical.choose (existsUnique_block_of_index ord hsum a)
  have hblk_spec : ∀ a : Fin n, cumBlockSize ord (blkOf a) ≤ a ∧
      (a : ℕ) < cumBlockSize ord (blkOf a) + #(ord (blkOf a)) :=
    fun a ↦ (Classical.choose_spec (existsUnique_block_of_index ord hsum a)).1
  let toPerm : Fin n → Fin n := fun a ↦
    ((ord (blkOf a)).orderIsoOfFin rfl
      ⟨(a : ℕ) - cumBlockSize ord (blkOf a), by
        have := hblk_spec a; omega⟩).1
  have hcast_ord : ∀ (b₁ b₂ : Fin i) (hb : b₁ = b₂)
      (k₁ k₂ : ℕ) (hk : k₁ = k₂)
      (hlt₁ : k₁ < #(ord b₁)) (hlt₂ : k₂ < #(ord b₂)),
      ((ord b₁).orderIsoOfFin rfl ⟨k₁, hlt₁⟩).1 =
        ((ord b₂).orderIsoOfFin rfl ⟨k₂, hlt₂⟩).1 := by
    rintro b₁ _ rfl k₁ _ rfl hlt₁ hlt₂
    rfl
  have hinj : Function.Injective toPerm := by
    intro a₁ a₂ heq
    have hmem₁ : toPerm a₁ ∈ ord (blkOf a₁) := ((ord (blkOf a₁)).orderIsoOfFin rfl _).2
    have hmem₂ : toPerm a₂ ∈ ord (blkOf a₂) := ((ord (blkOf a₂)).orderIsoOfFin rfl _).2
    rw [heq] at hmem₁
    have hblk_eq : blkOf a₁ = blkOf a₂ := by
      by_contra hne
      have hdisj : Disjoint (ord (blkOf a₁)) (ord (blkOf a₂)) :=
        P.disjoint (ordEquiv (blkOf a₁)).2 (ordEquiv (blkOf a₂)).2
          fun h ↦ hne (ordEquiv.injective (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂
    have hlt₁ : (a₁ : ℕ) - cumBlockSize ord (blkOf a₁) < #(ord (blkOf a₁)) := by
      have := hblk_spec a₁; omega
    have hlt₂ : (a₂ : ℕ) - cumBlockSize ord (blkOf a₁) < #(ord (blkOf a₁)) := by
      have := hblk_spec a₂; rw [← hblk_eq] at this; omega
    have hsub_eq :
        ((ord (blkOf a₁)).orderIsoOfFin rfl ⟨(a₁ : ℕ) - cumBlockSize ord (blkOf a₁), hlt₁⟩) =
          ((ord (blkOf a₁)).orderIsoOfFin rfl ⟨(a₂ : ℕ) - cumBlockSize ord (blkOf a₁), hlt₂⟩) := by
      apply Subtype.ext
      have heq' :
          ((ord (blkOf a₁)).orderIsoOfFin rfl ⟨(a₁ : ℕ) - cumBlockSize ord (blkOf a₁), hlt₁⟩).1 =
            ((ord (blkOf a₂)).orderIsoOfFin rfl
              ⟨(a₂ : ℕ) - cumBlockSize ord (blkOf a₂), by have := hblk_spec a₂; omega⟩).1 := heq
      rw [heq']
      exact hcast_ord _ _ hblk_eq.symm _ _ (by rw [hblk_eq]) _ hlt₂
    have hidx_eq := ((ord (blkOf a₁)).orderIsoOfFin rfl).injective hsub_eq
    have hval_eq : (a₁ : ℕ) - cumBlockSize ord (blkOf a₁) =
        (a₂ : ℕ) - cumBlockSize ord (blkOf a₁) := Fin.mk.inj hidx_eq
    have h1' : cumBlockSize ord (blkOf a₁) ≤ (a₁ : ℕ) := (hblk_spec a₁).1
    have h2' : cumBlockSize ord (blkOf a₁) ≤ (a₂ : ℕ) := by
      have := (hblk_spec a₂).1
      rw [← hblk_eq] at this
      exact this
    exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective toPerm ((Fintype.bijective_iff_injective_and_card toPerm).mpr ⟨hinj, rfl⟩)
  let bars : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun r : Fin (n - 1) ↦ blkOf (posLeft r) ≠ blkOf (posRight r)
  { perm := π
    bars := bars
    descents_subset := by
      intro r hr
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hblk_eq ↦ ?_⟩
      have hdesc := mem_descents_iff.mp hr
      have h1 := hblk_spec (posLeft r)
      have h2 := hblk_spec (posRight r)
      have hL_val : (posLeft r : ℕ) = (r : ℕ) := rfl
      have hR_val : (posRight r : ℕ) = (r : ℕ) + 1 := rfl
      have hlt₁ : (posLeft r : ℕ) - cumBlockSize ord (blkOf (posLeft r)) <
          #(ord (blkOf (posLeft r))) := by omega
      have hlt₂ : (posRight r : ℕ) - cumBlockSize ord (blkOf (posLeft r)) <
          #(ord (blkOf (posLeft r))) := by rw [hblk_eq]; omega
      have hlt_perm : π (posLeft r) < π (posRight r) := by
        change toPerm (posLeft r) < toPerm (posRight r)
        have hidx_lt :
            (⟨(posLeft r : ℕ) - cumBlockSize ord (blkOf (posLeft r)), hlt₁⟩ :
              Fin #(ord (blkOf (posLeft r)))) <
            (⟨(posRight r : ℕ) - cumBlockSize ord (blkOf (posLeft r)), hlt₂⟩ :
              Fin #(ord (blkOf (posLeft r)))) :=
          Fin.lt_def.mpr (by dsimp; omega)
        have hmono := ((ord (blkOf (posLeft r))).orderIsoOfFin rfl).strictMono hidx_lt
        have hcast :
            ((ord (blkOf (posRight r))).orderIsoOfFin rfl
              ⟨(posRight r : ℕ) - cumBlockSize ord (blkOf (posRight r)),
                by have := hblk_spec (posRight r); omega⟩).1 =
            ((ord (blkOf (posLeft r))).orderIsoOfFin rfl
              ⟨(posRight r : ℕ) - cumBlockSize ord (blkOf (posLeft r)), hlt₂⟩).1 :=
          hcast_ord _ _ hblk_eq.symm _ _ (by rw [hblk_eq]) _ hlt₂
        change ((ord (blkOf (posLeft r))).orderIsoOfFin rfl
            ⟨(posLeft r : ℕ) - cumBlockSize ord (blkOf (posLeft r)), _⟩).1 <
          ((ord (blkOf (posRight r))).orderIsoOfFin rfl
            ⟨(posRight r : ℕ) - cumBlockSize ord (blkOf (posRight r)), _⟩).1
        rw [hcast]
        exact hmono
      exact not_lt_of_ge hlt_perm.le hdesc
    blocks_eq := by
      have hi : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp at hsum; omega
        · exact hi
      have hblk_step : ∀ r : Fin (n - 1),
          (blkOf (posRight r) : ℕ) =
            (blkOf (posLeft r) : ℕ) + if r ∈ bars then 1 else 0 := by
        intro r
        have h1 := hblk_spec (posLeft r)
        have h2 := hblk_spec (posRight r)
        have hL_val : (posLeft r : ℕ) = (r : ℕ) := rfl
        have hR_val : (posRight r : ℕ) = (r : ℕ) + 1 := rfl
        by_cases hsame : blkOf (posLeft r) = blkOf (posRight r)
        · have hnot : r ∉ bars := by simp [bars, hsame]
          rw [ite_eq_right hnot, hsame, add_zero]
        · have hmem : r ∈ bars := by simp [bars, hsame]
          rw [ite_eq_left hmem]
          have hlt : blkOf (posLeft r) < blkOf (posRight r) := by
            by_contra hge
            have hgt : blkOf (posRight r) < blkOf (posLeft r) :=
              lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hsame)
            have hord_le := cumBlockSize_add_le_of_lt ord hgt
            omega
          by_contra hne_succ
          have hgt_succ : (blkOf (posLeft r) : ℕ) + 1 < (blkOf (posRight r) : ℕ) := by
            have := Fin.lt_def.mp hlt; omega
          have hb1_lt : (blkOf (posLeft r) : ℕ) + 1 < i := by omega
          have hpos_mid : 0 < #(ord ⟨(blkOf (posLeft r) : ℕ) + 1, hb1_lt⟩) :=
            Finset.card_pos.mpr
              (P.nonempty_of_mem_parts (ordEquiv ⟨(blkOf (posLeft r) : ℕ) + 1, hb1_lt⟩).2)
          have hlt_succ :
              (⟨(blkOf (posLeft r) : ℕ) + 1, hb1_lt⟩ : Fin i) < blkOf (posRight r) :=
            Fin.lt_def.mpr hgt_succ
          have hgap := cumBlockSize_add_le_of_lt ord hlt_succ
          rw [cumBlockSize_succ ord _ hb1_lt] at hgap
          simp only [Fin.eta] at hgap
          omega
      have htele :
          (blkOf ⟨n - 1, by omega⟩ : ℕ) = (blkOf ⟨0, hn⟩ : ℕ) + bars.card := by
        suffices h : ∀ (m : ℕ) (hm : m < n),
            (blkOf ⟨m, hm⟩ : ℕ) = (blkOf ⟨0, hn⟩ : ℕ) +
              #(Finset.univ.filter fun r : Fin (n - 1) ↦ (r : ℕ) < m ∧ r ∈ bars) by
          have h1 := h (n - 1) (by omega)
          have hfilt :
              (Finset.univ.filter fun r : Fin (n - 1) ↦ (r : ℕ) < n - 1 ∧ r ∈ bars) = bars := by
            ext r
            simp
          rw [hfilt] at h1
          exact h1
        intro m
        induction m with
        | zero =>
          intro hm
          have hemp :
              (Finset.univ.filter fun r : Fin (n - 1) ↦ (r : ℕ) < 0 ∧ r ∈ bars) = ∅ := by
            ext r; simp
          rw [hemp, Finset.card_empty, add_zero]
        | succ m ih =>
          intro hm
          let r : Fin (n - 1) := ⟨m, by omega⟩
          have hstep := hblk_step r
          have hL : posLeft r = ⟨m, by omega⟩ := rfl
          have hR : posRight r = ⟨m + 1, hm⟩ := rfl
          rw [hL, hR] at hstep
          have hsplit :
              (Finset.univ.filter fun s : Fin (n - 1) ↦ (s : ℕ) < m + 1 ∧ s ∈ bars) =
                (Finset.univ.filter fun s : Fin (n - 1) ↦ (s : ℕ) < m ∧ s ∈ bars) ∪
                (Finset.univ.filter fun s : Fin (n - 1) ↦ s = r ∧ s ∈ bars) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            by_cases hsb : s ∈ bars
            · simp only [hsb, and_true, Fin.ext_iff]
              have hr_val : (r : ℕ) = m := rfl
              omega
            · simp [hsb]
          have hdisj :
              Disjoint
                (Finset.univ.filter fun s : Fin (n - 1) ↦ (s : ℕ) < m ∧ s ∈ bars)
                (Finset.univ.filter fun s : Fin (n - 1) ↦ s = r ∧ s ∈ bars) :=
            Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ by
              rcases h2 with ⟨rfl, _⟩
              dsimp [r] at h1
              omega
          have hlast_card :
              #(Finset.univ.filter fun s : Fin (n - 1) ↦ s = r ∧ s ∈ bars) =
                if r ∈ bars then 1 else 0 := by
            by_cases hr : r ∈ bars
            · have hsing :
                  (Finset.univ.filter fun s : Fin (n - 1) ↦ s = r ∧ s ∈ bars) = {r} := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, hr⟩⟩
              rw [hsing, Finset.card_singleton, ite_eq_left hr]
            · have hemp :
                  (Finset.univ.filter fun s : Fin (n - 1) ↦ s = r ∧ s ∈ bars) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro s _ ⟨h1, h2⟩
                exact hr (h1 ▸ h2)
              rw [hemp, Finset.card_empty, ite_eq_right hr]
          rw [hstep, ih (by omega), hsplit, Finset.card_union_of_disjoint hdisj, hlast_card]
          omega
      have hblk0 : (blkOf ⟨0, hn⟩ : ℕ) = 0 := by
        have h0 := hblk_spec ⟨0, hn⟩
        have hpos0 : 0 < #(ord ⟨0, hi⟩) :=
          Finset.card_pos.mpr (P.nonempty_of_mem_parts (ordEquiv ⟨0, hi⟩).2)
        have hcum0 : cumBlockSize ord ⟨0, hi⟩ = 0 := by
          dsimp only [cumBlockSize]
          convert Finset.sum_empty
          ext t; simp [Fin.lt_def]
        have h0_spec :
            cumBlockSize ord ⟨0, hi⟩ ≤ (⟨0, hn⟩ : Fin n) ∧
            ((⟨0, hn⟩ : Fin n) : ℕ) < cumBlockSize ord ⟨0, hi⟩ + #(ord ⟨0, hi⟩) := by
          dsimp; omega
        have huniq := (existsUnique_block_of_index ord hsum ⟨0, hn⟩).unique h0 h0_spec
        exact congrArg Fin.val huniq
      have hblklast : (blkOf ⟨n - 1, by omega⟩ : ℕ) = i - 1 := by
        have hlast := hblk_spec ⟨n - 1, by omega⟩
        have hi_sub : i - 1 < i := by omega
        have hpos_last : 0 < #(ord ⟨i - 1, hi_sub⟩) :=
          Finset.card_pos.mpr (P.nonempty_of_mem_parts (ordEquiv ⟨i - 1, hi_sub⟩).2)
        have hsum_last := cumBlockSize_add_last ord hi
        rw [hsum] at hsum_last
        have hlast_spec :
            cumBlockSize ord ⟨i - 1, hi_sub⟩ ≤ (⟨n - 1, by omega⟩ : Fin n) ∧
            ((⟨n - 1, by omega⟩ : Fin n) : ℕ) <
              cumBlockSize ord ⟨i - 1, hi_sub⟩ + #(ord ⟨i - 1, hi_sub⟩) := by
          dsimp; omega
        have huniq :=
          (existsUnique_block_of_index ord hsum ⟨n - 1, by omega⟩).unique hlast hlast_spec
        exact congrArg Fin.val huniq
      omega }

private lemma card_fin_lt (n m : ℕ) (hm : m ≤ n) :
    #(Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < m) = m := by
  have heq : (Finset.univ.filter fun a : Fin n ↦ (a : ℕ) < m) =
      (Finset.range m).attach.image
        (fun k ↦ ⟨k.1, by have hk := Finset.mem_range.mp k.2; omega⟩) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    exact ⟨fun ha ↦ ⟨⟨a, Finset.mem_range.mpr ha⟩, Fin.ext rfl⟩,
      fun ⟨k, hk⟩ ↦ (congrArg Fin.val hk) ▸ Finset.mem_range.mp k.2⟩
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

/-- Bijection between `SetComposition n i` (`1 ≤ n`) and ordered `Finpartition`s of
`Finset.univ : Finset (Fin n)` into `i` nonempty blocks. -/
noncomputable def setCompositionEquivOrderedFinpartition {n i : ℕ} (hn : 1 ≤ n) :
    SetComposition n i ≃
      {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = i} × Equiv.Perm (Fin i) where
  toFun := setCompositionToOrderedFinpartition hn
  invFun := setCompositionOfOrderedFinpartition hn
  left_inv γ := by
    let p := setCompositionToOrderedFinpartition hn γ
    let γ' := setCompositionOfOrderedFinpartition hn p
    have hhi : 0 < i := by have := γ.blocks_eq; omega
    have hcum_end_le : ∀ b' : Fin i, cumBlockSize γ.block b' + #(γ.block b') ≤ n := by
      intro b'
      have hsub : insert b' (Finset.univ.filter fun t : Fin i ↦ t < b') ⊆ Finset.univ :=
        Finset.subset_univ _
      have hnot : b' ∉ Finset.univ.filter fun t : Fin i ↦ t < b' := by simp
      have hsum_all : ∑ t : Fin i, #(γ.block t) = n := by
        have h1 : ∑ t : Fin i, #(γ.block t) =
            ∑ t : Fin i, #(Finset.univ.filter fun a : Fin n ↦ γ.blockIdx a = t) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [SetComposition.block]
          exact Finset.card_image_of_injective _ γ.perm.injective
        rw [h1, ← Finset.card_biUnion]
        · have huniv :
              (Finset.univ.biUnion
                (fun t : Fin i ↦ Finset.univ.filter fun a : Fin n ↦ γ.blockIdx a = t)) =
                (Finset.univ : Finset (Fin n)) := by
            ext a; simp
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · intro t₁ _ t₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      calc cumBlockSize γ.block b' + #(γ.block b')
          = ∑ t ∈ insert b' (Finset.univ.filter fun t : Fin i ↦ t < b'), #(γ.block t) := by
              rw [Finset.sum_insert hnot, cumBlockSize, add_comm]
        _ ≤ ∑ t : Fin i, #(γ.block t) := Finset.sum_le_sum_of_subset hsub
        _ = n := hsum_all
    have hblk_γ : ∀ (b : Fin i) (a : Fin n),
        γ.blockIdx a = b ↔
          cumBlockSize γ.block b ≤ a ∧ (a : ℕ) < cumBlockSize γ.block b + #(γ.block b) := by
      intro b a
      have hb_le_n := hcum_end_le b
      have hcard_b :
          #(γ.block b) = #(Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' = b) := by
        dsimp only [SetComposition.block]
        exact Finset.card_image_of_injective _ γ.perm.injective
      have hcum_b : cumBlockSize γ.block b =
          #(Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b) := by
        dsimp only [cumBlockSize]
        have hdecomp :
            (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b) =
              (Finset.univ.filter fun t : Fin i ↦ t < b).biUnion
                (fun t ↦ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' = t) := by
          ext a'; simp
        rw [hdecomp, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [SetComposition.block]
          exact Finset.card_image_of_injective _ γ.perm.injective
        · intro t₁ _ t₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      have hcard_lt_cum :
          #(Finset.univ.filter fun a' : Fin n ↦ (a' : ℕ) < cumBlockSize γ.block b) =
            cumBlockSize γ.block b :=
        card_fin_lt n (cumBlockSize γ.block b) (by omega)
      have hcard_lt_end :
          #(Finset.univ.filter fun a' : Fin n ↦
            (a' : ℕ) < cumBlockSize γ.block b + #(γ.block b)) =
            cumBlockSize γ.block b + #(γ.block b) :=
        card_fin_lt n (cumBlockSize γ.block b + #(γ.block b)) hb_le_n
      have hlt_eq :
          (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b) =
            Finset.univ.filter fun a' : Fin n ↦ (a' : ℕ) < cumBlockSize γ.block b := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hge
          have hle_a' : cumBlockSize γ.block b ≤ (a' : ℕ) := not_lt.mp hge
          have hsub :
              insert a' (Finset.univ.filter fun a' : Fin n ↦ (a' : ℕ) < cumBlockSize γ.block b) ⊆
                Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx_lt
            · exact hlt
            · exact lt_of_le_of_lt (setComp_blockIdx_mono γ (Fin.le_def.mpr (by omega))) hlt
          have hnot : a' ∉
              Finset.univ.filter fun a' : Fin n ↦ (a' : ℕ) < cumBlockSize γ.block b := by
            simp; omega
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, hcard_lt_cum, ← hcum_b] at hcard_le
          omega
        · intro hlt
          by_contra hge
          have hge' : b ≤ γ.blockIdx a' := not_lt.mp hge
          have hsub :
              insert a' (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b) ⊆
                Finset.univ.filter fun a' : Fin n ↦ (a' : ℕ) < cumBlockSize γ.block b := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx_lt
            · exact hlt
            · have hx_lt_a' : x < a' := by
                by_contra hxa
                exact not_lt_of_ge (setComp_blockIdx_mono γ (not_lt.mp hxa))
                  (lt_of_lt_of_le hx_lt hge')
              exact lt_trans (Fin.lt_def.mp hx_lt_a') hlt
          have hnot : a' ∉ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            exact hge'
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, ← hcum_b, hcard_lt_cum] at hcard_le
          omega
      have hle_eq :
          (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b) =
            Finset.univ.filter fun a' : Fin n ↦
              (a' : ℕ) < cumBlockSize γ.block b + #(γ.block b) := by
        have hsplit_le :
            (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b) =
              (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b) ∪
                (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' = b) := by
          ext a'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun h ↦ lt_or_eq_of_le h, fun h ↦ h.elim le_of_lt le_of_eq⟩
        have hdisj_le :
            Disjoint (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b)
              (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' = b) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2
        have hcard_le_sum :
            #(Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b) =
              cumBlockSize γ.block b + #(γ.block b) := by
          rw [hsplit_le, Finset.card_union_of_disjoint hdisj_le, hcum_b, hcard_b]
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hle
          by_contra hge
          have hle_a' : cumBlockSize γ.block b + #(γ.block b) ≤ (a' : ℕ) := not_lt.mp hge
          have hsub :
              insert a' (Finset.univ.filter fun a' : Fin n ↦
                (a' : ℕ) < cumBlockSize γ.block b + #(γ.block b)) ⊆
                Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx_lt
            · exact hle
            · exact (setComp_blockIdx_mono γ (Fin.le_def.mpr (by omega))).trans hle
          have hnot : a' ∉ Finset.univ.filter fun a' : Fin n ↦
              (a' : ℕ) < cumBlockSize γ.block b + #(γ.block b) := by simp; omega
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, hcard_lt_end, hcard_le_sum] at h1
          omega
        · intro hlt
          by_contra hgt
          have hgt' : b < γ.blockIdx a' := not_le.mp hgt
          have hsub :
              insert a' (Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b) ⊆
                Finset.univ.filter fun a' : Fin n ↦
                  (a' : ℕ) < cumBlockSize γ.block b + #(γ.block b) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx_le
            · exact hlt
            · have hx_lt_a' : x < a' := by
                by_contra hxa
                exact not_lt_of_ge (setComp_blockIdx_mono γ (not_lt.mp hxa))
                  (lt_of_le_of_lt hx_le hgt')
              exact lt_trans (Fin.lt_def.mp hx_lt_a') hlt
          have hnot : a' ∉ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
            exact hgt'
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, hcard_le_sum, hcard_lt_end] at h1
          omega
      constructor
      · rintro rfl
        have hmem_le : a ∈ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ γ.blockIdx a := by
          simp
        have hnot_lt : a ∉ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < γ.blockIdx a := by
          simp
        rw [hle_eq, Finset.mem_filter] at hmem_le
        rw [hlt_eq, Finset.mem_filter] at hnot_lt
        simp only [Finset.mem_univ, true_and, not_lt] at hmem_le hnot_lt
        exact ⟨hnot_lt, hmem_le⟩
      · rintro ⟨hge, hlt⟩
        have hmem_le : a ∈ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' ≤ b := by
          rw [hle_eq]; simp [hlt]
        have hnot_lt : a ∉ Finset.univ.filter fun a' : Fin n ↦ γ.blockIdx a' < b := by
          rw [hlt_eq]; simp; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem_le hnot_lt
        exact le_antisymm hmem_le hnot_lt
    let ord := fun b : Fin i ↦
      ((p.2.trans (Fintype.equivFinOfCardEq
        ((Fintype.card_coe p.1.1.parts).trans p.1.2)).symm) b).1
    have hord_eq : ∀ b : Fin i, ord b = γ.block b := by
      intro b
      let Pγ := (setCompositionToOrderedFinpartition hn γ).1
      let eCard : Pγ.1.parts ≃ Fin i :=
        Fintype.equivFinOfCardEq ((Fintype.card_coe Pγ.1.parts).trans Pγ.2)
      let x₀ : Pγ.1.parts :=
        ⟨γ.block b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
      change (eCard.symm (eCard x₀)).1 = x₀.1
      rw [Equiv.symm_apply_apply]
    have hsum_ord : ∑ b : Fin i, #(ord b) = n := by
      simp_rw [hord_eq]
      have h1 : ∑ b : Fin i, #(γ.block b) =
          ∑ b : Fin i, #(Finset.univ.filter fun a : Fin n ↦ γ.blockIdx a = b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [SetComposition.block]
        exact Finset.card_image_of_injective _ γ.perm.injective
      rw [h1, ← Finset.card_biUnion]
      · have huniv :
            (Finset.univ.biUnion
              (fun b : Fin i ↦ Finset.univ.filter fun a : Fin n ↦ γ.blockIdx a = b)) =
              (Finset.univ : Finset (Fin n)) := by
          ext a; simp
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hblk_eq : ∀ a : Fin n,
        Classical.choose (existsUnique_block_of_index ord hsum_ord a) = γ.blockIdx a := by
      intro a
      have hspec := (Classical.choose_spec (existsUnique_block_of_index ord hsum_ord a)).1
      have hspec' :
          cumBlockSize γ.block (Classical.choose (existsUnique_block_of_index ord hsum_ord a)) ≤ a ∧
          (a : ℕ) < cumBlockSize γ.block
            (Classical.choose (existsUnique_block_of_index ord hsum_ord a)) +
            #(γ.block (Classical.choose (existsUnique_block_of_index ord hsum_ord a))) := by
        simpa only [cumBlockSize, hord_eq] using hspec
      exact (existsUnique_block_of_index γ.block (by simpa [hord_eq] using hsum_ord) a).unique
        hspec' ((hblk_γ (γ.blockIdx a) a).mp rfl)
    have hperm_eq : γ'.perm = γ.perm := by
      ext a
      let b := γ.blockIdx a
      have hb_end := hcum_end_le b
      have hb_rng := (hblk_γ b a).mp rfl
      let isoBlock : Fin #(γ.block b) ≃o γ.block b :=
        RelIso.ofSurjective
          ⟨⟨fun j ↦ ⟨γ.perm ⟨cumBlockSize γ.block b + (j : ℕ), by omega⟩,
            Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hblk_γ b _).mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, rfl⟩⟩,
            fun j₁ j₂ h ↦ by
              have hinj_p := γ.perm.injective (Subtype.mk.inj h)
              exact Fin.ext (by have := congrArg Fin.val hinj_p; dsimp at this; omega)⟩,
            fun {j₁ j₂} ↦ ⟨fun hle ↦ by
              by_contra hgt
              have hlt : j₂ < j₁ := not_le.mp hgt
              have hlt_p := setComp_perm_strictMono_of_blockIdx_eq γ
                (Fin.lt_def.mpr (by dsimp; omega) :
                  (⟨cumBlockSize γ.block b + (j₂ : ℕ), by omega⟩ : Fin n) <
                  ⟨cumBlockSize γ.block b + (j₁ : ℕ), by omega⟩)
                (((hblk_γ b _).mpr ⟨by dsimp; omega, by dsimp; omega⟩).trans
                  ((hblk_γ b _).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm)
              exact not_lt_of_ge hle hlt_p,
              fun hle ↦ by
                rcases eq_or_lt_of_le hle with rfl | hlt
                · exact le_rfl
                · exact (setComp_perm_strictMono_of_blockIdx_eq γ
                    (Fin.lt_def.mpr (by dsimp; omega))
                    (((hblk_γ b _).mpr ⟨by dsimp; omega, by dsimp; omega⟩).trans
                      ((hblk_γ b _).mpr ⟨by dsimp; omega, by dsimp; omega⟩).symm)).le⟩⟩
          fun y ↦ by
            rcases Finset.mem_image.mp y.2 with ⟨a', ha', hya'⟩
            have hba' : γ.blockIdx a' = b := (Finset.mem_filter.mp ha').2
            have hrng := (hblk_γ b a').mp hba'
            refine ⟨⟨(a' : ℕ) - cumBlockSize γ.block b, by omega⟩, Subtype.ext ?_⟩
            have ha'_eq : (⟨cumBlockSize γ.block b + ((a' : ℕ) - cumBlockSize γ.block b),
                by omega⟩ : Fin n) = a' := Fin.ext (by dsimp; omega)
            exact (congrArg γ.perm ha'_eq).trans hya'
      have hiso_eq : isoBlock = (γ.block b).orderIsoOfFin rfl := Subsingleton.elim _ _
      have hidx_val : (a : ℕ) - cumBlockSize γ.block b < #(γ.block b) := by omega
      have happly :
          (isoBlock ⟨(a : ℕ) - cumBlockSize γ.block b, hidx_val⟩).1 = γ.perm a := by
        have harg :
            (⟨cumBlockSize γ.block b + ((a : ℕ) - cumBlockSize γ.block b), by omega⟩ : Fin n) = a :=
          Fin.ext (by dsimp; omega)
        exact congrArg γ.perm harg
      have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (hS : S₁ = S₂) (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (hlt₁ : k₁ < #S₁) (hlt₂ : k₂ < #S₂),
          ((S₁.orderIsoOfFin rfl) ⟨k₁, hlt₁⟩).1 = ((S₂.orderIsoOfFin rfl) ⟨k₂, hlt₂⟩).1 := by
        rintro S₁ _ rfl k₁ _ rfl hlt₁ hlt₂
        rfl
      have hγ'_val : (γ'.perm a : ℕ) =
          (((ord (Classical.choose (existsUnique_block_of_index ord hsum_ord a))).orderIsoOfFin rfl
            ⟨(a : ℕ) - cumBlockSize ord
              (Classical.choose (existsUnique_block_of_index ord hsum_ord a)),
              by have := (Classical.choose_spec
                (existsUnique_block_of_index ord hsum_ord a)).1; omega⟩).1 : ℕ) := by
        dsimp [γ', setCompositionOfOrderedFinpartition]
        rfl
      have hk_eq :
          (a : ℕ) - cumBlockSize ord
            (Classical.choose (existsUnique_block_of_index ord hsum_ord a)) =
            (a : ℕ) - cumBlockSize γ.block b := by
        have h1 : cumBlockSize ord
            (Classical.choose (existsUnique_block_of_index ord hsum_ord a)) =
            cumBlockSize γ.block
              (Classical.choose (existsUnique_block_of_index ord hsum_ord a)) := by
          simp [cumBlockSize, hord_eq]
        rw [h1, hblk_eq a]
      rw [hγ'_val, hcast _ _ ((hord_eq _).trans (congrArg γ.block (hblk_eq a))) _ _
        hk_eq _ hidx_val, ← hiso_eq, happly]
    ext
    · exact congrArg Fin.val (congrFun (congrArg DFunLike.coe hperm_eq) _)
    · rename_i r
      have hstep := setComp_blockIdx_step γ r
      have hγ'_mem : r ∈ γ'.bars ↔
          Classical.choose (existsUnique_block_of_index ord hsum_ord (posLeft r)) ≠
          Classical.choose (existsUnique_block_of_index ord hsum_ord (posRight r)) := by
        dsimp only [γ', setCompositionOfOrderedFinpartition]
        exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
      rw [hγ'_mem, hblk_eq (posLeft r), hblk_eq (posRight r)]
      by_cases hr : r ∈ γ.bars
      · rw [ite_eq_left hr] at hstep
        simp only [hr, iff_true]
        intro h
        have := congrArg Fin.val h
        omega
      · rw [ite_eq_right hr, add_zero] at hstep
        simp [hr, Fin.ext hstep.symm]
  right_inv p := by
    let γ := setCompositionOfOrderedFinpartition hn p
    let p' := setCompositionToOrderedFinpartition hn γ
    let P := p.1.1
    have hP : #P.parts = i := p.1.2
    let ordEquiv : Fin i ≃ P.parts :=
      p.2.trans (Fintype.equivFinOfCardEq ((Fintype.card_coe P.parts).trans hP)).symm
    let ord : Fin i → Finset (Fin n) := fun b ↦ (ordEquiv b).1
    have hsum : ∑ b : Fin i, #(ord b) = n := by
      have h1 : ∑ b : Fin i, #(ord b) = ∑ B ∈ P.parts, #B := by
        refine Finset.sum_bij (fun b _ ↦ (ordEquiv b).1)
          (fun b _ ↦ (ordEquiv b).2)
          (fun b₁ _ b₂ _ h ↦ ordEquiv.injective (Subtype.ext h))
          (fun B hB ↦ ⟨ordEquiv.symm ⟨B, hB⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ ↦ rfl)
      rw [h1, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
    have hi : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp at hsum; omega
      · exact hi
    let blkOf : Fin n → Fin i := fun a ↦ Classical.choose (existsUnique_block_of_index ord hsum a)
    have hblk_spec : ∀ a : Fin n, cumBlockSize ord (blkOf a) ≤ a ∧
        (a : ℕ) < cumBlockSize ord (blkOf a) + #(ord (blkOf a)) :=
      fun a ↦ (Classical.choose_spec (existsUnique_block_of_index ord hsum a)).1
    have hblk_γ : ∀ a : Fin n, γ.blockIdx a = blkOf a := by
      suffices h : ∀ (m : ℕ) (hm : m < n), γ.blockIdx ⟨m, hm⟩ = blkOf ⟨m, hm⟩ from
        fun a ↦ h a a.isLt
      intro m
      induction m with
      | zero =>
        intro hm
        have hpos0 : 0 < #(ord ⟨0, hi⟩) :=
          Finset.card_pos.mpr (P.nonempty_of_mem_parts (ordEquiv ⟨0, hi⟩).2)
        have hcum0 : cumBlockSize ord ⟨0, hi⟩ = 0 := by
          dsimp only [cumBlockSize]
          convert Finset.sum_empty
          ext t; simp [Fin.lt_def]
        have h0_spec :
            cumBlockSize ord ⟨0, hi⟩ ≤ (⟨0, hm⟩ : Fin n) ∧
            ((⟨0, hm⟩ : Fin n) : ℕ) < cumBlockSize ord ⟨0, hi⟩ + #(ord ⟨0, hi⟩) := by
          dsimp; omega
        have huniq := (existsUnique_block_of_index ord hsum ⟨0, hm⟩).unique (hblk_spec ⟨0, hm⟩)
          h0_spec
        ext
        rw [huniq]
        simp [SetComposition.blockIdx]
      | succ m ih =>
        intro hm
        let r : Fin (n - 1) := ⟨m, by omega⟩
        have hprev := ih (by omega)
        have hstep1 := setComp_blockIdx_step γ r
        have hmem_iff : r ∈ γ.bars ↔ blkOf (posLeft r) ≠ blkOf (posRight r) := by
          dsimp only [γ, setCompositionOfOrderedFinpartition]
          exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
        have h1 := hblk_spec (posLeft r)
        have h2 := hblk_spec (posRight r)
        have hL : posLeft r = ⟨m, by omega⟩ := rfl
        have hR : posRight r = ⟨m + 1, hm⟩ := rfl
        rw [hL] at hstep1 h1
        rw [hR] at hstep1 h2
        ext
        rw [hstep1, hprev]
        by_cases hsame : blkOf ⟨m, by omega⟩ = blkOf ⟨m + 1, hm⟩
        · have hr_not : r ∉ γ.bars := fun hr ↦ (hmem_iff.mp hr) hsame
          rw [ite_eq_right hr_not, add_zero]
          exact congrArg Fin.val hsame
        · have hr_in : r ∈ γ.bars := hmem_iff.mpr hsame
          rw [ite_eq_left hr_in]
          have hlt : blkOf ⟨m, by omega⟩ < blkOf ⟨m + 1, hm⟩ := by
            by_contra hge
            have hgt : blkOf ⟨m + 1, hm⟩ < blkOf ⟨m, by omega⟩ :=
              lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hsame)
            have hord_le := cumBlockSize_add_le_of_lt ord hgt
            dsimp at h1 h2
            omega
          by_contra hne_succ
          have hgt_succ : (blkOf ⟨m, by omega⟩ : ℕ) + 1 < (blkOf ⟨m + 1, hm⟩ : ℕ) := by
            have := Fin.lt_def.mp hlt; omega
          have hb1_lt : (blkOf ⟨m, by omega⟩ : ℕ) + 1 < i := by omega
          have hmid_le :
              cumBlockSize ord ⟨(blkOf ⟨m, by omega⟩ : ℕ) + 1, hb1_lt⟩ +
                #(ord ⟨(blkOf ⟨m, by omega⟩ : ℕ) + 1, hb1_lt⟩) ≤
                cumBlockSize ord (blkOf ⟨m + 1, hm⟩) :=
            cumBlockSize_add_le_of_lt ord (Fin.lt_def.mpr hgt_succ)
          have hpos_mid : 0 < #(ord ⟨(blkOf ⟨m, by omega⟩ : ℕ) + 1, hb1_lt⟩) :=
            Finset.card_pos.mpr (P.nonempty_of_mem_parts
              (ordEquiv ⟨(blkOf ⟨m, by omega⟩ : ℕ) + 1, hb1_lt⟩).2)
          rw [cumBlockSize_succ ord _ hb1_lt] at hmid_le
          simp only [Fin.eta] at hmid_le
          dsimp at h1 h2
          omega
    have hblock_eq : ∀ b : Fin i, γ.block b = ord b := by
      intro b
      ext x
      simp only [SetComposition.block, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, hblk_γ]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        change (((ord (blkOf a)).orderIsoOfFin rfl
          ⟨(a : ℕ) - cumBlockSize ord (blkOf a), _⟩).1) ∈ ord (blkOf a)
        exact ((ord (blkOf a)).orderIsoOfFin rfl _).2
      · intro hx
        let j : Fin #(ord b) := ((ord b).orderIsoOfFin rfl).symm ⟨x, hx⟩
        let a : Fin n := ⟨cumBlockSize ord b + (j : ℕ), by
          have hle_b : cumBlockSize ord b + #(ord b) ≤ ∑ t : Fin i, #(ord t) := by
            have hi_sub : i - 1 < i := by omega
            have hmono_end :
                cumBlockSize ord b + #(ord b) ≤
                  cumBlockSize ord ⟨i - 1, hi_sub⟩ + #(ord ⟨i - 1, hi_sub⟩) := by
              rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt b.isLt) with heq | hlt
              · have : b = ⟨i - 1, hi_sub⟩ := Fin.ext heq; rw [this]
              · exact
                  (cumBlockSize_add_le_of_lt ord (Fin.lt_def.mpr hlt : b < ⟨i - 1, hi_sub⟩)).trans
                    (Nat.le_add_right _ _)
            rw [cumBlockSize_add_last ord hi, hsum] at hmono_end
            omega
          omega⟩
        have hbounds_a :
            cumBlockSize ord b ≤ a ∧ (a : ℕ) < cumBlockSize ord b + #(ord b) := by
          change cumBlockSize ord b ≤ cumBlockSize ord b + (j : ℕ) ∧
            cumBlockSize ord b + (j : ℕ) < cumBlockSize ord b + #(ord b)
          omega
        have ha_blk : blkOf a = b :=
          (existsUnique_block_of_index ord hsum a).unique (hblk_spec a) hbounds_a
        refine ⟨a, ha_blk, ?_⟩
        have happly : ∀ (b₀ : Fin i) (hb₀ : b₀ = b)
            (hlt₀ : (a : ℕ) - cumBlockSize ord b₀ < #(ord b₀)),
            ((ord b₀).orderIsoOfFin rfl ⟨(a : ℕ) - cumBlockSize ord b₀, hlt₀⟩).1 =
              ((ord b).orderIsoOfFin rfl j).1 := by
          rintro b₀ rfl hlt₀
          congr 2
          exact Fin.ext (by dsimp [a]; omega)
        change (((ord (blkOf a)).orderIsoOfFin rfl
          ⟨(a : ℕ) - cumBlockSize ord (blkOf a), _⟩).1) = x
        rw [happly _ ha_blk _]
        exact congrArg Subtype.val (((ord b).orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
    have hP_eq : p'.1.1 = P := by
      ext B
      dsimp only [p', setCompositionToOrderedFinpartition]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hblock_eq]
      exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ (ordEquiv b).2,
        fun hB ↦ ⟨ordEquiv.symm ⟨B, hB⟩, congrArg Subtype.val (ordEquiv.apply_symm_apply ⟨B, hB⟩)⟩⟩
    have hperm_i : p'.2 = p.2 := by
      have h1 : p'.1 = p.1 := Subtype.ext hP_eq
      suffices h :
          ∀ (s₁ s₂ : {P : Finpartition (Finset.univ : Finset (Fin n)) // #P.parts = i})
            (hs : s₁ = s₂) (x₁ : s₁.1.parts) (x₂ : s₂.1.parts),
            x₁.1 = x₂.1 →
            Fintype.equivFinOfCardEq ((Fintype.card_coe s₁.1.parts).trans s₁.2) x₁ =
            Fintype.equivFinOfCardEq ((Fintype.card_coe s₂.1.parts).trans s₂.2) x₂ by
        ext b
        have hb := h p'.1 p.1 h1
          ⟨γ.block b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
          (ordEquiv b) (hblock_eq b)
        have h_lhs : (p'.2 b : ℕ) =
            (Fintype.equivFinOfCardEq ((Fintype.card_coe p'.1.1.parts).trans p'.1.2)
              ⟨γ.block b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩ : ℕ) := rfl
        have h_rhs : (p.2 b : ℕ) =
            (Fintype.equivFinOfCardEq ((Fintype.card_coe p.1.1.parts).trans p.1.2)
              (ordEquiv b) : ℕ) := by
          dsimp only [ordEquiv]
          rw [Equiv.trans_apply, Equiv.apply_symm_apply]
        exact h_lhs.trans ((congrArg Fin.val hb).trans h_rhs.symm)
      rintro s₁ _ rfl x₁ x₂ hx
      cases Subtype.ext hx
      rfl
    exact Prod.ext (Subtype.ext hP_eq) hperm_i

/-- Ordered Stirling number formula (lines 398–408): for `1 ≤ n`, the number of set compositions
of `Fin n` into `i` nonempty blocks equals $\genfrac{\{}{\}}{0pt}{}{n}{i} i!$. -/
theorem card_setComposition {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    Fintype.card (SetComposition n i) = Nat.stirlingSecond n i * i.factorial := by
  rw [Fintype.card_congr (setCompositionEquivOrderedFinpartition hn), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype,
    Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_2511_19076
