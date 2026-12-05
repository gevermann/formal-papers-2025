module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DoubleSchubert.BergeronBilley
public import PaperLib.Combinatorics.DoubleSchubert.DominantPerm
public import PaperLib.Combinatorics.DoubleSchubert.PipeDreamLadder

import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
import PaperLib.GroupTheory.Perm.BruhatCover

/-!
# Permutations, Left Weak Order, Bruhat Covers, and Dominant Cover Criterion

Formalizes Section 2.1 and Section 2.3 of Dennin (arXiv:2508.11879) on `SymmInf`
(`0`-indexed finitary permutations of `ℕ`, matching the paper's 1-indexed `S_∞` via `k ↦ k + 1`):
co-inversion sets, Rothe diagrams, Bruhat covers `w ⋖ t_{ab} w`, left weak order `w ≤_L u` and its
inversion/co-inversion characterizations (`prop:weak order`), equivalences for dominant permutations
(`def:dominant`), the dominant Bruhat-cover weak-order criterion (`prop:cover lemma`), and the
cover index sets `A(w, t_{ab} w)` and `B(w, t_{ab} w)`.

## Main declarations

- `coInversionSet`, `rotheDiagram`, `LeftWeakLE`, `BruhatCover`, `LeftBruhatCoverUnder`.
- `leftWeakLE_tfae`: `prop:weak order` (all five equivalent conditions).
- `isDominant_iff_avoids132`, `isDominant_iff_rotheDiagram_eq_youngDiagram`,
  `isDominant_iff_unique_pipeDream`, `isDominant_inv_iff`: `def:dominant`.
- `leftWeakLE_swapPerm_mul_iff_mem_inversionFinset`: `prop:cover lemma`.
- `coverSetA`, `coverSetB`: the sets `A(w, t_{ab} w)` and `B(w, t_{ab} w)`.

## Source correspondence

Corresponds to `2_background.tex` (§2.1, §2.3) and
`1_introduction.tex` (Theorem `thm:delta pi` cover index sets `A` and `B`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_inv_apply_self (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by
  simp

private lemma perm_apply_inv_self (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by
  simp

section InversionsAndOrder

/-- The co-inversion set `{(i, j) ∈ ℕ² | i < j ∧ w i < w j}` of a finitary permutation. -/
def coInversionSet (w : SymmInf) : Set (ℕ × ℕ) :=
  {p | p.1 < p.2 ∧ (w : Equiv.Perm ℕ) p.1 < (w : Equiv.Perm ℕ) p.2}

@[simp, grind =]
theorem mem_coInversionSet_iff {w : SymmInf} {p : ℕ × ℕ} :
    p ∈ coInversionSet w ↔ p.1 < p.2 ∧ (w : Equiv.Perm ℕ) p.1 < (w : Equiv.Perm ℕ) p.2 :=
  Iff.rfl

/-- Every ordered pair `(i, j)` with `i < j` is either an inversion or a co-inversion of `w`. -/
theorem mem_inversionFinset_or_coInversionSet (w : SymmInf) {i j : ℕ} (hij : i < j) :
    (i, j) ∈ inversionFinset w ∨ (i, j) ∈ coInversionSet w := by
  simp only [mem_inversionFinset_iff, mem_coInversionSet_iff, hij, true_and]
  rcases lt_trichotomy ((w : Equiv.Perm ℕ) i) ((w : Equiv.Perm ℕ) j) with h | h | h
  · exact Or.inr h
  · exact absurd ((w : Equiv.Perm ℕ).injective h) hij.ne
  · exact Or.inl h

/-- The Rothe diagram `D(w) = {(i, w j) | (i, j) ∈ Inv(w)}`. -/
noncomputable def rotheDiagram (w : SymmInf) : Finset (ℕ × ℕ) :=
  (inversionFinset w).image fun p ↦ (p.1, (w : Equiv.Perm ℕ) p.2)

theorem rotheDiagram_def (w : SymmInf) :
    rotheDiagram w = (inversionFinset w).image fun p ↦ (p.1, (w : Equiv.Perm ℕ) p.2) := by
  rw [rotheDiagram]

@[simp, grind =]
theorem mem_rotheDiagram_iff {w : SymmInf} {p : ℕ × ℕ} :
    p ∈ rotheDiagram w ↔
      p.1 < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) p.2 ∧ p.2 < (w : Equiv.Perm ℕ) p.1 := by
  rw [rotheDiagram_def]
  simp only [Finset.mem_image, mem_inversionFinset_iff, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hij, hji⟩, h⟩
    have h1 : i = p.1 := (Prod.mk.inj h).1
    have h2 : (w : Equiv.Perm ℕ) j = p.2 := (Prod.mk.inj h).2
    rw [← h1, ← h2, perm_inv_apply_self]
    exact ⟨hij, hji⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) p.2, ⟨h1, ?_⟩, ?_⟩
    · rwa [perm_apply_inv_self]
    · ext <;> simp

/-- The cardinality of the Rothe diagram `D(w)` equals `coxeterLength w`. -/
theorem card_rotheDiagram (w : SymmInf) : (rotheDiagram w).card = coxeterLength w := by
  rw [rotheDiagram_def, Finset.card_image_of_injective _ fun p q h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 ((w : Equiv.Perm ℕ).injective h2), coxeterLength_def]

/-- The Rothe diagram of `w⁻¹` is the transpose of the Rothe diagram of `w`. -/
theorem rotheDiagram_inv (w : SymmInf) :
    rotheDiagram w⁻¹ = (rotheDiagram w).image Prod.swap := by
  ext ⟨i, j⟩
  simp only [mem_rotheDiagram_iff, inv_inv, Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j, i, ⟨h2, h1⟩, rfl⟩,
    fun ⟨a, b, ⟨h1, h2⟩, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨h2, h1⟩⟩

/-- Left weak order `u ≤_L w` on `SymmInf`, defined by `ℓ(w * u⁻¹) + ℓ(u) = ℓ(w)`. -/
def LeftWeakLE (u w : SymmInf) : Prop :=
  coxeterLength (w * u⁻¹) + coxeterLength u = coxeterLength w

theorem leftWeakLE_def (u w : SymmInf) :
    LeftWeakLE u w ↔ coxeterLength (w * u⁻¹) + coxeterLength u = coxeterLength w := Iff.rfl

@[simp]
theorem leftWeakLE_refl (w : SymmInf) : LeftWeakLE w w := by simp [LeftWeakLE]

@[simp]
theorem one_leftWeakLE (w : SymmInf) : LeftWeakLE 1 w := by simp [LeftWeakLE]

/-- Left weak order `u ≤_L w` is equivalent to right weak order `u⁻¹ ≤_R w⁻¹`. -/
theorem leftWeakLE_iff_rightWeakLE_inv (u w : SymmInf) :
    LeftWeakLE u w ↔ RightWeakLE u⁻¹ w⁻¹ := by
  rw [leftWeakLE_def, rightWeakLE_def, inv_inv, ← coxeterLength_inv (w * u⁻¹), mul_inv_rev,
    inv_inv, coxeterLength_inv, coxeterLength_inv, add_comm, eq_comm]

theorem LeftWeakLE.trans {u v w : SymmInf} (huv : LeftWeakLE u v) (hvw : LeftWeakLE v w) :
    LeftWeakLE u w :=
  (leftWeakLE_iff_rightWeakLE_inv u w).mpr
    (rightWeakLE_trans ((leftWeakLE_iff_rightWeakLE_inv u v).mp huv)
      ((leftWeakLE_iff_rightWeakLE_inv v w).mp hvw))

theorem LeftWeakLE.antisymm {u w : SymmInf} (huw : LeftWeakLE u w) (hwu : LeftWeakLE w u) :
    u = w :=
  inv_injective (rightWeakLE_antisymm ((leftWeakLE_iff_rightWeakLE_inv u w).mp huw)
    ((leftWeakLE_iff_rightWeakLE_inv w u).mp hwu))

theorem LeftWeakLE.mem_symmSubgroup {n : ℕ} {u w : SymmInf} (hw : w ∈ symmSubgroup n)
    (huw : LeftWeakLE u w) : u ∈ symmSubgroup n := by
  rw [← inv_inv u]
  exact inv_mem (mem_symmSubgroup_of_rightWeakLE (inv_mem hw)
    ((leftWeakLE_iff_rightWeakLE_inv u w).mp huw))

theorem LeftWeakLE.length_le {u w : SymmInf} (huw : LeftWeakLE u w) :
    coxeterLength u ≤ coxeterLength w := by
  rw [leftWeakLE_def] at huw; omega

/-- Left Bruhat covering relation `u ⋖ t_{ab} u` with `a < b` and `ℓ(t_{ab} u) = ℓ(u) + 1`. -/
def BruhatCover (u v : SymmInf) : Prop :=
  ∃ a b : ℕ, a < b ∧ v = swapPerm a b * u ∧ coxeterLength v = coxeterLength u + 1

theorem bruhatCover_def (u v : SymmInf) :
    BruhatCover u v ↔
      ∃ a b : ℕ, a < b ∧ v = swapPerm a b * u ∧ coxeterLength v = coxeterLength u + 1 :=
  Iff.rfl

/-- Ordered transpositions `swapPerm a b` (`a < b`) uniquely determine `(a, b)`. -/
theorem eq_of_swapPerm_eq_of_lt {a b a' b' : ℕ} (hab : a < b) (hab' : a' < b')
    (h : swapPerm a b = swapPerm a' b') : a = a' ∧ b = b' := by
  have ha := congrArg (fun σ : SymmInf ↦ (σ : Equiv.Perm ℕ) a) h
  have hb := congrArg (fun σ : SymmInf ↦ (σ : Equiv.Perm ℕ) b) h
  rw [coe_swapPerm, Equiv.swap_apply_left, coe_swapPerm, Equiv.swap_apply_def] at ha
  rw [coe_swapPerm, Equiv.swap_apply_right, coe_swapPerm, Equiv.swap_apply_def] at hb
  split_ifs at ha <;> split_ifs at hb <;> omega

/-- Length-shift characterization for left multiplication by `swapPerm a b` (`a < b`). -/
theorem coxeterLength_swapPerm_mul_eq_add_one_iff {a b : ℕ} (hab : a < b) (w : SymmInf) :
    coxeterLength (swapPerm a b * w) = coxeterLength w + 1 ↔
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
      ∀ k, a < k → k < b →
        ¬ (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k ∧
          ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) := by
  rw [← coxeterLength_inv (swapPerm a b * w), mul_inv_rev, swapPerm_inv, ← coxeterLength_inv w]
  exact coxeterLength_mul_swapPerm_eq_add_one_iff hab w⁻¹

/-- Bruhat cover `u ⋖ swapPerm a b * u` holds iff `u⁻¹ a < u⁻¹ b` with no `k ∈ (a, b)`
having `u⁻¹ a < u⁻¹ k < u⁻¹ b`. -/
theorem bruhatCover_swapPerm_mul_iff {a b : ℕ} (hab : a < b) (u : SymmInf) :
    BruhatCover u (swapPerm a b * u) ↔
      ((u⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((u⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
      ∀ k, a < k → k < b →
        ¬ (((u⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((u⁻¹ : SymmInf) : Equiv.Perm ℕ) k ∧
          ((u⁻¹ : SymmInf) : Equiv.Perm ℕ) k < ((u⁻¹ : SymmInf) : Equiv.Perm ℕ) b) := by
  rw [← coxeterLength_swapPerm_mul_eq_add_one_iff hab u]
  refine ⟨fun ⟨_, _, _, _, hlen⟩ ↦ hlen, fun hlen ↦ ⟨a, b, hab, rfl, hlen⟩⟩

/-- Bounded left Bruhat cover `u ⋖_π v`, shorthand for `u ⋖ v` and `v ≤_L π`. -/
def LeftBruhatCoverUnder (π u v : SymmInf) : Prop := BruhatCover u v ∧ LeftWeakLE v π

theorem leftBruhatCoverUnder_def (π u v : SymmInf) :
    LeftBruhatCoverUnder π u v ↔ BruhatCover u v ∧ LeftWeakLE v π := Iff.rfl

private theorem leftWeakLE_iff_permCoxeterSystem_leftWeakLE {n : ℕ} {u w : SymmInf}
    (hu : u ∈ symmSubgroup n) (hw : w ∈ symmSubgroup n) :
    LeftWeakLE u w ↔
      (TauCeti.permCoxeterSystem n).LeftWeakLE
        (symmSubgroupEquivPermFin n ⟨u, hu⟩) (symmSubgroupEquivPermFin n ⟨w, hw⟩) := by
  rw [leftWeakLE_def, CoxeterSystem.leftWeakLE_iff,
    ← coxeterLength_eq_permCoxeterSystem_length hu,
    ← coxeterLength_eq_permCoxeterSystem_length hw]
  have hmul : symmSubgroupEquivPermFin n ⟨w, hw⟩ * (symmSubgroupEquivPermFin n ⟨u, hu⟩)⁻¹ =
      symmSubgroupEquivPermFin n ⟨w * u⁻¹, mul_mem hw (inv_mem hu)⟩ := by
    rw [← (symmSubgroupEquivPermFin n).map_inv, ← (symmSubgroupEquivPermFin n).map_mul]; rfl
  rw [hmul, ← coxeterLength_eq_permCoxeterSystem_length (mul_mem hw (inv_mem hu))]

private theorem mem_rightInversions_iff_mem_inversionFinset {n : ℕ} {u : SymmInf}
    (hu : u ∈ symmSubgroup n) {a b : Fin n} (hab : a < b) :
    Equiv.swap a b ∈
      (TauCeti.permCoxeterSystem n).rightInversions (symmSubgroupEquivPermFin n ⟨u, hu⟩) ↔
      (a.val, b.val) ∈ inversionFinset u := by
  let σ := symmSubgroupEquivPermFin n ⟨u, hu⟩
  rw [CoxeterSystem.mem_rightInversions, CoxeterSystem.IsRightInversion,
    PaperLib.GroupTheory.Perm.isReflection_permCoxeterSystem_iff]
  have href : ∃ i j : Fin n, i < j ∧ Equiv.swap a b = Equiv.swap i j := ⟨a, b, hab, rfl⟩
  rw [show (∃ i j : Fin n, i < j ∧ Equiv.swap a b = Equiv.swap i j) ↔ True from
      ⟨fun _ ↦ trivial, fun _ ↦ href⟩, true_and]
  have hnot := PaperLib.GroupTheory.Perm.permCoxeterSystem_length_lt_mul_swap_iff
    (σ * Equiv.swap a b) hab
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at hnot
  rw [hnot, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, mem_inversionFinset_iff]
  exact ⟨fun h ↦ ⟨Fin.lt_def.mp hab, by simpa [σ, Fin.lt_def] using h⟩,
    fun ⟨_, h⟩ ↦ by simpa [σ, Fin.lt_def] using h⟩

/-- Proposition (`prop:weak order`, (i) ↔ (ii)): `w ≤_L u ↔ Inv(w) ⊆ Inv(u)`. -/
theorem leftWeakLE_iff_inversionFinset_subset {w u : SymmInf} :
    LeftWeakLE w u ↔ inversionFinset w ⊆ inversionFinset u := by
  obtain ⟨n₁, hw₁⟩ := exists_mem_symmSubgroup w
  obtain ⟨n₂, hu₂⟩ := exists_mem_symmSubgroup u
  let n := max n₁ n₂
  have hw : w ∈ symmSubgroup n := symmSubgroup_mono (le_max_left _ _) hw₁
  have hu : u ∈ symmSubgroup n := symmSubgroup_mono (le_max_right _ _) hu₂
  rw [leftWeakLE_iff_permCoxeterSystem_leftWeakLE hw hu,
    CoxeterSystem.leftWeakLE_iff_rightInversions_subset]
  constructor
  · intro hsub ⟨i, j⟩ hij
    rcases mem_inversionFinset_iff.mp hij with ⟨hlt, hinv⟩
    dsimp only at hlt hinv
    have hin : i < n ∧ j < n := by
      by_cases hj : j < n
      · exact ⟨lt_trans hlt hj, hj⟩
      · have hj_eq : (w : Equiv.Perm ℕ) j = j := hw j (Nat.le_of_not_lt hj)
        rw [hj_eq] at hinv
        by_cases hi : i < n
        · exact absurd (apply_lt_of_mem_symmSubgroup hw hi) (by omega)
        · rw [hw i (Nat.le_of_not_lt hi)] at hinv; omega
    have hmem := hsub ((mem_rightInversions_iff_mem_inversionFinset hw (a := ⟨i, hin.1⟩)
      (b := ⟨j, hin.2⟩) hlt).mpr hij)
    exact (mem_rightInversions_iff_mem_inversionFinset hu hlt).mp hmem
  · intro hsub t ht
    have htr : (TauCeti.permCoxeterSystem n).IsRightInversion
        (symmSubgroupEquivPermFin n ⟨w, hw⟩) t :=
      (CoxeterSystem.mem_rightInversions (cs := TauCeti.permCoxeterSystem n)).mp ht
    obtain ⟨a, b, hab, rfl⟩ :=
      PaperLib.GroupTheory.Perm.isReflection_permCoxeterSystem_iff.mp htr.1
    exact (mem_rightInversions_iff_mem_inversionFinset hu hab).mpr
      (hsub ((mem_rightInversions_iff_mem_inversionFinset hw hab).mp ht))

/-- `Inv(w) ⊆ Inv(u) ↔ coInv(u) ⊆ coInv(w)`. -/
theorem inversionFinset_subset_iff_coInversionSet_subset {w u : SymmInf} :
    inversionFinset w ⊆ inversionFinset u ↔ coInversionSet u ⊆ coInversionSet w := by
  constructor
  · intro h ⟨i, j⟩ hij
    rcases mem_coInversionSet_iff.mp hij with ⟨hlt, hco⟩
    dsimp only at hlt hco
    rcases mem_inversionFinset_or_coInversionSet w hlt with hinv | hco'
    · have hmem := mem_inversionFinset_iff.mp (h hinv)
      dsimp only at hmem
      omega
    · exact hco'
  · intro h ⟨i, j⟩ hij
    rcases mem_inversionFinset_iff.mp hij with ⟨hlt, hinv⟩
    dsimp only at hlt hinv
    rcases mem_inversionFinset_or_coInversionSet u hlt with hinv' | hco
    · exact hinv'
    · have hmem := mem_coInversionSet_iff.mp (h hco)
      dsimp only at hmem
      omega

/-- `Inv(w) ⊆ Inv(u) ↔ Inv(w⁻¹) ⊆ coInv(u * w⁻¹)` (`prop:weak order` (ii) ↔ (iii)_a). -/
theorem inversionFinset_subset_iff_inv_inversionFinset_subset_coInversionSet {w u : SymmInf} :
    inversionFinset w ⊆ inversionFinset u ↔
      (inversionFinset w⁻¹ : Set (ℕ × ℕ)) ⊆ coInversionSet (u * w⁻¹) := by
  constructor
  · intro h ⟨a, b⟩ hab
    rw [Finset.mem_coe, mem_inversionFinset_iff] at hab
    dsimp only at hab
    have hinv : (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b,
        ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) ∈ inversionFinset w := by
      rw [mem_inversionFinset_iff]
      exact ⟨hab.2, by simpa only [perm_apply_inv_self] using hab.1⟩
    have hu := mem_inversionFinset_iff.mp (h hinv)
    dsimp only at hu
    exact mem_coInversionSet_iff.mpr ⟨hab.1, hu.2⟩
  · intro h ⟨i, j⟩ hij
    rw [mem_inversionFinset_iff] at hij
    dsimp only at hij
    have hinv : ((w : Equiv.Perm ℕ) j, (w : Equiv.Perm ℕ) i) ∈ inversionFinset w⁻¹ := by
      rw [mem_inversionFinset_iff]
      exact ⟨hij.2, by simpa only [perm_inv_apply_self] using hij.1⟩
    have hco := mem_coInversionSet_iff.mp (h hinv)
    dsimp only at hco
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
      perm_inv_apply_self, perm_inv_apply_self] at hco
    exact mem_inversionFinset_iff.mpr ⟨hij.1, hco.2⟩

/-- `Inv(w) ⊆ Inv(u) ↔ Inv(u * w⁻¹) ⊆ coInv(w⁻¹)` (`prop:weak order` (ii) ↔ (iii)_b). -/
theorem inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet {w u : SymmInf} :
    inversionFinset w ⊆ inversionFinset u ↔
      (inversionFinset (u * w⁻¹) : Set (ℕ × ℕ)) ⊆ coInversionSet w⁻¹ := by
  constructor
  · intro h ⟨a, b⟩ hab
    rw [Finset.mem_coe, mem_inversionFinset_iff] at hab
    dsimp only at hab
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply] at hab
    refine mem_coInversionSet_iff.mpr ⟨hab.1, ?_⟩
    by_contra! hle
    have hlt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a :=
      lt_of_le_of_ne hle ((w⁻¹ : SymmInf).1.injective.ne hab.1.ne.symm)
    have hmem : (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b,
        ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) ∈ inversionFinset w := by
      rw [mem_inversionFinset_iff]
      exact ⟨hlt, by simpa only [perm_apply_inv_self] using hab.1⟩
    have hu := mem_inversionFinset_iff.mp (h hmem)
    dsimp only at hu
    omega
  · intro h ⟨i, j⟩ hij
    rw [mem_inversionFinset_iff] at hij
    dsimp only at hij
    refine mem_inversionFinset_iff.mpr ⟨hij.1, ?_⟩
    by_contra! hle
    have hlt : (u : Equiv.Perm ℕ) i < (u : Equiv.Perm ℕ) j :=
      lt_of_le_of_ne hle ((u : Equiv.Perm ℕ).injective.ne hij.1.ne)
    have hmem : ((w : Equiv.Perm ℕ) j, (w : Equiv.Perm ℕ) i) ∈ inversionFinset (u * w⁻¹) := by
      rw [mem_inversionFinset_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
        Function.comp_apply, perm_inv_apply_self, perm_inv_apply_self]
      exact ⟨hij.2, hlt⟩
    have hco := mem_coInversionSet_iff.mp (h hmem)
    dsimp only at hco
    rw [perm_inv_apply_self, perm_inv_apply_self] at hco
    omega

/-- Full equivalence (`prop:weak order`): all five characterizations of left weak order `w ≤_L u`
are equivalent. -/
theorem leftWeakLE_tfae (w u : SymmInf) :
    List.TFAE [
      LeftWeakLE w u,
      inversionFinset w ⊆ inversionFinset u,
      coInversionSet u ⊆ coInversionSet w,
      (inversionFinset w⁻¹ : Set (ℕ × ℕ)) ⊆ coInversionSet (u * w⁻¹),
      (inversionFinset (u * w⁻¹) : Set (ℕ × ℕ)) ⊆ coInversionSet w⁻¹
    ] := by
  tfae_have 1 ↔ 2 := leftWeakLE_iff_inversionFinset_subset
  tfae_have 2 ↔ 3 := inversionFinset_subset_iff_coInversionSet_subset
  tfae_have 2 ↔ 4 := inversionFinset_subset_iff_inv_inversionFinset_subset_coInversionSet
  tfae_have 2 ↔ 5 := inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet
  tfae_finish

end InversionsAndOrder

section DominantCharacterization

/-- A permutation `π` avoids `132`-patterns iff there exist no `a < b < c` with
`π a < π c < π b`. -/
def Avoids132 (π : SymmInf) : Prop :=
  ∀ a b c : ℕ, a < b → b < c →
    ¬ ((π : Equiv.Perm ℕ) a < (π : Equiv.Perm ℕ) c ∧
       (π : Equiv.Perm ℕ) c < (π : Equiv.Perm ℕ) b)

theorem avoids132_def (π : SymmInf) :
    Avoids132 π ↔
      ∀ a b c : ℕ, a < b → b < c →
        ¬ ((π : Equiv.Perm ℕ) a < (π : Equiv.Perm ℕ) c ∧
           (π : Equiv.Perm ℕ) c < (π : Equiv.Perm ℕ) b) :=
  Iff.rfl

private theorem lehmerCode_eq_card_values_lt {n : ℕ} {π : SymmInf} (hπ : π ∈ symmSubgroup n)
    (r : ℕ) :
    lehmerCode π r =
      ((Finset.range ((π : Equiv.Perm ℕ) r)).filter fun y ↦
        r < ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y).card := by
  rw [lehmerCode_apply_eq_card_Ioo hπ r]
  refine Finset.card_bij (fun j _ ↦ (π : Equiv.Perm ℕ) j)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ (π : Equiv.Perm ℕ).injective h) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ioo] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.2, by simpa using hj.1.1⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hy
    refine ⟨((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hy.2, ?_⟩, by simpa using hy.1⟩, by simp⟩
    by_cases hr : r < n
    · exact apply_lt_of_mem_symmSubgroup (inv_mem hπ)
        (hy.1.trans (apply_lt_of_mem_symmSubgroup hπ hr))
    · have hyn : y < r := by rw [hπ r (Nat.le_of_not_lt hr)] at hy; exact hy.1
      by_cases hy_lt : y < n
      · exact absurd (apply_lt_of_mem_symmSubgroup (inv_mem hπ) hy_lt) (by omega)
      · rw [inv_mem hπ y (Nat.le_of_not_lt hy_lt)] at hy; omega

/-- Characterization of dominant permutations via `132`-pattern avoidance (`def:dominant` (iii)).
-/
theorem isDominant_iff_avoids132 (π : SymmInf) : IsDominant π ↔ Avoids132 π := by
  obtain ⟨n, hπ⟩ := exists_mem_symmSubgroup π
  constructor
  · intro hdom a b c hab hbc hpat
    suffices hstep : ∀ d a' b' c' : ℕ, b' - a' = d → a' < b' → b' < c' →
        (π : Equiv.Perm ℕ) a' < (π : Equiv.Perm ℕ) c' →
        (π : Equiv.Perm ℕ) c' < (π : Equiv.Perm ℕ) b' → False from
      hstep (b - a) a b c rfl hab hbc hpat.1 hpat.2
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a' b' c' hd hab' hbc' hac' hcb'
      have hb'1 : b' = a' + 1 ∨ a' + 1 < b' := by omega
      rcases hb'1 with rfl | hgt
      · let N := max n (c' + 1)
        have hπN : π ∈ symmSubgroup N := symmSubgroup_mono (le_max_left _ _) hπ
        let S₁ := (Finset.Ioo a' N).filter fun j ↦ (π : Equiv.Perm ℕ) j < (π : Equiv.Perm ℕ) a'
        let S₂ := (Finset.Ioo (a' + 1) N).filter
          fun j ↦ (π : Equiv.Perm ℕ) j < (π : Equiv.Perm ℕ) (a' + 1)
        have hle' : S₂.card ≤ S₁.card :=
          (lehmerCode_apply_eq_card_Ioo hπN (a' + 1)).symm ▸
            (lehmerCode_apply_eq_card_Ioo hπN a').symm ▸ hdom (Nat.le_succ a')
        have hc2 : c' ∈ S₂ := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨hbc', by omega⟩, hcb'⟩
        have hsub : S₁ ⊆ S₂.erase c' := fun j hj ↦ by
          simp only [S₁, Finset.mem_filter, Finset.mem_Ioo] at hj
          have hne_a1 : j ≠ a' + 1 := fun heq ↦ by subst heq; omega
          have hne_c : j ≠ c' := fun heq ↦ by subst heq; omega
          exact Finset.mem_erase.mpr ⟨hne_c, Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨by omega, hj.1.2⟩, hj.2.trans (hac'.trans hcb')⟩⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hc2] at hcard
        have hcpos : 0 < S₂.card := Finset.card_pos.mpr ⟨c', hc2⟩
        omega
      · rcases lt_trichotomy ((π : Equiv.Perm ℕ) (a' + 1)) ((π : Equiv.Perm ℕ) c') with h1 | h1 | h1
        · exact ih (b' - (a' + 1)) (by omega) (a' + 1) b' c' rfl hgt hbc' h1 hcb'
        · exact absurd ((π : Equiv.Perm ℕ).injective h1) (by omega)
        · exact ih 1 (by omega) a' (a' + 1) c' (by omega) (Nat.lt_succ_self a')
            (by omega) hac' h1
  · intro hav
    rw [isDominant_iff_succ_le]
    intro i
    rw [lehmerCode_apply_eq_card_Ioo hπ (i + 1), lehmerCode_apply_eq_card_Ioo hπ i]
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
    refine ⟨⟨by omega, hj.1.2⟩, ?_⟩
    by_contra! hle
    have hlt : (π : Equiv.Perm ℕ) i < (π : Equiv.Perm ℕ) j :=
      lt_of_le_of_ne hle ((π : Equiv.Perm ℕ).injective.ne (by omega))
    exact hav i (i + 1) j (Nat.lt_succ_self i) hj.1.1 ⟨hlt, hj.2⟩

/-- For a dominant permutation `π`, `(r, c) ∈ codeDiagram π ↔ (r, π⁻¹ c) ∈ inversionFinset π`. -/
theorem mem_codeDiagram_iff_mem_inversionFinset {π : SymmInf} (hπ : IsDominant π) (r c : ℕ) :
    (r, c) ∈ codeDiagram π ↔ (r, ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) c) ∈ inversionFinset π := by
  have hav : Avoids132 π := (isDominant_iff_avoids132 π).mp hπ
  obtain ⟨n, hn⟩ := exists_mem_symmSubgroup π
  rw [mem_codeDiagram_iff, mem_inversionFinset_iff, lehmerCode_eq_card_values_lt hn r]
  dsimp only
  rw [perm_apply_inv_self]
  constructor
  · intro hc
    have hcr : c < (π : Equiv.Perm ℕ) r := by
      by_contra! hrc
      have hle1 : ((Finset.range ((π : Equiv.Perm ℕ) r)).filter fun y ↦
          r < ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y).card ≤ (π : Equiv.Perm ℕ) r := by
        calc _ ≤ (Finset.range ((π : Equiv.Perm ℕ) r)).card := Finset.card_filter_le _ _
          _ = (π : Equiv.Perm ℕ) r := Finset.card_range _
      omega
    refine ⟨?_, hcr⟩
    by_contra! hle
    have hc_not : c ∉ (Finset.range ((π : Equiv.Perm ℕ) r)).filter
        fun y ↦ r < ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y := by
      simp only [Finset.mem_filter, Finset.mem_range, not_and]; intro _; exact not_lt.mpr hle
    have hbad : ∃ y ∈ (Finset.range ((π : Equiv.Perm ℕ) r)).filter
        (fun y ↦ r < ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y), c ≤ y := by
      by_contra! hno
      have hsub : (Finset.range ((π : Equiv.Perm ℕ) r)).filter
          (fun y ↦ r < ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y) ⊆ Finset.range c := fun y hy ↦
        Finset.mem_range.mpr (hno y hy)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this; omega
    obtain ⟨y, hy, hcy⟩ := hbad
    have hcy' : c < y := lt_of_le_of_ne hcy (fun heq ↦ hc_not (heq ▸ hy))
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    have hlt_ar : ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) c < r := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · have h1 := congrArg (π : Equiv.Perm ℕ) h
        rw [perm_apply_inv_self] at h1; omega
    exact hav (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) c) r (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y)
      hlt_ar hy.2 (by simpa only [perm_apply_inv_self] using ⟨hcy', hy.1⟩)
  · rintro ⟨hrinv, hcr⟩
    have hsub : Finset.range (c + 1) ⊆ (Finset.range ((π : Equiv.Perm ℕ) r)).filter
        fun y ↦ r < ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y := fun y hy ↦ by
      rw [Finset.mem_range] at hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      by_contra! hle
      have hlt : ((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y < r := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · have h1 := congrArg (π : Equiv.Perm ℕ) h
          rw [perm_apply_inv_self] at h1; omega
      have hyc : y < c := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | rfl
        · exact h
        · omega
      exact hav (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y) r (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) c)
        hlt hrinv (by simpa only [perm_apply_inv_self] using ⟨hyc, hcr⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this; omega

/-- For dominant `π`, the Rothe diagram `D(π)` equals the code diagram `codeDiagram π`. -/
theorem rotheDiagram_eq_codeDiagram_of_isDominant {π : SymmInf} (hπ : IsDominant π) :
    rotheDiagram π = codeDiagram π := by
  ext ⟨r, c⟩
  rw [mem_rotheDiagram_iff, mem_codeDiagram_iff_mem_inversionFinset hπ, mem_inversionFinset_iff,
    perm_apply_inv_self]

/-- Characterization (`def:dominant` (i)): `π` is dominant iff its Rothe diagram equals the
diagram of a partition (`YoungDiagram`). -/
theorem isDominant_iff_rotheDiagram_eq_youngDiagram (π : SymmInf) :
    IsDominant π ↔
      ∃ μ : YoungDiagram, (rotheDiagram π : Set (ℕ × ℕ)) = (μ : Set (ℕ × ℕ)) := by
  constructor
  · intro hπ
    refine ⟨dominantDiagram π hπ, ?_⟩
    ext ⟨r, c⟩
    simp [rotheDiagram_eq_codeDiagram_of_isDominant hπ]
  · rintro ⟨μ, hμ⟩
    have hdiag : ∀ r c : ℕ, (r, c) ∈ rotheDiagram π ↔ (r, c) ∈ μ := fun r c ↦ by
      simpa using congrArg (fun S : Set (ℕ × ℕ) ↦ (r, c) ∈ S) hμ
    have hcard : ∀ r : ℕ, μ.rowLen r = lehmerCode π r := fun r ↦ by
      have hr1 : ((rotheDiagram π).filter fun p ↦ p.1 = r).card = lehmerCode π r := by
        rw [rotheDiagram_def, Finset.filter_image]
        rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext h1 ((π : Equiv.Perm ℕ).injective h2))]
        rw [lehmerCode_apply]
      have hr2 : ((rotheDiagram π).filter fun p ↦ p.1 = r).card = μ.rowLen r := by
        rw [Finset.card_bij (t := Finset.range (μ.rowLen r)) (fun p _ ↦ p.2)
          (fun p hp ↦ by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
            have h1' : (r, p.2) ∈ rotheDiagram π := by
              rw [← h2]; exact h1
            exact Finset.mem_range.mpr (μ.mem_iff_lt_rowLen.mp ((hdiag _ _).mp h1')))
          (fun a ha b hb h ↦ Prod.ext ((Finset.mem_filter.mp ha).2.trans
            (Finset.mem_filter.mp hb).2.symm) h)
          (fun c hc ↦ ⟨(r, c), Finset.mem_filter.mpr
            ⟨(hdiag r c).mpr (μ.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc)), rfl⟩, rfl⟩),
          Finset.card_range]
      exact hr2.symm.trans hr1
    rw [isDominant_iff_succ_le]
    intro i
    rw [← hcard (i + 1), ← hcard i]
    exact μ.rowLen_anti _ _ (Nat.le_succ i)

/-- Dominance is invariant under inversion (`def:dominant`: `π` dominant ↔ `π⁻¹` dominant). -/
theorem isDominant_inv_iff (π : SymmInf) : IsDominant π⁻¹ ↔ IsDominant π := by
  rw [isDominant_iff_avoids132, isDominant_iff_avoids132]
  constructor
  · intro hav a b c hab hbc ⟨hac, hcb⟩
    exact hav ((π : Equiv.Perm ℕ) a) ((π : Equiv.Perm ℕ) c) ((π : Equiv.Perm ℕ) b)
      hac hcb (by simpa [perm_inv_apply_self] using ⟨hab, hbc⟩)
  · intro hav x y z hxy hyz ⟨hxz, hzy⟩
    exact hav (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) x) (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) z)
      (((π⁻¹ : SymmInf) : Equiv.Perm ℕ) y) hxz hzy
      (by simpa [perm_apply_inv_self] using ⟨hxy, hyz⟩)

/-- For dominant `π`, `r < lehmerCode π⁻¹ c` ↔ `c < lehmerCode π r`. -/
theorem lt_lehmerCode_inv_iff_lt_lehmerCode {π : SymmInf} (hπ : IsDominant π) (r c : ℕ) :
    r < lehmerCode π⁻¹ c ↔ c < lehmerCode π r := by
  have hπ' := (isDominant_inv_iff π).mpr hπ
  rw [← mem_codeDiagram_iff (w := π⁻¹) (p := (c, r)),
    ← mem_codeDiagram_iff (w := π) (p := (r, c)),
    mem_codeDiagram_iff_mem_inversionFinset hπ', inv_inv,
    mem_codeDiagram_iff_mem_inversionFinset hπ, mem_inversionFinset_iff,
    mem_inversionFinset_iff, perm_inv_apply_self, perm_apply_inv_self, and_comm]

/-- Characterization (`def:dominant` (ii)): for `π ∈ S_n`, `π` is dominant iff `π` has a unique
reduced pipe dream in `S_n` (whose crossings coincide with `codeDiagram π`). -/
theorem isDominant_iff_unique_pipeDream {n : ℕ} {π : SymmInf} (hπn : π ∈ symmSubgroup n) :
    IsDominant π ↔
      ∃ D₀ : PipeDream n, reducedPipeDreams n π = {D₀} ∧
        ∀ r : Fin n, ∀ c : Fin n, (r, c) ∈ D₀.crossings ↔ (r.val, c.val) ∈ codeDiagram π := by
  constructor
  · intro hdom
    refine ⟨bottomPipeDream hπn, reducedPipeDreams_of_isDominant hπn hdom, fun r c ↦ ?_⟩
    rw [mem_crossings_bottomPipeDream, mem_codeDiagram_iff]
  · rintro ⟨D₀, huniq, _⟩
    rw [← isSingleMonomial_schubertPoly_iff_isDominant (R := ℤ),
      schubertPoly_eq_sum_reducedPipeDreams hπn, huniq, Finset.sum_singleton, PipeDream.weight_def]
    exact ⟨D₀.rowWeight, rfl⟩

end DominantCharacterization

section CoverLemmaAndSets

/-- For `w ≤_L π` and `w ⋖ swapPerm a b * w` (`a < b`), `(w⁻¹ a, w⁻¹ b) ∈ Inv(π)` iff
`(a, b) ∈ Inv(π * w⁻¹)`. -/
theorem mem_inversionFinset_iff_mem_inversionFinset_mul_inv {π w : SymmInf} {a b : ℕ}
    (hab : a < b) (hcov : BruhatCover w (swapPerm a b * w)) :
    (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) ∈
        inversionFinset π ↔
      (a, b) ∈ inversionFinset (π * w⁻¹) := by
  have hlt := ((bruhatCover_swapPerm_mul_iff hab w).mp hcov).1
  simp only [mem_inversionFinset_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    hlt, hab, true_and]

/-- Forward implication of `prop:cover lemma` (no dominant hypothesis needed):
if `w ⋖ swapPerm a b * w` and `swapPerm a b * w ≤_L π`, then `(w⁻¹ a, w⁻¹ b) ∈ Inv(π)`. -/
theorem mem_inversionFinset_of_bruhatCover_of_leftWeakLE {π w : SymmInf} {a b : ℕ}
    (hab : a < b) (hcov : BruhatCover w (swapPerm a b * w))
    (hle : LeftWeakLE (swapPerm a b * w) π) :
    (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) ∈
      inversionFinset π := by
  have hlt := ((bruhatCover_swapPerm_mul_iff hab w).mp hcov).1
  have hmem : (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a,
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) ∈ inversionFinset (swapPerm a b * w) := by
    rw [mem_inversionFinset_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Function.comp_apply, perm_apply_inv_self, perm_apply_inv_self, coe_swapPerm,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨hlt, hab⟩
  exact leftWeakLE_iff_inversionFinset_subset.mp hle hmem

/-- Proposition (`prop:cover lemma`, strengthened to drop the redundant `IsDominant π` hypothesis):
for `w ≤_L π` and `w ⋖ t_{ab} w` (`a < b`), `t_{ab} w ≤_L π` iff `(w⁻¹ a, w⁻¹ b) ∈ Inv(π)`
(equivalently `(a, b) ∈ Inv(π w⁻¹)`). -/
theorem leftWeakLE_swapPerm_mul_iff_mem_inversionFinset {π w : SymmInf}
    (hwπ : LeftWeakLE w π) {a b : ℕ} (hab : a < b)
    (hcov : BruhatCover w (swapPerm a b * w)) :
    LeftWeakLE (swapPerm a b * w) π ↔
      (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) ∈
        inversionFinset π := by
  refine ⟨mem_inversionFinset_of_bruhatCover_of_leftWeakLE hab hcov, fun hpinv ↦ ?_⟩
  rw [leftWeakLE_iff_inversionFinset_subset]
  intro ⟨i, j⟩ hij
  rw [mem_inversionFinset_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    Function.comp_apply, coe_swapPerm] at hij
  rcases hij with ⟨hlt, hgt⟩
  have hcov_spec := (bruhatCover_swapPerm_mul_iff hab w).mp hcov
  have hwsub : inversionFinset w ⊆ inversionFinset π :=
    leftWeakLE_iff_inversionFinset_subset.mp hwπ
  have hpinv' := mem_inversionFinset_iff.mp hpinv
  dsimp only at hpinv'
  set u := (w : Equiv.Perm ℕ) i
  set v := (w : Equiv.Perm ℕ) j
  have huv_ne : u ≠ v := (w : Equiv.Perm ℕ).injective.ne hlt.ne
  by_cases hua : u = a
  · by_cases hvb : v = b
    · have hi : i = ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a := by simp [← hua, u]
      have hj : j = ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by simp [← hvb, v]
      rwa [hi, hj]
    · have hv_ne_a : v ≠ a := fun h ↦ huv_ne (hua.trans h.symm)
      rw [hua, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv_ne_a hvb] at hgt
      rcases lt_or_gt_of_ne hv_ne_a with hva | hav_lt
      · exact hwsub (mem_inversionFinset_iff.mpr ⟨hlt, by change v < u; omega⟩)
      · have hvb_lt : a < v ∧ v < b := ⟨hav_lt, hgt⟩
        have hwi_a : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a = i := by simp [← hua, u]
        have hwi_v : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) v = j := by simp [v]
        have hjb_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b < j := by
          rcases lt_trichotomy j (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) with h | h | h
          · exact absurd ⟨by rw [hwi_a, hwi_v]; exact hlt, by rw [hwi_v]; exact h⟩
              (hcov_spec.2 v hvb_lt.1 hvb_lt.2)
          · exact absurd (congrArg (w : Equiv.Perm ℕ) h) (by simpa [v] using hvb)
          · exact h
        have hbv_inv : (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b, j) ∈ inversionFinset w := by
          rw [mem_inversionFinset_iff, perm_apply_inv_self]; exact ⟨hjb_lt, hvb_lt.2⟩
        have hbv_pinv := mem_inversionFinset_iff.mp (hwsub hbv_inv)
        dsimp only at hbv_pinv
        rw [hwi_a] at hpinv'
        exact mem_inversionFinset_iff.mpr ⟨hlt, hbv_pinv.2.trans hpinv'.2⟩
  · by_cases hub : u = b
    · have hv_ne_b : v ≠ b := fun h ↦ huv_ne (hub.trans h.symm)
      by_cases hva : v = a
      · rw [hub, hva, Equiv.swap_apply_right, Equiv.swap_apply_left] at hgt; omega
      · rw [hub, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hv_ne_b] at hgt
        exact hwsub (mem_inversionFinset_iff.mpr ⟨hlt, by change v < u; omega⟩)
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub] at hgt
      by_cases hva : v = a
      · rw [hva, Equiv.swap_apply_left] at hgt
        exact hwsub (mem_inversionFinset_iff.mpr ⟨hlt, by change v < u; omega⟩)
      · by_cases hvb : v = b
        · rw [hvb, Equiv.swap_apply_right] at hgt
          rcases lt_or_gt_of_ne hub with hub_lt | hbu_lt
          · have hua_lt : a < u ∧ u < b := ⟨hgt, hub_lt⟩
            have hwi_u : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) u = i := by simp [u]
            have hwi_b : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b = j := by simp [← hvb, v]
            have hia_lt : i < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a := by
              rcases lt_trichotomy i (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) with h | h | h
              · exact h
              · exact absurd (congrArg (w : Equiv.Perm ℕ) h) (by simpa [u] using hua)
              · exact absurd ⟨by rw [hwi_u]; exact h, by rw [hwi_u, hwi_b]; exact hlt⟩
                  (hcov_spec.2 u hua_lt.1 hua_lt.2)
            have hia_inv : (i, ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) ∈ inversionFinset w := by
              rw [mem_inversionFinset_iff, perm_apply_inv_self]; exact ⟨hia_lt, hua_lt.1⟩
            have hia_pinv := mem_inversionFinset_iff.mp (hwsub hia_inv)
            dsimp only at hia_pinv
            rw [hwi_b] at hpinv'
            exact mem_inversionFinset_iff.mpr ⟨hlt, hpinv'.2.trans hia_pinv.2⟩
          · exact hwsub (mem_inversionFinset_iff.mpr ⟨hlt, by change v < u; omega⟩)
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb] at hgt
          exact hwsub (mem_inversionFinset_iff.mpr ⟨hlt, hgt⟩)

/-- Equivalent `Inv(π * w⁻¹)` form of `prop:cover lemma`. -/
theorem leftWeakLE_swapPerm_mul_iff_mem_inversionFinset_mul_inv {π w : SymmInf}
    (hwπ : LeftWeakLE w π) {a b : ℕ} (hab : a < b)
    (hcov : BruhatCover w (swapPerm a b * w)) :
    LeftWeakLE (swapPerm a b * w) π ↔ (a, b) ∈ inversionFinset (π * w⁻¹) := by
  rw [leftWeakLE_swapPerm_mul_iff_mem_inversionFinset hwπ hab hcov,
    mem_inversionFinset_iff_mem_inversionFinset_mul_inv hab hcov]

/-- Cover index set `A(w, t_{ab} w) = {k > b | w⁻¹ a < w⁻¹ k < w⁻¹ b}`. -/
noncomputable def coverSetA (w : SymmInf) (a b : ℕ) : Finset ℕ :=
  ((inversionFinset w⁻¹).filter fun p ↦ p.1 = b).image (fun p ↦ p.2) |>.filter fun k ↦
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k

theorem coverSetA_def (w : SymmInf) (a b : ℕ) :
    coverSetA w a b =
      (((inversionFinset w⁻¹).filter fun p ↦ p.1 = b).image (fun p ↦ p.2)).filter fun k ↦
        ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
  rw [coverSetA]

@[simp, grind =]
theorem mem_coverSetA_iff {w : SymmInf} {a b k : ℕ} :
    k ∈ coverSetA w a b ↔
      b < k ∧
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k ∧
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
  rw [coverSetA_def]
  simp only [Finset.mem_filter, Finset.mem_image, mem_inversionFinset_iff, Prod.exists]
  constructor
  · rintro ⟨⟨b', k', ⟨⟨h1, h2⟩, rfl⟩, rfl⟩, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨b, k, ⟨⟨h1, h3⟩, rfl⟩, rfl⟩, h2⟩

/-- Cover index set `B(w, t_{ab} w) = {k > b | π (w⁻¹ b) < π (w⁻¹ k) < π (w⁻¹ a)}`. -/
noncomputable def coverSetB (π w : SymmInf) (a b : ℕ) : Finset ℕ :=
  ((inversionFinset (π * w⁻¹)).filter fun p ↦ p.1 = a).image (fun p ↦ p.2) |>.filter fun k ↦
    b < k ∧
      (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) <
        (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k)

theorem coverSetB_def (π w : SymmInf) (a b : ℕ) :
    coverSetB π w a b =
      (((inversionFinset (π * w⁻¹)).filter fun p ↦ p.1 = a).image (fun p ↦ p.2)).filter
        fun k ↦ b < k ∧
          (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) <
            (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) := by
  rw [coverSetB]

@[simp, grind =]
theorem mem_coverSetB_iff {π w : SymmInf} {a b k : ℕ} (hab : a < b) :
    k ∈ coverSetB π w a b ↔
      b < k ∧
      (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) <
        (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∧
      (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) <
        (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) := by
  rw [coverSetB_def]
  simp only [Finset.mem_filter, Finset.mem_image, mem_inversionFinset_iff, Prod.exists,
    Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨⟨a', k', ⟨⟨_, h2⟩, rfl⟩, rfl⟩, h3, h4⟩
    exact ⟨h3, h4, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨a, k, ⟨⟨hab.trans h1, h3⟩, rfl⟩, rfl⟩, h1, h2⟩

/-- When `w ∈ symmSubgroup n` and `b < n`, every element of `coverSetA w a b` lies below `n`. -/
theorem lt_of_mem_coverSetA {n a b k : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup n)
    (hb : b < n) (hk : k ∈ coverSetA w a b) : k < n := by
  rcases mem_coverSetA_iff.mp hk with ⟨_, _, hlt⟩
  by_contra! hkn
  have h1 : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k = k := (inv_mem hw) k hkn
  have h2 := apply_lt_of_mem_symmSubgroup (inv_mem hw) hb
  omega

/-- When `w, π ∈ symmSubgroup n` and `a < b < n`, every element of `coverSetB π w a b` lies
below `n`. -/
theorem lt_of_mem_coverSetB {n a b k : ℕ} {π w : SymmInf} (hπ : π ∈ symmSubgroup n)
    (hw : w ∈ symmSubgroup n) (hab : a < b) (ha : a < n) (hk : k ∈ coverSetB π w a b) :
    k < n := by
  rcases (mem_coverSetB_iff hab).mp hk with ⟨_, _, hlt⟩
  by_contra! hkn
  have h1 : (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) = k := by
    rw [(inv_mem hw) k hkn, hπ k hkn]
  have h2 := apply_lt_of_mem_symmSubgroup hπ (apply_lt_of_mem_symmSubgroup (inv_mem hw) ha)
  omega

/-- Nontrivial witness for `coverSetA` and `coverSetB`: for `w = 1` and
`π = longestPerm 2 * simpleReflection 1` (`[2, 0, 1]`), `2 ∈ coverSetB π 1 0 1` whereas
`coverSetA 1 0 1 = ∅`. -/
theorem coverSet_witness_dominant :
    IsDominant (longestPerm 2 * simpleReflection 1) ∧
    2 ∈ coverSetB (longestPerm 2 * simpleReflection 1) 1 0 1 ∧ coverSetA 1 0 1 = ∅ := by
  have hval : ∀ x : ℕ, ((longestPerm 2 * simpleReflection 1 : SymmInf) : Equiv.Perm ℕ) x =
      if x = 0 then 2 else if x = 1 then 0 else if x = 2 then 1 else x := fun x ↦ by
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x by omega) with rfl | rfl | rfl | hx
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), longestPerm_apply_of_le (by omega)]
      rfl
    · rw [Equiv.swap_apply_left, longestPerm_apply_of_le (by omega)]
      rfl
    · rw [Equiv.swap_apply_right, longestPerm_apply_of_le (by omega)]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), longestPerm_apply_of_gt hx]
      split_ifs <;> omega
  refine ⟨(isDominant_iff_avoids132 _).mpr fun a b c hab hbc hpat ↦ ?_,
    (mem_coverSetB_iff (by omega)).mpr ⟨by omega, ?_⟩, ?_⟩
  · rw [hval a, hval b, hval c] at hpat; split_ifs at hpat <;> omega
  · simp only [inv_one, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]
    rw [hval 1, hval 2, hval 0]
    decide
  · ext k
    simp only [mem_coverSetA_iff, inv_one, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq,
      Finset.notMem_empty, iff_false, not_and]
    intro _ _ _; omega

end CoverLemmaAndSets

end Papers.arxiv_2508_11879
