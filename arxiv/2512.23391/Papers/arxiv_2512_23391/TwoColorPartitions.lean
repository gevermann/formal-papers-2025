module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Two-Color Partitions: Base Carriers and Partition Splitting

Base carriers for two-color integer partitions in red and blue (`PartColor`, `ColoredPart`,
`TwoColorPartition`) ordered so that `\lambda_b > \lambda_r`, together with the canonical bijection
`twoColorPartitionEquiv` splitting a two-color partition into its blue and red `Nat.Partition`
components, for `arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- `Papers.arxiv_2512_23391.PartColor`: two colors (`red` and `blue`) with `red < blue`.
- `Papers.arxiv_2512_23391.ColoredPart`: colored part `(size, color)` ordered by
  `\lambda_b > \lambda_r`.
- `Papers.arxiv_2512_23391.TwoColorPartition`: multiset of positive colored parts summing to `n`,
  with `ofList` constructor and `Unique (TwoColorPartition 0)`.
- `Papers.arxiv_2512_23391.twoColorPartitionEquiv`: equivalence between `TwoColorPartition n`
  and pairs `(Nat.Partition k, Nat.Partition (n - k))`.

## Source correspondence

Source file: `GEA-MEL_2-color_even1colr.tex`:

- Section 1 (`\lambda_b \ge \lambda_r`, `TwoColorPartition`): `PartColor`, `ColoredPart`,
  `TwoColorPartition`, `twoColorPartitionEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23391

/-! ### Part Colors and Colored Parts -/

/-- The two colors (`red` and `blue`) for parts of a two-color partition. -/
inductive PartColor : Type
  | red : PartColor
  | blue : PartColor
deriving DecidableEq, Repr

namespace PartColor

instance instFintype : Fintype PartColor where
  elems := {.red, .blue}
  complete x := by cases x <;> simp

/-- Numeric rank on `PartColor` realizing `red < blue` (`\lambda_b > \lambda_r`). -/
def toNat : PartColor → ℕ
  | .red => 0
  | .blue => 1

@[simp] theorem toNat_red : toNat .red = 0 := by simp [toNat]
@[simp] theorem toNat_blue : toNat .blue = 1 := by simp [toNat]

theorem toNat_injective : Function.Injective toNat
  | .red, .red, _ => rfl
  | .blue, .blue, _ => rfl

instance instLinearOrder : LinearOrder PartColor := LinearOrder.lift' toNat toNat_injective

theorem le_def (a b : PartColor) : (a ≤ b) ↔ a.toNat ≤ b.toNat := Iff.rfl
theorem lt_def (a b : PartColor) : (a < b) ↔ a.toNat < b.toNat := Iff.rfl

@[simp] theorem red_lt_blue : PartColor.red < PartColor.blue := by rw [lt_def]; simp
theorem red_le_blue : PartColor.red ≤ PartColor.blue := by rw [le_def]; simp
@[simp] theorem not_blue_le_red : ¬ (PartColor.blue ≤ PartColor.red) := by rw [le_def]; simp
@[simp] theorem not_blue_lt_red : ¬ (PartColor.blue < PartColor.red) := by rw [lt_def]; simp
@[simp] theorem le_blue (c : PartColor) : c ≤ PartColor.blue := by cases c <;> simp [le_def]
@[simp] theorem red_le (c : PartColor) : PartColor.red ≤ c := by cases c <;> simp [le_def]

theorem ne_blue_iff {c : PartColor} : c ≠ .blue ↔ c = .red := by cases c <;> simp
theorem ne_red_iff {c : PartColor} : c ≠ .red ↔ c = .blue := by cases c <;> simp

end PartColor

/-- A colored integer part consisting of a natural-number size and a `PartColor`. -/
@[ext]
structure ColoredPart where
  /-- Size of the part. -/
  size : ℕ
  /-- Color of the part (`red` or `blue`). -/
  color : PartColor
deriving DecidableEq, Repr

namespace ColoredPart

instance instLE : LE ColoredPart where
  le x y := x.size < y.size ∨ (x.size = y.size ∧ x.color ≤ y.color)

instance instLT : LT ColoredPart where
  lt x y := x.size < y.size ∨ (x.size = y.size ∧ x.color < y.color)

@[simp]
theorem le_iff (x y : ColoredPart) :
    x ≤ y ↔ x.size < y.size ∨ (x.size = y.size ∧ x.color ≤ y.color) := Iff.rfl

@[simp]
theorem lt_iff (x y : ColoredPart) :
    x < y ↔ x.size < y.size ∨ (x.size = y.size ∧ x.color < y.color) := Iff.rfl

instance instDecidableLE : DecidableLE ColoredPart := fun x y ↦
  inferInstanceAs (Decidable (x.size < y.size ∨ (x.size = y.size ∧ x.color ≤ y.color)))

instance instDecidableLT : DecidableLT ColoredPart := fun x y ↦
  inferInstanceAs (Decidable (x.size < y.size ∨ (x.size = y.size ∧ x.color < y.color)))

instance instLinearOrder : LinearOrder ColoredPart where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl x := Or.inr ⟨rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨h1, c1⟩ <;> rcases hyz with h2 | ⟨h2, c2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, le_trans c1 c2⟩
  lt_iff_le_not_ge x y := by
    rw [le_iff, le_iff, lt_iff]
    cases x with | mk _ cx => cases y with | mk _ cy => cases cx <;> cases cy <;> simp <;> omega
  le_antisymm x y hxy hyx := by
    rw [le_iff] at hxy hyx
    cases x with | mk _ cx => cases y with | mk _ cy => cases cx <;> cases cy <;> simp_all <;> omega
  le_total x y := by
    rw [le_iff, le_iff]
    cases x with | mk _ cx => cases y with | mk _ cy => cases cx <;> cases cy <;> simp <;> omega
  toDecidableLE := instDecidableLE
  toDecidableLT := instDecidableLT

theorem red_lt_blue (m : ℕ) : (⟨m, .red⟩ : ColoredPart) < ⟨m, .blue⟩ := by simp
theorem red_le_blue (m : ℕ) : (⟨m, .red⟩ : ColoredPart) ≤ ⟨m, .blue⟩ := by simp

end ColoredPart

/-! ### Two-Color Integer Partitions -/

/-- A two-color integer partition of `n` is a multiset of positive-size colored parts whose sizes
sum to `n`. -/
@[ext]
structure TwoColorPartition (n : ℕ) where
  /-- Multiset of colored parts. -/
  parts : Multiset ColoredPart
  /-- Every part has positive size. -/
  parts_pos : ∀ {x}, x ∈ parts → 0 < x.size
  /-- The part sizes sum to `n`. -/
  parts_sum : (parts.map ColoredPart.size).sum = n
deriving DecidableEq

namespace TwoColorPartition

attribute [local grind →] parts_pos

@[grind →]
theorem le_of_mem_parts {n : ℕ} {π : TwoColorPartition n} {x : ColoredPart} (hx : x ∈ π.parts) :
    x.size ≤ n := by
  simpa [π.parts_sum] using Multiset.le_sum_of_mem (Multiset.mem_map_of_mem ColoredPart.size hx)

/-- Construct a `TwoColorPartition n` from an explicit list of colored parts. -/
def ofList (n : ℕ) (l : List ColoredPart) (hl : ∀ x ∈ l, 0 < x.size)
    (hs : (l.map ColoredPart.size).sum = n) : TwoColorPartition n where
  parts := l
  parts_pos hx := hl _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hs

@[simp]
theorem ofList_parts (n : ℕ) (l : List ColoredPart) (hl : ∀ x ∈ l, 0 < x.size)
    (hs : (l.map ColoredPart.size).sum = n) : (ofList n l hl hs).parts = l := by
  dsimp [ofList]

@[simp]
theorem twoColorPartition_zero_parts (π : TwoColorPartition 0) : π.parts = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
  have hpos := π.parts_pos hx; have hle := le_of_mem_parts hx; omega

instance instUniqueZero : Unique (TwoColorPartition 0) where
  default := ⟨0, fun hx ↦ absurd hx (Multiset.notMem_zero _), by simp⟩
  uniq π := TwoColorPartition.ext (twoColorPartition_zero_parts π)

end TwoColorPartition
attribute [local grind →] TwoColorPartition.parts_pos

/-- Splitting a multiset of `ColoredPart` into blue parts and red parts reconstructs the whole
multiset. -/
theorem filter_blue_add_red (s : Multiset ColoredPart) :
    s.filter (fun x ↦ x.color = .blue) + s.filter (fun x ↦ x.color = .red) = s := by
  rw [Multiset.filter_congr fun x _ ↦ PartColor.ne_blue_iff.symm, Multiset.filter_add_not]

private theorem sigma_prod_parts_ext {n : ℕ}
    {x y : Σ k : Fin (n + 1), Nat.Partition k.1 × Nat.Partition (n - k.1)}
    (h1 : x.1 = y.1) (h2 : x.2.1.parts = y.2.1.parts) (h3 : x.2.2.parts = y.2.2.parts) :
    x = y := by
  obtain ⟨k₁, p₁, q₁⟩ := x; obtain ⟨k₂, p₂, q₂⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk k₁) (Prod.ext (Nat.Partition.ext h2) (Nat.Partition.ext h3))

/-- Canonical bijection splitting a `TwoColorPartition n` into its blue parts (forming a
partition of `k ≤ n`) and its red parts (forming a partition of `n - k`). -/
def twoColorPartitionEquiv (n : ℕ) :
    TwoColorPartition n ≃ Σ k : Fin (n + 1), Nat.Partition k.1 × Nat.Partition (n - k.1) where
  toFun π :=
    let bParts := (π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size
    let rParts := (π.parts.filter fun x ↦ x.color = .red).map ColoredPart.size
    have hsum : bParts.sum + rParts.sum = n := by
      change ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).sum +
          ((π.parts.filter fun x ↦ x.color = .red).map ColoredPart.size).sum = n
      rw [← Multiset.sum_add, ← Multiset.map_add, filter_blue_add_red, π.parts_sum]
    let k : Fin (n + 1) := ⟨bParts.sum, Nat.lt_succ_of_le (by omega)⟩
    ⟨k, ⟨bParts, fun hi ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
      exact π.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩,
      ⟨rParts, fun hi ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hi
        exact π.parts_pos (Multiset.mem_of_mem_filter hx),
        by change rParts.sum = n - bParts.sum; omega⟩⟩
  invFun y :=
    have hk : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
    ⟨y.2.1.parts.map (fun m ↦ ⟨m, .blue⟩) + y.2.2.parts.map (fun m ↦ ⟨m, .red⟩),
      fun hx ↦ by
        rcases Multiset.mem_add.mp hx with hx | hx
        · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx; exact y.2.1.parts_pos hm
        · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx; exact y.2.2.parts_pos hm,
      by
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
        have hb : (y.2.1.parts.map (ColoredPart.size ∘ fun m ↦ ⟨m, .blue⟩)).sum = y.1.1 := by
          simpa using y.2.1.parts_sum
        have hr : (y.2.2.parts.map (ColoredPart.size ∘ fun m ↦ ⟨m, .red⟩)).sum = n - y.1.1 := by
          simpa using y.2.2.parts_sum
        rw [hb, hr, Nat.add_sub_of_le hk]⟩
  left_inv π := by
    refine TwoColorPartition.ext ?_; dsimp
    have hb : ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).map
        (fun m ↦ (⟨m, .blue⟩ : ColoredPart)) = π.parts.filter fun x ↦ x.color = .blue := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (π.parts.filter fun x ↦ x.color = .blue)]
      exact Multiset.map_congr rfl fun x hx ↦ ColoredPart.ext rfl (Multiset.mem_filter.mp hx).2.symm
    have hr : ((π.parts.filter fun x ↦ x.color = .red).map ColoredPart.size).map
        (fun m ↦ (⟨m, .red⟩ : ColoredPart)) = π.parts.filter fun x ↦ x.color = .red := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (π.parts.filter fun x ↦ x.color = .red)]
      exact Multiset.map_congr rfl fun x hx ↦ ColoredPart.ext rfl (Multiset.mem_filter.mp hx).2.symm
    rw [hb, hr, filter_blue_add_red]
  right_inv y := by
    obtain ⟨k, p, q⟩ := y
    have hfb : (p.parts.map (fun m ↦ (⟨m, .blue⟩ : ColoredPart)) +
        q.parts.map (fun m ↦ (⟨m, .red⟩ : ColoredPart))).filter (fun x ↦ x.color = .blue) =
        p.parts.map (fun m ↦ ⟨m, .blue⟩) := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, add_zero]
      · intro x hx; obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; simp
      · intro x hx; obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; rfl
    have hfr : (p.parts.map (fun m ↦ (⟨m, .blue⟩ : ColoredPart)) +
        q.parts.map (fun m ↦ (⟨m, .red⟩ : ColoredPart))).filter (fun x ↦ x.color = .red) =
        q.parts.map (fun m ↦ ⟨m, .red⟩) := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add, Multiset.filter_eq_self.mpr]
      · intro x hx; obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; rfl
      · intro x hx; obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; simp
    have hmb : (p.parts.map (fun m ↦ (⟨m, .blue⟩ : ColoredPart))).map ColoredPart.size =
        p.parts := by rw [Multiset.map_map]; simp
    have hmr : (q.parts.map (fun m ↦ (⟨m, .red⟩ : ColoredPart))).map ColoredPart.size =
        q.parts := by rw [Multiset.map_map]; simp
    refine sigma_prod_parts_ext (Fin.ext ?_) ?_ ?_
    · dsimp; rw [hfb, hmb, p.parts_sum]
    · dsimp; rw [hfb, hmb]
    · dsimp; rw [hfr, hmr]

@[simp]
theorem twoColorPartitionEquiv_apply_fst_val (n : ℕ) (π : TwoColorPartition n) :
    (twoColorPartitionEquiv n π).1.1 =
      ((π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size).sum := by
  dsimp [twoColorPartitionEquiv]

@[simp]
theorem twoColorPartitionEquiv_apply_snd_fst_parts (n : ℕ) (π : TwoColorPartition n) :
    (twoColorPartitionEquiv n π).2.1.parts =
      (π.parts.filter fun x ↦ x.color = .blue).map ColoredPart.size := by
  dsimp [twoColorPartitionEquiv]

@[simp]
theorem twoColorPartitionEquiv_apply_snd_snd_parts (n : ℕ) (π : TwoColorPartition n) :
    (twoColorPartitionEquiv n π).2.2.parts =
      (π.parts.filter fun x ↦ x.color = .red).map ColoredPart.size := by
  dsimp [twoColorPartitionEquiv]

@[simp]
theorem twoColorPartitionEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : Fin (n + 1), Nat.Partition k.1 × Nat.Partition (n - k.1)) :
    ((twoColorPartitionEquiv n).symm y).parts =
      y.2.1.parts.map (fun m ↦ ⟨m, .blue⟩) + y.2.2.parts.map (fun m ↦ ⟨m, .red⟩) := by
  dsimp [twoColorPartitionEquiv]

instance instFintype (n : ℕ) : Fintype (TwoColorPartition n) :=
  Fintype.ofEquiv _ (twoColorPartitionEquiv n).symm

end Papers.arxiv_2512_23391
