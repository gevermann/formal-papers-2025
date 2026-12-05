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

public import Papers.arxiv_2512_23391.TwoColorPartitions
public import PaperLib.Combinatorics.Overpartition.Basic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Partition Families `F`, `F0`–`F3`, `H`, `H0`–`H3` and Blue Minimal Excludant

The partition families `\mathcal{F}(n)`, `\mathcal{F}_0(n)`–`\mathcal{F}_3(n)`, `\mathcal{H}(n)`,
`\mathcal{H}_0(n)`–`\mathcal{H}_3(n)`, explicit bijections with overpartitions and odd
overpartitions (`fSetEquiv`, `hSetEquiv`, `hSetEvenOddEquiv`, `F_eq_overpartitionCount`,
`H_eq_oddOverpartitionCount`), and the blue-restricted minimal excludant (`mexBlue`, `pBlue`,
`pBarBlue`) for `arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- `Papers.arxiv_2512_23391.IsEvenBlueOnly`, `Papers.arxiv_2512_23391.FSet`,
  `Papers.arxiv_2512_23391.F`, `Papers.arxiv_2512_23391.fSetEquiv`,
  `Papers.arxiv_2512_23391.F_eq_sum_antidiagonal`,
  `Papers.arxiv_2512_23391.F_eq_overpartitionCount`
- `Papers.arxiv_2512_23391.oddRedCount`, `Papers.arxiv_2512_23391.evenPartCount`,
  `Papers.arxiv_2512_23391.F0Set`–`Papers.arxiv_2512_23391.F3Set`,
  `Papers.arxiv_2512_23391.F0`–`Papers.arxiv_2512_23391.F3`,
  `Papers.arxiv_2512_23391.F0_add_F1`, `Papers.arxiv_2512_23391.F2_add_F3`
- `Papers.arxiv_2512_23391.IsPartSize`, `Papers.arxiv_2512_23391.mexBlue`,
  `Papers.arxiv_2512_23391.pBlue`, `Papers.arxiv_2512_23391.pBarBlue`
- `Papers.arxiv_2512_23391.IsColorDistinct`, `Papers.arxiv_2512_23391.HSet`,
  `Papers.arxiv_2512_23391.H`, `Papers.arxiv_2512_23391.hSetEquiv`,
  `Papers.arxiv_2512_23391.hSetEvenOddEquiv`,
  `Papers.arxiv_2512_23391.H_eq_oddOverpartitionCount`,
  `Papers.arxiv_2512_23391.H0Set`–`Papers.arxiv_2512_23391.H3Set`,
  `Papers.arxiv_2512_23391.H0`–`Papers.arxiv_2512_23391.H3`,
  `Papers.arxiv_2512_23391.H0_add_H1`, `Papers.arxiv_2512_23391.H2_add_H3`

## Source correspondence

Source file: `GEA-MEL_2-color_even1colr.tex`:

- Section 1: `IsEvenBlueOnly`, `FSet`, `F`, `F_eq_overpartitionCount`.
- Section 1: `oddRedCount`, `evenPartCount`, `F0Set`–`F3Set`, `F0`–`F3`,
  `F0_add_F1`, `F2_add_F3`.
- Section 1 (blue minimal excludant): `IsPartSize`, `mexBlue`, `pBlue`, `pBarBlue`.
- Section 2: `IsColorDistinct`, `HSet`, `H`, `hSetEquiv`, `hSetEvenOddEquiv`,
  `H_eq_oddOverpartitionCount`, `H0Set`–`H3Set`, `H0`–`H3`, `H0_add_H1`, `H2_add_H3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23391

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Partitions with Even Parts Only in Blue (`FSet`, `F`, and `F0`–`F3`) -/

/-- A two-color partition satisfies `IsEvenBlueOnly` if every even part is colored blue. -/
def IsEvenBlueOnly {n : ℕ} (π : TwoColorPartition n) : Prop :=
  ∀ x ∈ π.parts, Even x.size → x.color = .blue

theorem IsEvenBlueOnly_def {n : ℕ} (π : TwoColorPartition n) :
    IsEvenBlueOnly π ↔ ∀ x ∈ π.parts, Even x.size → x.color = .blue := by
  dsimp [IsEvenBlueOnly]; rfl

@[simp, grind =]
theorem isEvenBlueOnly_iff {n : ℕ} {π : TwoColorPartition n} :
    IsEvenBlueOnly π ↔ ∀ x ∈ π.parts, Even x.size → x.color = .blue := by
  dsimp [IsEvenBlueOnly]; rfl

instance instDecidableIsEvenBlueOnly {n : ℕ} (π : TwoColorPartition n) :
    Decidable (IsEvenBlueOnly π) :=
  inferInstanceAs (Decidable (∀ x ∈ π.parts, Even x.size → x.color = .blue))

/-- The finite set `\mathcal{F}(n)` of two-color partitions of `n` whose even parts occur only in
blue. -/
def FSet (n : ℕ) : Finset (TwoColorPartition n) := Finset.univ.filter IsEvenBlueOnly

theorem FSet_def (n : ℕ) : FSet n = Finset.univ.filter IsEvenBlueOnly := by dsimp [FSet]

@[simp, grind =]
theorem mem_FSet {n : ℕ} {π : TwoColorPartition n} : π ∈ FSet n ↔ IsEvenBlueOnly π := by
  simp [FSet_def]

/-- The counting function `F(n) = |\mathcal{F}(n)|`. -/
def F (n : ℕ) : ℕ := (FSet n).card

theorem F_def (n : ℕ) : F n = (FSet n).card := by dsimp [F]

private theorem sigma_prod_sub_right_parts_ext {n : ℕ}
    {x y : Σ k : Fin (n + 1),
      Nat.Partition k.1 × {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}}
    (h1 : x.1 = y.1) (h2 : x.2.1.parts = y.2.1.parts)
    (h3 : x.2.2.1.parts = y.2.2.1.parts) : x = y := by
  obtain ⟨k₁, p₁, ⟨q₁, _⟩⟩ := x; obtain ⟨k₂, p₂, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk k₁)
    (Prod.ext (Nat.Partition.ext h2) (Subtype.ext (Nat.Partition.ext h3)))

/-- Canonical bijection splitting `\mathcal{F}(n)` into blue parts (an unrestricted partition of
`k ≤ n`) and red parts (an odd-parts partition of `n - k`). -/
def fSetEquiv (n : ℕ) :
    {π : TwoColorPartition n // π ∈ FSet n} ≃
      Σ k : Fin (n + 1),
        Nat.Partition k.1 × {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)} where
  toFun x :=
    let y := twoColorPartitionEquiv n x.1
    have hx : IsEvenBlueOnly x.1 := mem_FSet.mp x.2
    ⟨y.1, y.2.1, ⟨y.2.2, by
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro m hm heven
      have hm' : m ∈ (x.1.parts.filter fun z ↦ z.color = .red).map ColoredPart.size := by
        simpa [y] using hm
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hm'
      have hcol : z.color = .red := (Multiset.mem_filter.mp hz).2
      have hblue : z.color = .blue := hx z (Multiset.mem_of_mem_filter hz) heven
      rw [hcol] at hblue; exact absurd hblue (by decide)⟩⟩
  invFun y :=
    ⟨(twoColorPartitionEquiv n).symm ⟨y.1, y.2.1, y.2.2.1⟩, by
      rw [mem_FSet, isEvenBlueOnly_iff]; intro x hx heven
      rw [twoColorPartitionEquiv_symm_apply_parts] at hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx; rfl
      · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
        have hodd : ∀ i ∈ y.2.2.1.parts, Odd i := by
          simpa [Nat.Partition.odds, Nat.Partition.restricted] using y.2.2.2
        exact absurd heven (Nat.not_even_iff_odd.mpr (hodd m hm))⟩
  left_inv x := Subtype.ext ((twoColorPartitionEquiv n).left_inv x.1)
  right_inv y := by
    obtain ⟨k, p, ⟨q, hq⟩⟩ := y
    have hr := (twoColorPartitionEquiv n).apply_symm_apply ⟨k, p, q⟩
    refine sigma_prod_sub_right_parts_ext ?_ ?_ ?_
    · change ((twoColorPartitionEquiv n ((twoColorPartitionEquiv n).symm ⟨k, p, q⟩)).1) = k
      rw [hr]
    · change ((twoColorPartitionEquiv n
        ((twoColorPartitionEquiv n).symm ⟨k, p, q⟩)).2.1).parts = p.parts; rw [hr]
    · change ((twoColorPartitionEquiv n
        ((twoColorPartitionEquiv n).symm ⟨k, p, q⟩)).2.2).parts = q.parts; rw [hr]

@[simp]
theorem fSetEquiv_apply_fst_val (n : ℕ) (x : {π : TwoColorPartition n // π ∈ FSet n}) :
    (fSetEquiv n x).1.1 =
      ((x.1.parts.filter fun y ↦ y.color = .blue).map ColoredPart.size).sum := by
  dsimp [fSetEquiv]; simp

@[simp]
theorem fSetEquiv_apply_snd_fst_parts (n : ℕ) (x : {π : TwoColorPartition n // π ∈ FSet n}) :
    (fSetEquiv n x).2.1.parts =
      (x.1.parts.filter fun y ↦ y.color = .blue).map ColoredPart.size := by
  dsimp [fSetEquiv]; simp

@[simp]
theorem fSetEquiv_apply_snd_snd_parts (n : ℕ) (x : {π : TwoColorPartition n // π ∈ FSet n}) :
    (fSetEquiv n x).2.2.1.parts =
      (x.1.parts.filter fun y ↦ y.color = .red).map ColoredPart.size := by
  dsimp [fSetEquiv]; simp

@[simp]
theorem fSetEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : Fin (n + 1),
      Nat.Partition k.1 × {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    ((fSetEquiv n).symm y).1.parts =
      y.2.1.parts.map (fun m ↦ ⟨m, .blue⟩) + y.2.2.1.parts.map (fun m ↦ ⟨m, .red⟩) := by
  dsimp [fSetEquiv]; simp

/-- Antidiagonal convolution formula for `F(n)` via unrestricted partitions and odd partitions. -/
theorem F_eq_sum_antidiagonal (n : ℕ) :
    F n = ∑ x ∈ Finset.antidiagonal n,
      Fintype.card (Nat.Partition x.1) * (Nat.Partition.odds x.2).card := by
  rw [F_def, ← Fintype.card_coe, Fintype.card_congr (fSetEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ Fintype.card (Nat.Partition k) * (Nat.Partition.odds (n - k)).card) (n + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Fintype.card (Nat.Partition a) * (Nat.Partition.odds b).card)]

/-- Equality `F(n) = \overline{p}(n)` between two-color partitions with evens only in blue and
overpartitions of `n`. -/
theorem F_eq_overpartitionCount (n : ℕ) :
    F n = Nat.Partition.overpartitionCount n := by
  rw [F_eq_sum_antidiagonal, Nat.Partition.overpartitionCount_eq_sum_antidiagonal,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Nat.Partition.card_odds_eq_card_distincts, mul_comm]

/-- Number of odd parts colored red in a two-color partition `π`. -/
def oddRedCount {n : ℕ} (π : TwoColorPartition n) : ℕ :=
  (π.parts.filter fun x ↦ Odd x.size ∧ x.color = .red).card

theorem oddRedCount_def {n : ℕ} (π : TwoColorPartition n) :
    oddRedCount π = (π.parts.filter fun x ↦ Odd x.size ∧ x.color = .red).card := by
  dsimp [oddRedCount]

/-- Number of even parts in a two-color partition `π`. -/
def evenPartCount {n : ℕ} (π : TwoColorPartition n) : ℕ :=
  (π.parts.filter fun x ↦ Even x.size).card

theorem evenPartCount_def {n : ℕ} (π : TwoColorPartition n) :
    evenPartCount π = (π.parts.filter fun x ↦ Even x.size).card := by dsimp [evenPartCount]

/-- Subset `\mathcal{F}_0(n) \subseteq \mathcal{F}(n)` with an even number of odd red parts. -/
def F0Set (n : ℕ) : Finset (TwoColorPartition n) :=
  (FSet n).filter fun π ↦ Even (oddRedCount π)

theorem F0Set_def (n : ℕ) : F0Set n = (FSet n).filter fun π ↦ Even (oddRedCount π) := by
  dsimp [F0Set]

@[simp, grind =]
theorem mem_F0Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ F0Set n ↔ IsEvenBlueOnly π ∧ Even (oddRedCount π) := by simp [F0Set_def]

/-- Subset `\mathcal{F}_1(n) \subseteq \mathcal{F}(n)` with an odd number of odd red parts. -/
def F1Set (n : ℕ) : Finset (TwoColorPartition n) := (FSet n).filter fun π ↦ Odd (oddRedCount π)

theorem F1Set_def (n : ℕ) : F1Set n = (FSet n).filter fun π ↦ Odd (oddRedCount π) := by
  dsimp [F1Set]

@[simp, grind =]
theorem mem_F1Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ F1Set n ↔ IsEvenBlueOnly π ∧ Odd (oddRedCount π) := by simp [F1Set_def]

/-- Subset `\mathcal{F}_2(n) \subseteq \mathcal{F}(n)` with an even number of even parts. -/
def F2Set (n : ℕ) : Finset (TwoColorPartition n) :=
  (FSet n).filter fun π ↦ Even (evenPartCount π)

theorem F2Set_def (n : ℕ) : F2Set n = (FSet n).filter fun π ↦ Even (evenPartCount π) := by
  dsimp [F2Set]

@[simp, grind =]
theorem mem_F2Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ F2Set n ↔ IsEvenBlueOnly π ∧ Even (evenPartCount π) := by simp [F2Set_def]

/-- Subset `\mathcal{F}_3(n) \subseteq \mathcal{F}(n)` with an odd number of even parts. -/
def F3Set (n : ℕ) : Finset (TwoColorPartition n) := (FSet n).filter fun π ↦ Odd (evenPartCount π)

theorem F3Set_def (n : ℕ) : F3Set n = (FSet n).filter fun π ↦ Odd (evenPartCount π) := by
  dsimp [F3Set]

@[simp, grind =]
theorem mem_F3Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ F3Set n ↔ IsEvenBlueOnly π ∧ Odd (evenPartCount π) := by simp [F3Set_def]

/-- The counting function `F_0(n) = |\mathcal{F}_0(n)|`. -/
def F0 (n : ℕ) : ℕ := (F0Set n).card

theorem F0_def (n : ℕ) : F0 n = (F0Set n).card := by dsimp [F0]

/-- The counting function `F_1(n) = |\mathcal{F}_1(n)|`. -/
def F1 (n : ℕ) : ℕ := (F1Set n).card

theorem F1_def (n : ℕ) : F1 n = (F1Set n).card := by dsimp [F1]

/-- The counting function `F_2(n) = |\mathcal{F}_2(n)|`. -/
def F2 (n : ℕ) : ℕ := (F2Set n).card

theorem F2_def (n : ℕ) : F2 n = (F2Set n).card := by dsimp [F2]

/-- The counting function `F_3(n) = |\mathcal{F}_3(n)|`. -/
def F3 (n : ℕ) : ℕ := (F3Set n).card

theorem F3_def (n : ℕ) : F3 n = (F3Set n).card := by dsimp [F3]

private theorem card_filter_even_add_odd {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.filter fun x ↦ Even (f x)).card + (s.filter fun x ↦ Odd (f x)).card = s.card := by
  have hcongr : s.filter (fun x ↦ Odd (f x)) = s.filter (fun x ↦ ¬ Even (f x)) :=
    Finset.filter_congr fun x _ ↦ Nat.not_even_iff_odd.symm
  rw [hcongr]
  exact Finset.card_filter_add_card_filter_not (s := s) (fun x ↦ Even (f x))

/-- Partitioning `\mathcal{F}(n)` by parity of `oddRedCount` gives `F_0(n) + F_1(n) = F(n)`. -/
theorem F0_add_F1 (n : ℕ) : F0 n + F1 n = F n :=
  card_filter_even_add_odd (FSet n) oddRedCount

/-- Partitioning `\mathcal{F}(n)` by parity of `evenPartCount` gives `F_2(n) + F_3(n) = F(n)`. -/
theorem F2_add_F3 (n : ℕ) : F2 n + F3 n = F n :=
  card_filter_even_add_odd (FSet n) evenPartCount

private theorem odd_card_iff_odd_sum_of_odd {s : Multiset ℕ} (hs : ∀ a ∈ s, Odd a) :
    Odd s.card ↔ Odd s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : Odd a := hs a (Multiset.mem_cons_self a s)
    have hih := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons, Multiset.sum_cons]
    simp only [Nat.odd_iff] at ha hih ⊢
    omega

/-- Under `fSetEquiv`, the number of odd red parts equals the number of parts of `q`. -/
theorem oddRedCount_fSetEquiv_symm (n : ℕ) (k : Fin (n + 1)) (p : Nat.Partition k.1)
    (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    oddRedCount ((fSetEquiv n).symm ⟨k, p, q⟩).1 = q.1.parts.card := by
  rw [oddRedCount_def, fSetEquiv_symm_apply_parts, Multiset.filter_add]
  have hnil : (p.parts.map (fun m ↦ (⟨m, .blue⟩ : ColoredPart))).filter
      (fun x ↦ Odd x.size ∧ x.color = .red) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx
    obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx
    simp
  have hself : (q.1.parts.map (fun m ↦ (⟨m, .red⟩ : ColoredPart))).filter
      (fun x ↦ Odd x.size ∧ x.color = .red) =
      q.1.parts.map (fun m ↦ (⟨m, .red⟩ : ColoredPart)) := by
    rw [Multiset.filter_eq_self]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
    have hodd : ∀ i ∈ q.1.parts, Odd i := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
    exact ⟨hodd m hm, rfl⟩
  rw [hnil, zero_add, hself, Multiset.card_map]

/-- Parity of `oddRedCount` under `fSetEquiv` equals parity of `n - k.1`. -/
theorem odd_oddRedCount_fSetEquiv_symm_iff (n : ℕ) (k : Fin (n + 1)) (p : Nat.Partition k.1)
    (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    Odd (oddRedCount ((fSetEquiv n).symm ⟨k, p, q⟩).1) ↔ Odd (n - k.1) := by
  rcases q with ⟨q, hq⟩
  rw [oddRedCount_fSetEquiv_symm]
  dsimp
  nth_rw 2 [← q.parts_sum]
  refine odd_card_iff_odd_sum_of_odd fun a ha ↦ ?_
  have hodd : ∀ i ∈ q.parts, Odd i := by
    simpa [Nat.Partition.odds, Nat.Partition.restricted] using hq
  exact hodd a ha

/-- Evenness of `oddRedCount` under `fSetEquiv` equals evenness of `n - k.1`. -/
theorem even_oddRedCount_fSetEquiv_symm_iff (n : ℕ) (k : Fin (n + 1)) (p : Nat.Partition k.1)
    (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    Even (oddRedCount ((fSetEquiv n).symm ⟨k, p, q⟩).1) ↔ Even (n - k.1) := by
  rw [← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, odd_oddRedCount_fSetEquiv_symm_iff]

/-! ### Blue-Restricted Minimal Excludant (`mexBlue`, `pBlue`, `pBarBlue`) -/

/-- `IsPartSize m π` holds if `π` contains at least one part of size `m`. -/
def IsPartSize (m : ℕ) {n : ℕ} (π : TwoColorPartition n) : Prop := ∃ x ∈ π.parts, x.size = m

theorem IsPartSize_def (m : ℕ) {n : ℕ} (π : TwoColorPartition n) :
    IsPartSize m π ↔ ∃ x ∈ π.parts, x.size = m := by dsimp [IsPartSize]; rfl

@[simp, grind =]
theorem isPartSize_iff (m : ℕ) {n : ℕ} {π : TwoColorPartition n} :
    IsPartSize m π ↔ ∃ x ∈ π.parts, x.size = m := by dsimp [IsPartSize]; rfl

instance instDecidableIsPartSize (m : ℕ) {n : ℕ} (π : TwoColorPartition n) :
    Decidable (IsPartSize m π) :=
  decidable_of_iff (¬ ∀ x ∈ π.parts, x.size ≠ m) (by push Not; rfl)

/-- For any positive modulus `A` and `a : ℕ`, there exists a positive integer congruent to `a`
modulo `A` not occurring as a part size of `π`. -/
theorem exists_not_isPartSize_mod (A a : ℕ) (hA : 0 < A) {n : ℕ} (π : TwoColorPartition n) :
    ∃ m, 0 < m ∧ m % A = a % A ∧ ¬ IsPartSize m π := by
  refine ⟨(n + 1) * A + a % A, ?_, by simp [Nat.add_mod], ?_⟩
  · have h1 : A ≤ (n + 1) * A := Nat.le_mul_of_pos_left A (Nat.succ_pos n); omega
  · rintro ⟨x, hx, hsz⟩
    have hle := TwoColorPartition.le_of_mem_parts hx
    have h1 : n + 1 ≤ (n + 1) * A := Nat.le_mul_of_pos_right (n + 1) hA; omega

/-- The blue-restricted minimal excludant `\mex_{A,a}(\pi, \mathrm{blue})`: the smallest positive
integer congruent to `a` modulo `A` that does not occur as a part size of `π` (defaulting to `0`
when `A = 0`). -/
def mexBlue (A a : ℕ) {n : ℕ} (π : TwoColorPartition n) : ℕ :=
  if hA : 0 < A then Nat.find (exists_not_isPartSize_mod A a hA π) else 0

/-- When `0 < A`, `mexBlue A a π` is strictly positive. -/
theorem mexBlue_pos {A a : ℕ} (hA : 0 < A) {n : ℕ} (π : TwoColorPartition n) :
    0 < mexBlue A a π := by
  rw [mexBlue, dite_eq_left hA]; exact (Nat.find_spec (exists_not_isPartSize_mod A a hA π)).1

/-- When `0 < A`, `mexBlue A a π ≡ a [MOD A]`. -/
theorem mexBlue_mod {A a : ℕ} (hA : 0 < A) {n : ℕ} (π : TwoColorPartition n) :
    mexBlue A a π % A = a % A := by
  rw [mexBlue, dite_eq_left hA]; exact (Nat.find_spec (exists_not_isPartSize_mod A a hA π)).2.1

/-- When `0 < A`, `mexBlue A a π` is not a part size of `π`. -/
theorem not_isPartSize_mexBlue {A a : ℕ} (hA : 0 < A) {n : ℕ} (π : TwoColorPartition n) :
    ¬ IsPartSize (mexBlue A a π) π := by
  rw [mexBlue, dite_eq_left hA]; exact (Nat.find_spec (exists_not_isPartSize_mod A a hA π)).2.2

/-- Any smaller positive integer congruent to `a` modulo `A` occurs as a part size of `π`. -/
theorem isPartSize_of_lt_mexBlue {A a : ℕ} (hA : 0 < A) {n : ℕ} {π : TwoColorPartition n}
    {m : ℕ} (hm_pos : 0 < m) (hm_mod : m % A = a % A) (hm_lt : m < mexBlue A a π) :
    IsPartSize m π := by
  rw [mexBlue, dite_eq_left hA] at hm_lt
  by_contra hnot
  exact Nat.find_min (exists_not_isPartSize_mod A a hA π) hm_lt ⟨hm_pos, hm_mod, hnot⟩

/-- Characterization of `mexBlue A a π = m` for `0 < A`. -/
theorem mexBlue_eq_iff {A a : ℕ} (hA : 0 < A) {n : ℕ} {π : TwoColorPartition n} {m : ℕ} :
    mexBlue A a π = m ↔
      0 < m ∧ m % A = a % A ∧ ¬ IsPartSize m π ∧
        ∀ k, 0 < k → k % A = a % A → k < m → IsPartSize k π := by
  rw [mexBlue, dite_eq_left hA, Nat.find_eq_iff]
  constructor
  · rintro ⟨⟨hm1, hm2, hm3⟩, hmin⟩
    refine ⟨hm1, hm2, hm3, fun k hk1 hk2 hk3 ↦ ?_⟩
    by_contra hnot; exact hmin k hk3 ⟨hk1, hk2, hnot⟩
  · rintro ⟨hm1, hm2, hm3, hmin⟩
    exact ⟨⟨hm1, hm2, hm3⟩, fun k hk ⟨hk1, hk2, hk3⟩ ↦ hk3 (hmin k hk1 hk2 hk)⟩

/-- Characterization of `mexBlue 4 2 π = m`. -/
theorem mexBlue_four_two_eq_iff {n : ℕ} {π : TwoColorPartition n} {m : ℕ} :
    mexBlue 4 2 π = m ↔
      m % 4 = 2 ∧ ¬ IsPartSize m π ∧ ∀ k, k % 4 = 2 → k < m → IsPartSize k π := by
  rw [mexBlue_eq_iff (by decide : (0 : ℕ) < 4)]
  exact ⟨fun ⟨_, hm2, hm3, hmin⟩ ↦ ⟨hm2, hm3, fun k hk2 hk3 ↦ hmin k (by omega) hk2 hk3⟩,
    fun ⟨hm2, hm3, hmin⟩ ↦ ⟨by omega, hm2, hm3, fun k _ hk2 hk3 ↦ hmin k hk2 hk3⟩⟩

/-- For `π ∈ FSet n` and even `m`, `m` is a part size of `π` iff `(m, blue) ∈ π.parts`. -/
theorem isPartSize_iff_mem_blue_of_mem_FSet {n m : ℕ} {π : TwoColorPartition n}
    (hπ : π ∈ FSet n) (hm : Even m) : IsPartSize m π ↔ ⟨m, .blue⟩ ∈ π.parts := by
  rw [mem_FSet, isEvenBlueOnly_iff] at hπ
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = ⟨x.size, .blue⟩ := ColoredPart.ext rfl (hπ x hx hm)
    rwa [← hx']
  · intro hx; exact ⟨⟨m, .blue⟩, hx, rfl⟩

/-- Number of partitions `π ∈ \mathcal{F}(n)` with
`\mex_{A,a}(\pi, \mathrm{blue}) \equiv a \pmod{2A}`. -/
def pBlue (A a n : ℕ) : ℕ :=
  ((FSet n).filter fun π ↦ mexBlue A a π % (2 * A) = a % (2 * A)).card

theorem pBlue_def (A a n : ℕ) :
    pBlue A a n = ((FSet n).filter fun π ↦ mexBlue A a π % (2 * A) = a % (2 * A)).card := by
  dsimp [pBlue]

/-- Number of partitions `π ∈ \mathcal{F}(n)` with
`\mex_{A,a}(\pi, \mathrm{blue}) \equiv A + a \pmod{2A}`. -/
def pBarBlue (A a n : ℕ) : ℕ :=
  ((FSet n).filter fun π ↦ mexBlue A a π % (2 * A) = (A + a) % (2 * A)).card

theorem pBarBlue_def (A a n : ℕ) :
    pBarBlue A a n =
      ((FSet n).filter fun π ↦ mexBlue A a π % (2 * A) = (A + a) % (2 * A)).card := by
  dsimp [pBarBlue]

/-! ### Color-Distinct Partitions (`HSet`, `H`, and `H0`–`H3`) -/

/-- A two-color partition satisfies `IsColorDistinct` if parts of the same color do not repeat.
-/
def IsColorDistinct {n : ℕ} (π : TwoColorPartition n) : Prop := π.parts.Nodup

theorem IsColorDistinct_def {n : ℕ} (π : TwoColorPartition n) :
    IsColorDistinct π ↔ π.parts.Nodup := by dsimp [IsColorDistinct]; rfl

@[simp, grind =]
theorem isColorDistinct_iff {n : ℕ} {π : TwoColorPartition n} :
    IsColorDistinct π ↔ π.parts.Nodup := by dsimp [IsColorDistinct]; rfl

instance instDecidableIsColorDistinct {n : ℕ} (π : TwoColorPartition n) :
    Decidable (IsColorDistinct π) := inferInstanceAs (Decidable π.parts.Nodup)

/-- The finite set `\mathcal{H}(n)` of partitions in `\mathcal{F}(n)` in which parts of the same
color do not repeat. -/
def HSet (n : ℕ) : Finset (TwoColorPartition n) := (FSet n).filter IsColorDistinct

theorem HSet_def (n : ℕ) : HSet n = (FSet n).filter IsColorDistinct := by dsimp [HSet]

@[simp, grind =]
theorem mem_HSet {n : ℕ} {π : TwoColorPartition n} :
    π ∈ HSet n ↔ IsEvenBlueOnly π ∧ IsColorDistinct π := by simp [HSet_def]

/-- The counting function `H(n) = |\mathcal{H}(n)|`. -/
def H (n : ℕ) : ℕ := (HSet n).card

theorem H_def (n : ℕ) : H n = (HSet n).card := by dsimp [H]

private theorem sigma_sub_both_parts_ext {n : ℕ}
    {x y : Σ k : Fin (n + 1),
      {p : Nat.Partition k.1 // p ∈ Nat.Partition.distincts k.1} ×
        {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.oddDistincts (n - k.1)}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts)
    (h3 : x.2.2.1.parts = y.2.2.1.parts) : x = y := by
  obtain ⟨k₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x; obtain ⟨k₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk k₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Subtype.ext (Nat.Partition.ext h3)))

/-- If `s` has no duplicate colored parts, then the part sizes of any fixed color are distinct. -/
theorem nodup_map_size_of_eq_color {s : Multiset ColoredPart} (hs : s.Nodup)
    (c : PartColor) : ((s.filter fun x ↦ x.color = c).map ColoredPart.size).Nodup := by
  refine Multiset.Nodup.map_on (fun x hx y hy hsz ↦ ?_) (hs.filter _)
  exact ColoredPart.ext hsz
    ((Multiset.mem_filter.mp hx).2.trans (Multiset.mem_filter.mp hy).2.symm)

/-- Canonical bijection splitting `\mathcal{H}(n)` into distinct blue parts (summing to `k ≤ n`)
and distinct odd red parts (summing to `n - k`). -/
def hSetEquiv (n : ℕ) :
    {π : TwoColorPartition n // π ∈ HSet n} ≃
      Σ k : Fin (n + 1),
        {p : Nat.Partition k.1 // p ∈ Nat.Partition.distincts k.1} ×
          {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.oddDistincts (n - k.1)} where
  toFun x :=
    have hx := mem_HSet.mp x.2
    let y := fSetEquiv n ⟨x.1, mem_FSet.mpr hx.1⟩
    have hp_nodup : y.2.1.parts.Nodup := by
      simpa [y] using nodup_map_size_of_eq_color hx.2 .blue
    have hq_nodup : y.2.2.1.parts.Nodup := by
      simpa [y] using nodup_map_size_of_eq_color hx.2 .red
    ⟨y.1, ⟨y.2.1, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp_nodup⟩,
      ⟨y.2.2.1, Finset.mem_inter.mpr ⟨y.2.2.2, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hq_nodup⟩⟩⟩
  invFun y :=
    have hq_mem := Finset.mem_inter.mp y.2.2.2
    let x := (fSetEquiv n).symm ⟨y.1, y.2.1.1, ⟨y.2.2.1, hq_mem.1⟩⟩
    ⟨x.1, mem_HSet.mpr ⟨mem_FSet.mp x.2, by
      rw [isColorDistinct_iff, show x.1.parts = _ from fSetEquiv_symm_apply_parts n _,
        Multiset.nodup_add]
      have hp_nodup : y.2.1.1.parts.Nodup := by
        have hp := y.2.1.2
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp
      have hq_nodup : y.2.2.1.parts.Nodup := by
        have hq := hq_mem.2
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact hq
      refine ⟨hp_nodup.map fun _ _ h ↦ by injection h,
        hq_nodup.map fun _ _ h ↦ by injection h, ?_⟩
      rw [disjoint_iff, Multiset.inf_eq_inter, Multiset.bot_eq_zero,
        Multiset.eq_zero_iff_forall_notMem]
      intro z hz; rw [Multiset.mem_inter] at hz
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hz.1
      obtain ⟨_, _, ⟨⟩⟩ := Multiset.mem_map.mp hz.2⟩⟩
  left_inv x := by
    refine Subtype.ext ?_; dsimp
    exact congrArg Subtype.val
      ((fSetEquiv n).symm_apply_apply ⟨x.1, mem_FSet.mpr (mem_HSet.mp x.2).1⟩)
  right_inv y := by
    obtain ⟨k, ⟨p, hp⟩, ⟨q, hq⟩⟩ := y
    have hq_mem := Finset.mem_inter.mp hq
    let w := (fSetEquiv n).symm ⟨k, p, ⟨q, hq_mem.1⟩⟩
    have hr : fSetEquiv n w = ⟨k, p, ⟨q, hq_mem.1⟩⟩ :=
      (fSetEquiv n).apply_symm_apply ⟨k, p, ⟨q, hq_mem.1⟩⟩
    refine sigma_sub_both_parts_ext ?_ ?_ ?_
    · dsimp; exact congrArg Sigma.fst hr
    · dsimp; exact congrArg (fun z ↦ z.2.1.parts) hr
    · dsimp; exact congrArg (fun z ↦ z.2.2.1.parts) hr

@[simp]
theorem hSetEquiv_apply_fst_val (n : ℕ) (x : {π : TwoColorPartition n // π ∈ HSet n}) :
    (hSetEquiv n x).1.1 =
      ((x.1.parts.filter fun y ↦ y.color = .blue).map ColoredPart.size).sum := by
  dsimp [hSetEquiv]; simp

@[simp]
theorem hSetEquiv_apply_snd_fst_parts (n : ℕ) (x : {π : TwoColorPartition n // π ∈ HSet n}) :
    (hSetEquiv n x).2.1.1.parts =
      (x.1.parts.filter fun y ↦ y.color = .blue).map ColoredPart.size := by
  dsimp [hSetEquiv]; simp

@[simp]
theorem hSetEquiv_apply_snd_snd_parts (n : ℕ) (x : {π : TwoColorPartition n // π ∈ HSet n}) :
    (hSetEquiv n x).2.2.1.parts =
      (x.1.parts.filter fun y ↦ y.color = .red).map ColoredPart.size := by
  dsimp [hSetEquiv]; simp

@[simp]
theorem hSetEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : Fin (n + 1),
      {p : Nat.Partition k.1 // p ∈ Nat.Partition.distincts k.1} ×
        {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.oddDistincts (n - k.1)}) :
    ((hSetEquiv n).symm y).1.parts =
      y.2.1.1.parts.map (fun m ↦ ⟨m, .blue⟩) + y.2.2.1.parts.map (fun m ↦ ⟨m, .red⟩) := by
  dsimp [hSetEquiv]; simp

/-- Equality `H(n) = \overline{p}_o(n)` between color-distinct two-color partitions with evens
only in blue and overpartitions of `n` into odd parts. -/
theorem H_eq_oddOverpartitionCount (n : ℕ) :
    H n = Nat.Partition.oddOverpartitionCount n := by
  rw [H_def, ← Fintype.card_coe, Fintype.card_congr (hSetEquiv n), Fintype.card_sigma,
    Nat.Partition.oddOverpartitionCount_eq_sum_distincts_mul_oddDistincts]
  simp only [Fintype.card_prod, Fintype.card_coe]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (Nat.Partition.distincts k).card * (Nat.Partition.oddDistincts (n - k)).card)
    (n + 1)

private theorem sum_map_div_two_of_even_parts {s : Multiset ColoredPart}
    (hs : ∀ x ∈ s, Even x.size) :
    2 * (s.map (fun x ↦ x.size / 2)).sum = (s.map ColoredPart.size).sum := by
  have h1 : (Multiset.map (fun m ↦ 2 * m) (s.map (fun x ↦ x.size / 2))).sum =
      2 * (Multiset.map (fun m ↦ m) (s.map (fun x ↦ x.size / 2))).sum :=
    Multiset.sum_map_mul_left
  rw [Multiset.map_id'] at h1; rw [← h1, Multiset.map_map]; congr 1
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  obtain ⟨k, _⟩ := hs x hx; dsimp; omega

private theorem filter_even_add_odd_blue_red (s : Multiset ColoredPart) :
    s.filter (fun x ↦ Even x.size) +
        s.filter (fun x ↦ Odd x.size ∧ x.color = .blue) +
        s.filter (fun x ↦ Odd x.size ∧ x.color = .red) = s := by
  have h1 : s.filter (fun x ↦ ¬ Even x.size) =
      s.filter (fun x ↦ Odd x.size ∧ x.color = .blue) +
        s.filter (fun x ↦ Odd x.size ∧ x.color = .red) := by
    rw [Multiset.filter_congr fun x _ ↦ Nat.not_even_iff_odd]
    have hcongrB : s.filter (fun x ↦ Odd x.size ∧ x.color = .blue) =
        (s.filter fun x ↦ Odd x.size).filter (fun x ↦ x.color = .blue) := by
      rw [Multiset.filter_filter]; exact Multiset.filter_congr fun x _ ↦ and_comm
    have hcongrR : s.filter (fun x ↦ Odd x.size ∧ x.color = .red) =
        (s.filter fun x ↦ Odd x.size).filter (fun x ↦ x.color = .red) := by
      rw [Multiset.filter_filter]; exact Multiset.filter_congr fun x _ ↦ and_comm
    rw [hcongrB, hcongrR, filter_blue_add_red]
  rw [add_assoc, ← h1, Multiset.filter_add_not]

private theorem sigma_even_odd_parts_ext {n : ℕ}
    {x y : Σ m : Fin (n / 2 + 1), Σ j : Fin (n - 2 * m.1 + 1),
      {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1} ×
        {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1} ×
        {oR : Nat.Partition (n - 2 * m.1 - j.1) //
          oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)}}
    (hm : x.1 = y.1) (hj : x.2.1.1 = y.2.1.1)
    (he : x.2.2.1.1.parts = y.2.2.1.1.parts)
    (hoB : x.2.2.2.1.1.parts = y.2.2.2.1.1.parts)
    (hoR : x.2.2.2.2.1.parts = y.2.2.2.2.1.parts) : x = y := by
  obtain ⟨m₁, j₁, ⟨e₁, _⟩, ⟨oB₁, _⟩, ⟨oR₁, _⟩⟩ := x
  obtain ⟨m₂, j₂, ⟨e₂, _⟩, ⟨oB₂, _⟩, ⟨oR₂, _⟩⟩ := y
  dsimp at hm hj he hoB hoR
  subst hm
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  exact congrArg (Sigma.mk m₁) (congrArg (Sigma.mk j₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext he))
      (Prod.ext (Subtype.ext (Nat.Partition.ext hoB))
        (Subtype.ext (Nat.Partition.ext hoR)))))

/-- Canonical bijection splitting `\mathcal{H}(n)` into halved distinct even parts
`e ∈ distincts m`, distinct blue odd parts `oB ∈ oddDistincts j`, and distinct red odd parts
`oR ∈ oddDistincts (n - 2 * m - j)`. -/
def hSetEvenOddEquiv (n : ℕ) :
    {π : TwoColorPartition n // π ∈ HSet n} ≃
      Σ m : Fin (n / 2 + 1), Σ j : Fin (n - 2 * m.1 + 1),
        {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1} ×
          {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1} ×
          {oR : Nat.Partition (n - 2 * m.1 - j.1) //
            oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)} where
  toFun x :=
    have hx := mem_HSet.mp x.2
    let eRaw := x.1.parts.filter fun z ↦ Even z.size
    let oBRaw := x.1.parts.filter fun z ↦ Odd z.size ∧ z.color = .blue
    let oRRaw := x.1.parts.filter fun z ↦ Odd z.size ∧ z.color = .red
    let eParts := eRaw.map fun z ↦ z.size / 2
    let oBParts := oBRaw.map ColoredPart.size
    let oRParts := oRRaw.map ColoredPart.size
    have he2 : 2 * eParts.sum = (eRaw.map ColoredPart.size).sum :=
      sum_map_div_two_of_even_parts fun z hz ↦ (Multiset.mem_filter.mp hz).2
    have hsum : 2 * eParts.sum + oBParts.sum + oRParts.sum = n := by
      change 2 * eParts.sum + (oBRaw.map ColoredPart.size).sum +
        (oRRaw.map ColoredPart.size).sum = n
      rw [he2, ← Multiset.sum_add, ← Multiset.sum_add, ← Multiset.map_add, ← Multiset.map_add,
        filter_even_add_odd_blue_red, x.1.parts_sum]
    have hm_le : eParts.sum ≤ n / 2 := Nat.le_div_two_iff_mul_two_le.mpr (by omega)
    let m : Fin (n / 2 + 1) := ⟨eParts.sum, Nat.lt_succ_of_le hm_le⟩
    let j : Fin (n - 2 * m.1 + 1) :=
      ⟨oBParts.sum, Nat.lt_succ_of_le (by change oBParts.sum ≤ n - 2 * eParts.sum; omega)⟩
    let e : Nat.Partition m.1 := ⟨eParts, fun hi ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hi
      have hpos := x.1.parts_pos (Multiset.mem_of_mem_filter hz)
      obtain ⟨k, _⟩ := (Multiset.mem_filter.mp hz).2; omega, rfl⟩
    let oB : Nat.Partition j.1 := ⟨oBParts, fun hi ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hi
      exact x.1.parts_pos (Multiset.mem_of_mem_filter hz), rfl⟩
    let oR : Nat.Partition (n - 2 * m.1 - j.1) := ⟨oRParts, fun hi ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hi
      exact x.1.parts_pos (Multiset.mem_of_mem_filter hz),
      by change oRParts.sum = n - 2 * eParts.sum - oBParts.sum; omega⟩
    have he_nodup : eParts.Nodup := by
      refine Multiset.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ hdiv ↦ ?_) (hx.2.filter _)
      have hEv₁ := (Multiset.mem_filter.mp hz₁).2
      have hEv₂ := (Multiset.mem_filter.mp hz₂).2
      have hsz : z₁.size = z₂.size := by obtain ⟨k₁, _⟩ := hEv₁; obtain ⟨k₂, _⟩ := hEv₂; omega
      exact ColoredPart.ext hsz ((hx.1 z₁ (Multiset.mem_of_mem_filter hz₁) hEv₁).trans
        (hx.1 z₂ (Multiset.mem_of_mem_filter hz₂) hEv₂).symm)
    have hoB_nodup : oBParts.Nodup :=
      Multiset.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ hsz ↦ ColoredPart.ext hsz
        ((Multiset.mem_filter.mp hz₁).2.2.trans (Multiset.mem_filter.mp hz₂).2.2.symm))
        (hx.2.filter _)
    have hoR_nodup : oRParts.Nodup :=
      Multiset.Nodup.map_on (fun z₁ hz₁ z₂ hz₂ hsz ↦ ColoredPart.ext hsz
        ((Multiset.mem_filter.mp hz₁).2.2.trans (Multiset.mem_filter.mp hz₂).2.2.symm))
        (hx.2.filter _)
    ⟨m, ⟨j, ⟨e, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact he_nodup⟩,
      ⟨oB, Finset.mem_inter.mpr ⟨by
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
          Finset.mem_univ, true_and]
        intro a ha; obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
        exact Nat.not_even_iff_odd.mpr (Multiset.mem_filter.mp hz).2.1, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoB_nodup⟩⟩,
      ⟨oR, Finset.mem_inter.mpr ⟨by
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
          Finset.mem_univ, true_and]
        intro a ha; obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
        exact Nat.not_even_iff_odd.mpr (Multiset.mem_filter.mp hz).2.1, by
        simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hoR_nodup⟩⟩⟩⟩
  invFun := fun ⟨m, j, ⟨e, he⟩, ⟨oB, hoB⟩, ⟨oR, hoR⟩⟩ ↦
    have hm_le : 2 * m.1 ≤ n := by
      have h := Nat.le_div_two_iff_mul_two_le.mp (Nat.lt_succ_iff.mp m.2); omega
    have hj_le : j.1 ≤ n - 2 * m.1 := Nat.lt_succ_iff.mp j.2
    have hoB_mem := Finset.mem_inter.mp hoB
    have hoR_mem := Finset.mem_inter.mp hoR
    have hoB_odd : ∀ a ∈ oB.parts, Odd a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using hoB_mem.1
    have hoR_odd : ∀ a ∈ oR.parts, Odd a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using hoR_mem.1
    let π : TwoColorPartition n :=
      ⟨e.parts.map (fun d ↦ ⟨2 * d, .blue⟩) +
          oB.parts.map (fun a ↦ ⟨a, .blue⟩) + oR.parts.map (fun a ↦ ⟨a, .red⟩),
        fun hz ↦ by
          rcases Multiset.mem_add.mp hz with hz | hz
          · rcases Multiset.mem_add.mp hz with hz | hz
            · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hz
              have hpos := e.parts_pos hd; dsimp; omega
            · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz; exact oB.parts_pos ha
          · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz; exact oR.parts_pos ha,
        by
          rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
            Multiset.map_map, Multiset.map_map, Multiset.map_map]
          have h1 : (Multiset.map (fun i ↦ 2 * i) e.parts).sum =
              2 * (Multiset.map (fun i ↦ i) e.parts).sum := Multiset.sum_map_mul_left
          rw [Multiset.map_id'] at h1
          have h2 : (oB.parts.map (ColoredPart.size ∘ fun a ↦ ⟨a, .blue⟩)).sum = j.1 := by
            simpa using oB.parts_sum
          have h3 : (oR.parts.map (ColoredPart.size ∘ fun a ↦ ⟨a, .red⟩)).sum =
              n - 2 * m.1 - j.1 := by simpa using oR.parts_sum
          change (e.parts.map (fun d ↦ 2 * d)).sum +
            (oB.parts.map (ColoredPart.size ∘ fun a ↦ ⟨a, .blue⟩)).sum +
            (oR.parts.map (ColoredPart.size ∘ fun a ↦ ⟨a, .red⟩)).sum = n
          rw [h1, e.parts_sum, h2, h3]; omega⟩
    ⟨π, mem_HSet.mpr ⟨by
      rw [isEvenBlueOnly_iff]; intro z hz hev
      change z ∈ e.parts.map (fun d ↦ (⟨2 * d, .blue⟩ : ColoredPart)) +
        oB.parts.map (fun a ↦ (⟨a, .blue⟩ : ColoredPart)) +
        oR.parts.map (fun a ↦ (⟨a, .red⟩ : ColoredPart)) at hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · rcases Multiset.mem_add.mp hz with hz | hz
        · obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz; rfl
        · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz; rfl
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
        exact absurd hev (Nat.not_even_iff_odd.mpr (hoR_odd a ha)),
      by
        rw [isColorDistinct_iff]
        change (e.parts.map (fun d ↦ (⟨2 * d, .blue⟩ : ColoredPart)) +
          oB.parts.map (fun a ↦ (⟨a, .blue⟩ : ColoredPart)) +
          oR.parts.map (fun a ↦ (⟨a, .red⟩ : ColoredPart))).Nodup
        have he_nd : e.parts.Nodup := by
          simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact he
        have hoB_nd : oB.parts.Nodup := by
          have h := hoB_mem.2
          simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        have hoR_nd : oR.parts.Nodup := by
          have h := hoR_mem.2
          simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        rw [Multiset.nodup_add, Multiset.nodup_add]
        refine ⟨⟨he_nd.map fun _ _ h ↦ by injection h with h; omega,
          hoB_nd.map fun _ _ h ↦ by injection h, ?_⟩,
          hoR_nd.map fun _ _ h ↦ by injection h, ?_⟩
        · rw [disjoint_iff, Multiset.inf_eq_inter, Multiset.bot_eq_zero,
            Multiset.eq_zero_iff_forall_notMem]
          intro z hz; rw [Multiset.mem_inter] at hz
          obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz.1
          obtain ⟨a, ha, hEq⟩ := Multiset.mem_map.mp hz.2
          have hsz : 2 * d = a := (congrArg ColoredPart.size hEq).symm
          exact (Nat.not_even_iff_odd.mpr (hoB_odd a ha)) (hsz ▸ even_two_mul d)
        · rw [disjoint_iff, Multiset.inf_eq_inter, Multiset.bot_eq_zero,
            Multiset.eq_zero_iff_forall_notMem]
          intro z hz; rw [Multiset.mem_inter] at hz
          obtain ⟨a, _, hEq⟩ := Multiset.mem_map.mp hz.2
          have hcolB : z.color = .blue := by
            rcases Multiset.mem_add.mp hz.1 with hz1 | hz1
            · obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz1; rfl
            · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hz1; rfl
          have hcolR : z.color = .red := (congrArg ColoredPart.color hEq).symm
          rw [hcolB] at hcolR; exact absurd hcolR (by decide)⟩⟩
  left_inv x := by
    obtain ⟨π, hπ⟩ := x; have hx := mem_HSet.mp hπ
    refine Subtype.ext (TwoColorPartition.ext ?_); dsimp
    have he : ((π.parts.filter fun z ↦ Even z.size).map fun z ↦ z.size / 2).map
        (fun d ↦ (⟨2 * d, .blue⟩ : ColoredPart)) = π.parts.filter fun z ↦ Even z.size := by
      rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id (π.parts.filter fun z ↦ Even z.size)]
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      have hev := (Multiset.mem_filter.mp hz).2
      have hcol := hx.1 z (Multiset.mem_of_mem_filter hz) hev
      obtain ⟨k, _⟩ := hev; exact ColoredPart.ext (by dsimp; omega) hcol.symm
    have hoB : ((π.parts.filter fun z ↦ Odd z.size ∧ z.color = .blue).map ColoredPart.size).map
        (fun a ↦ (⟨a, .blue⟩ : ColoredPart)) =
        π.parts.filter fun z ↦ Odd z.size ∧ z.color = .blue := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (π.parts.filter fun z ↦ Odd z.size ∧ z.color = .blue)]
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      exact ColoredPart.ext rfl (Multiset.mem_filter.mp hz).2.2.symm
    have hoR : ((π.parts.filter fun z ↦ Odd z.size ∧ z.color = .red).map ColoredPart.size).map
        (fun a ↦ (⟨a, .red⟩ : ColoredPart)) =
        π.parts.filter fun z ↦ Odd z.size ∧ z.color = .red := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (π.parts.filter fun z ↦ Odd z.size ∧ z.color = .red)]
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      exact ColoredPart.ext rfl (Multiset.mem_filter.mp hz).2.2.symm
    rw [he, hoB, hoR, filter_even_add_odd_blue_red]
  right_inv y := by
    obtain ⟨m, j, ⟨e, he⟩, ⟨oB, hoB⟩, ⟨oR, hoR⟩⟩ := y
    have hoB_odd : ∀ a ∈ oB.parts, Odd a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using (Finset.mem_inter.mp hoB).1
    have hoR_odd : ∀ a ∈ oR.parts, Odd a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using (Finset.mem_inter.mp hoR).1
    let s : Multiset ColoredPart := e.parts.map (fun d ↦ ⟨2 * d, .blue⟩) +
      oB.parts.map (fun a ↦ ⟨a, .blue⟩) + oR.parts.map (fun a ↦ ⟨a, .red⟩)
    have hfe : s.filter (fun z ↦ Even z.size) = e.parts.map (fun d ↦ ⟨2 * d, .blue⟩) := by
      dsimp [s]
      rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.mpr,
        Multiset.filter_eq_nil.mpr, Multiset.filter_eq_nil.mpr, add_zero, add_zero]
      · intro z hz; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
        exact Nat.not_even_iff_odd.mpr (hoR_odd a ha)
      · intro z hz; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
        exact Nat.not_even_iff_odd.mpr (hoB_odd a ha)
      · intro z hz; obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz; exact even_two_mul d
    have hfoB : s.filter (fun z ↦ Odd z.size ∧ z.color = .blue) =
        oB.parts.map (fun a ↦ ⟨a, .blue⟩) := by
      dsimp [s]
      rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add,
        Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr, add_zero]
      · intro z hz; obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz; simp
      · intro z hz; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hoB_odd a ha, rfl⟩
      · intro z hz; obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz
        exact fun h ↦ (Nat.not_even_iff_odd.mpr h.1) (even_two_mul d)
    have hfoR : s.filter (fun z ↦ Odd z.size ∧ z.color = .red) =
        oR.parts.map (fun a ↦ ⟨a, .red⟩) := by
      dsimp [s]
      rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_nil.mpr,
        Multiset.filter_eq_nil.mpr, zero_add, zero_add, Multiset.filter_eq_self.mpr]
      · intro z hz; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz; exact ⟨hoR_odd a ha, rfl⟩
      · intro z hz; obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz; simp
      · intro z hz; obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz; simp
    have hme : (s.filter (fun z ↦ Even z.size)).map (fun z ↦ z.size / 2) = e.parts := by
      rw [hfe, Multiset.map_map]; conv_rhs => rw [← Multiset.map_id e.parts]
      refine Multiset.map_congr rfl fun d _ ↦ ?_; dsimp; omega
    have hmoB : (s.filter (fun z ↦ Odd z.size ∧ z.color = .blue)).map ColoredPart.size =
        oB.parts := by rw [hfoB, Multiset.map_map]; simp
    have hmoR : (s.filter (fun z ↦ Odd z.size ∧ z.color = .red)).map ColoredPart.size =
        oR.parts := by rw [hfoR, Multiset.map_map]; simp
    refine sigma_even_odd_parts_ext (Fin.ext ?_) ?_ hme hmoB hmoR
    · change ((s.filter (fun z ↦ Even z.size)).map fun z ↦ z.size / 2).sum = m.1
      rw [hme, e.parts_sum]
    · change ((s.filter (fun z ↦ Odd z.size ∧ z.color = .blue)).map ColoredPart.size).sum = j.1
      rw [hmoB, oB.parts_sum]

@[simp]
theorem hSetEvenOddEquiv_apply_fst_val (n : ℕ)
    (x : {π : TwoColorPartition n // π ∈ HSet n}) :
    (hSetEvenOddEquiv n x).1.1 =
      ((x.1.parts.filter fun z ↦ Even z.size).map fun z ↦ z.size / 2).sum := by
  dsimp [hSetEvenOddEquiv]

@[simp]
theorem hSetEvenOddEquiv_apply_snd_fst_val (n : ℕ)
    (x : {π : TwoColorPartition n // π ∈ HSet n}) :
    (hSetEvenOddEquiv n x).2.1.1 =
      ((x.1.parts.filter fun z ↦ Odd z.size ∧ z.color = .blue).map ColoredPart.size).sum := by
  dsimp [hSetEvenOddEquiv]

@[simp]
theorem hSetEvenOddEquiv_symm_apply_parts (n : ℕ)
    (y : Σ m : Fin (n / 2 + 1), Σ j : Fin (n - 2 * m.1 + 1),
      {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1} ×
        {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1} ×
        {oR : Nat.Partition (n - 2 * m.1 - j.1) //
          oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)}) :
    ((hSetEvenOddEquiv n).symm y).1.parts =
      y.2.2.1.1.parts.map (fun d ↦ ⟨2 * d, .blue⟩) +
        y.2.2.2.1.1.parts.map (fun a ↦ ⟨a, .blue⟩) +
        y.2.2.2.2.1.parts.map (fun a ↦ ⟨a, .red⟩) := by
  dsimp [hSetEvenOddEquiv]

/-- Subset `\mathcal{H}_0(n) \subseteq \mathcal{H}(n)` with an even number of even parts. -/
def H0Set (n : ℕ) : Finset (TwoColorPartition n) := (HSet n).filter fun π ↦ Even (evenPartCount π)

theorem H0Set_def (n : ℕ) : H0Set n = (HSet n).filter fun π ↦ Even (evenPartCount π) := by
  dsimp [H0Set]

@[simp, grind =]
theorem mem_H0Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ H0Set n ↔ (IsEvenBlueOnly π ∧ IsColorDistinct π) ∧ Even (evenPartCount π) := by
  simp [H0Set_def]

/-- Subset `\mathcal{H}_1(n) \subseteq \mathcal{H}(n)` with an odd number of even parts. -/
def H1Set (n : ℕ) : Finset (TwoColorPartition n) := (HSet n).filter fun π ↦ Odd (evenPartCount π)

theorem H1Set_def (n : ℕ) : H1Set n = (HSet n).filter fun π ↦ Odd (evenPartCount π) := by
  dsimp [H1Set]

@[simp, grind =]
theorem mem_H1Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ H1Set n ↔ (IsEvenBlueOnly π ∧ IsColorDistinct π) ∧ Odd (evenPartCount π) := by
  simp [H1Set_def]

/-- Subset `\mathcal{H}_2(n) \subseteq \mathcal{H}(n)` with an even total number of parts. -/
def H2Set (n : ℕ) : Finset (TwoColorPartition n) := (HSet n).filter fun π ↦ Even π.parts.card

theorem H2Set_def (n : ℕ) : H2Set n = (HSet n).filter fun π ↦ Even π.parts.card := by
  dsimp [H2Set]

@[simp, grind =]
theorem mem_H2Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ H2Set n ↔ (IsEvenBlueOnly π ∧ IsColorDistinct π) ∧ Even π.parts.card := by
  simp [H2Set_def]

/-- Subset `\mathcal{H}_3(n) \subseteq \mathcal{H}(n)` with an odd total number of parts. -/
def H3Set (n : ℕ) : Finset (TwoColorPartition n) := (HSet n).filter fun π ↦ Odd π.parts.card

theorem H3Set_def (n : ℕ) : H3Set n = (HSet n).filter fun π ↦ Odd π.parts.card := by
  dsimp [H3Set]

@[simp, grind =]
theorem mem_H3Set {n : ℕ} {π : TwoColorPartition n} :
    π ∈ H3Set n ↔ (IsEvenBlueOnly π ∧ IsColorDistinct π) ∧ Odd π.parts.card := by
  simp [H3Set_def]

/-- The counting function `H_0(n) = |\mathcal{H}_0(n)|`. -/
def H0 (n : ℕ) : ℕ := (H0Set n).card

theorem H0_def (n : ℕ) : H0 n = (H0Set n).card := by dsimp [H0]

/-- The counting function `H_1(n) = |\mathcal{H}_1(n)|`. -/
def H1 (n : ℕ) : ℕ := (H1Set n).card

theorem H1_def (n : ℕ) : H1 n = (H1Set n).card := by dsimp [H1]

/-- The counting function `H_2(n) = |\mathcal{H}_2(n)|`. -/
def H2 (n : ℕ) : ℕ := (H2Set n).card

theorem H2_def (n : ℕ) : H2 n = (H2Set n).card := by dsimp [H2]

/-- The counting function `H_3(n) = |\mathcal{H}_3(n)|`. -/
def H3 (n : ℕ) : ℕ := (H3Set n).card

theorem H3_def (n : ℕ) : H3 n = (H3Set n).card := by dsimp [H3]

/-- Partitioning `\mathcal{H}(n)` by parity of `evenPartCount` gives `H_0(n) + H_1(n) = H(n)`. -/
theorem H0_add_H1 (n : ℕ) : H0 n + H1 n = H n := card_filter_even_add_odd (HSet n) evenPartCount

/-- Partitioning `\mathcal{H}(n)` by parity of `π.parts.card` gives `H_2(n) + H_3(n) = H(n)`. -/
theorem H2_add_H3 (n : ℕ) : H2 n + H3 n = H n :=
  card_filter_even_add_odd (HSet n) fun π ↦ π.parts.card

/-! ### Partition Counting Helpers and Non-Vacuity Witnesses -/

/-- Under `fSetEquiv`, the number of even parts equals the number of even blue parts. -/
theorem evenPartCount_fSetEquiv_symm (n : ℕ) (k : Fin (n + 1)) (p : Nat.Partition k.1)
    (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    evenPartCount ((fSetEquiv n).symm ⟨k, p, q⟩).1 = (p.parts.filter Even).card := by
  rw [evenPartCount_def, fSetEquiv_symm_apply_parts, Multiset.filter_add]
  have hnil : (q.1.parts.map (fun m ↦ (⟨m, .red⟩ : ColoredPart))).filter
      (fun x ↦ Even x.size) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
    have hodd : ∀ i ∈ q.1.parts, Odd i := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
    exact Nat.not_even_iff_odd.mpr (hodd m hm)
  have hmap : (p.parts.map (fun m ↦ (⟨m, .blue⟩ : ColoredPart))).filter
      (fun x ↦ Even x.size) = (p.parts.filter Even).map (fun m ↦ ⟨m, .blue⟩) := by
    rw [Multiset.filter_map]; rfl
  rw [hnil, add_zero, hmap, Multiset.card_map]

/-- Under `fSetEquiv`, a partition in `\mathcal{F}(n)` contains a part of size `2` iff `2` is a
blue part. -/
theorem isPartSize_two_fSetEquiv_symm (n : ℕ) (k : Fin (n + 1)) (p : Nat.Partition k.1)
    (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    IsPartSize 2 ((fSetEquiv n).symm ⟨k, p, q⟩).1 ↔ 2 ∈ p.parts := by
  rw [isPartSize_iff, fSetEquiv_symm_apply_parts]
  constructor
  · rintro ⟨x, hx, hsz⟩
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx; exact hsz ▸ hm
    · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
      have hodd : ∀ i ∈ q.1.parts, Odd i := by
        simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
      have hm_odd : Odd m := hodd m hm
      rw [show m = 2 from hsz] at hm_odd; exact absurd hm_odd (by decide)
  · intro hp
    exact ⟨⟨2, .blue⟩, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hp)), rfl⟩

/-- Under `hSetEvenOddEquiv`, the number of even parts equals the number of parts of `e`. -/
theorem evenPartCount_hSetEvenOddEquiv_symm (n : ℕ)
    (m : Fin (n / 2 + 1)) (j : Fin (n - 2 * m.1 + 1))
    (e : {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1})
    (oB : {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1})
    (oR : {oR : Nat.Partition (n - 2 * m.1 - j.1) //
      oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)}) :
    evenPartCount ((hSetEvenOddEquiv n).symm ⟨m, j, e, oB, oR⟩).1 = e.1.parts.card := by
  have hoB_odd : ∀ a ∈ oB.1.parts, Odd a := by
    have h1 := (Finset.mem_inter.mp oB.2).1
    rw [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter] at h1
    exact fun a ha ↦ Nat.not_even_iff_odd.mp (h1.2 a ha)
  have hoR_odd : ∀ a ∈ oR.1.parts, Odd a := by
    have h1 := (Finset.mem_inter.mp oR.2).1
    rw [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter] at h1
    exact fun a ha ↦ Nat.not_even_iff_odd.mp (h1.2 a ha)
  have h1 : (e.1.parts.map (fun d ↦ (⟨2 * d, .blue⟩ : ColoredPart))).filter
      (fun z ↦ Even z.size) = e.1.parts.map (fun d ↦ ⟨2 * d, .blue⟩) := by
    rw [Multiset.filter_eq_self]
    intro z hz; obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hz; exact even_two_mul d
  have h2 : (oB.1.parts.map (fun a ↦ (⟨a, .blue⟩ : ColoredPart))).filter
      (fun z ↦ Even z.size) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact Nat.not_even_iff_odd.mpr (hoB_odd a ha)
  have h3 : (oR.1.parts.map (fun a ↦ (⟨a, .red⟩ : ColoredPart))).filter
      (fun z ↦ Even z.size) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact Nat.not_even_iff_odd.mpr (hoR_odd a ha)
  have hparts : ((hSetEvenOddEquiv n).symm ⟨m, j, e, oB, oR⟩).1.parts =
      e.1.parts.map (fun d ↦ ⟨2 * d, .blue⟩) +
        oB.1.parts.map (fun a ↦ ⟨a, .blue⟩) + oR.1.parts.map (fun a ↦ ⟨a, .red⟩) :=
    hSetEvenOddEquiv_symm_apply_parts n ⟨m, j, e, oB, oR⟩
  rw [evenPartCount_def, hparts, Multiset.filter_add, Multiset.filter_add,
    h1, h2, h3, add_zero, add_zero, Multiset.card_map]

/-- Under `hSetEvenOddEquiv`, the total number of parts is the sum of part counts of `e`, `oB`,
and `oR`. -/
theorem card_hSetEvenOddEquiv_symm (n : ℕ)
    (m : Fin (n / 2 + 1)) (j : Fin (n - 2 * m.1 + 1))
    (e : {e : Nat.Partition m.1 // e ∈ Nat.Partition.distincts m.1})
    (oB : {oB : Nat.Partition j.1 // oB ∈ Nat.Partition.oddDistincts j.1})
    (oR : {oR : Nat.Partition (n - 2 * m.1 - j.1) //
      oR ∈ Nat.Partition.oddDistincts (n - 2 * m.1 - j.1)}) :
    ((hSetEvenOddEquiv n).symm ⟨m, j, e, oB, oR⟩).1.parts.card =
      e.1.parts.card + oB.1.parts.card + oR.1.parts.card := by
  have hparts : ((hSetEvenOddEquiv n).symm ⟨m, j, e, oB, oR⟩).1.parts =
      e.1.parts.map (fun d ↦ ⟨2 * d, .blue⟩) +
        oB.1.parts.map (fun a ↦ ⟨a, .blue⟩) + oR.1.parts.map (fun a ↦ ⟨a, .red⟩) :=
    hSetEvenOddEquiv_symm_apply_parts n ⟨m, j, e, oB, oR⟩
  rw [hparts]
  simp only [Multiset.card_add, Multiset.card_map]

/-- Non-vacuity witness showing `IsEvenBlueOnly` is neither tautological nor unsatisfiable. -/
theorem exists_isEvenBlueOnly_and_not :
    (∃ π : TwoColorPartition 2, IsEvenBlueOnly π) ∧
      (∃ π : TwoColorPartition 2, ¬ IsEvenBlueOnly π) := by
  let π₁ : TwoColorPartition 2 :=
    ⟨↑([⟨2, .blue⟩] : List ColoredPart), by simp, by simp⟩
  let π₂ : TwoColorPartition 2 :=
    ⟨↑([⟨2, .red⟩] : List ColoredPart), by simp, by simp⟩
  refine ⟨⟨π₁, fun x hx _ ↦ ?_⟩, ⟨π₂, fun h ↦ ?_⟩⟩
  · have hmem : x ∈ (↑([⟨2, .blue⟩] : List ColoredPart) : Multiset ColoredPart) := hx
    rw [Multiset.mem_coe, List.mem_singleton] at hmem; subst hmem; rfl
  · exact absurd (h ⟨2, .red⟩ (by simp [π₂]) (by decide)) (by decide)

/-- Non-vacuity witness showing `IsColorDistinct` is neither tautological nor unsatisfiable. -/
theorem exists_isColorDistinct_and_not :
    (∃ π : TwoColorPartition 2, IsColorDistinct π) ∧
      (∃ π : TwoColorPartition 2, ¬ IsColorDistinct π) := by
  let π₁ : TwoColorPartition 2 :=
    ⟨↑([⟨1, .blue⟩, ⟨1, .red⟩] : List ColoredPart), by simp, by simp⟩
  let π₂ : TwoColorPartition 2 :=
    ⟨↑([⟨1, .blue⟩, ⟨1, .blue⟩] : List ColoredPart), by simp, by simp⟩
  refine ⟨⟨π₁, ?_⟩, ⟨π₂, ?_⟩⟩
  · rw [isColorDistinct_iff]
    change (↑([⟨1, .blue⟩, ⟨1, .red⟩] : List ColoredPart) : Multiset ColoredPart).Nodup
    simp [List.nodup_cons]
  · rw [isColorDistinct_iff]
    change ¬ (↑([⟨1, .blue⟩, ⟨1, .blue⟩] : List ColoredPart) : Multiset ColoredPart).Nodup
    simp [List.nodup_cons]

end Papers.arxiv_2512_23391
