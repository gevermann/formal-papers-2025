module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair Split Trees and Outer-Box Lattice Packing (`arXiv:2502.17600`)

This module defines tight axis-aligned bounding boxes, half-open outer boxes, a coordinate-wise
lattice-point packing lemma (`length_le_packing_boxes`), and the fair split tree (`SplitTree`,
`buildSplitTree`) of Callahan and Kosaraju (1995), supporting the WSPD existence proof in
`Papers.arxiv_2502_17600.WSPD`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Axis-aligned bounding boxes of finite point sets -/

/-- Minimum `j`-th coordinate of a nonempty finite point set `P ⊆ ℝ^d`. -/
noncomputable def bboxLo {d : ℕ} (P : Finset (Point d)) (hP : P.Nonempty) (j : Fin d) : ℝ := by
  classical
  exact (P.image (fun p : Point d ↦ p j)).min' (hP.image _)

/-- Maximum `j`-th coordinate of a nonempty finite point set `P ⊆ ℝ^d`. -/
noncomputable def bboxHi {d : ℕ} (P : Finset (Point d)) (hP : P.Nonempty) (j : Fin d) : ℝ := by
  classical
  exact (P.image (fun p : Point d ↦ p j)).max' (hP.image _)

/-- Side length of the tight bounding box of `P` along coordinate `j`. -/
noncomputable def bboxSide {d : ℕ} (P : Finset (Point d)) (hP : P.Nonempty) (j : Fin d) : ℝ :=
  bboxHi P hP j - bboxLo P hP j

/-- Maximum side length `L_max(P)` of the tight bounding box of `P`. -/
noncomputable def bboxMaxSide {d : ℕ} (hd : 0 < d) (P : Finset (Point d)) (hP : P.Nonempty) :
    ℝ := by
  classical
  exact ((Finset.univ : Finset (Fin d)).image (bboxSide P hP)).max'
    (Finset.image_nonempty.mpr ⟨⟨0, hd⟩, Finset.mem_univ _⟩)

/-- Center of the tight bounding box of `P`. -/
noncomputable def bboxCenter {d : ℕ} (P : Finset (Point d)) (hP : P.Nonempty) : Point d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (bboxLo P hP j + bboxHi P hP j) / 2

theorem bboxSide_eq {d : ℕ} (P : Finset (Point d)) (hP : P.Nonempty) (j : Fin d) :
    bboxSide P hP j = bboxHi P hP j - bboxLo P hP j := by rfl

theorem bboxCenter_apply {d : ℕ} (P : Finset (Point d)) (hP : P.Nonempty) (j : Fin d) :
    bboxCenter P hP j = (bboxLo P hP j + bboxHi P hP j) / 2 := by
  simp [bboxCenter]

theorem bboxLo_le {d : ℕ} {P : Finset (Point d)} (hP : P.Nonempty) {p : Point d} (hp : p ∈ P)
    (j : Fin d) : bboxLo P hP j ≤ p j := by
  classical
  dsimp only [bboxLo]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

theorem le_bboxHi {d : ℕ} {P : Finset (Point d)} (hP : P.Nonempty) {p : Point d} (hp : p ∈ P)
    (j : Fin d) : p j ≤ bboxHi P hP j := by
  classical
  dsimp only [bboxHi]
  exact Finset.le_max' (P.image (fun p : Point d ↦ p j)) (p j) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

theorem exists_mem_eq_bboxLo {d : ℕ} {P : Finset (Point d)} (hP : P.Nonempty) (j : Fin d) :
    ∃ p ∈ P, p j = bboxLo P hP j := by
  classical
  dsimp only [bboxLo]
  have hmem := Finset.min'_mem (P.image fun p : Point d ↦ p j) (hP.image _)
  exact Finset.mem_image.mp hmem

theorem exists_mem_eq_bboxHi {d : ℕ} {P : Finset (Point d)} (hP : P.Nonempty) (j : Fin d) :
    ∃ p ∈ P, p j = bboxHi P hP j := by
  classical
  dsimp only [bboxHi]
  have hmem := Finset.max'_mem (P.image fun p : Point d ↦ p j) (hP.image _)
  exact Finset.mem_image.mp hmem

theorem bboxSide_nonneg {d : ℕ} {P : Finset (Point d)} (hP : P.Nonempty) (j : Fin d) :
    0 ≤ bboxSide P hP j := by
  have ⟨p, hp⟩ := hP
  have h1 := bboxLo_le hP hp j
  have h2 := le_bboxHi hP hp j
  dsimp [bboxSide]
  linarith

theorem bboxSide_le_bboxMaxSide {d : ℕ} (hd : 0 < d) {P : Finset (Point d)} (hP : P.Nonempty)
    (j : Fin d) : bboxSide P hP j ≤ bboxMaxSide hd P hP := by
  classical
  dsimp only [bboxMaxSide]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

theorem exists_axis_bboxMaxSide {d : ℕ} (hd : 0 < d) {P : Finset (Point d)} (hP : P.Nonempty) :
    ∃ j : Fin d, bboxSide P hP j = bboxMaxSide hd P hP := by
  classical
  dsimp only [bboxMaxSide]
  have hmem := Finset.max'_mem ((Finset.univ : Finset (Fin d)).image (bboxSide P hP))
    (Finset.image_nonempty.mpr ⟨⟨0, hd⟩, Finset.mem_univ _⟩)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

theorem bboxMaxSide_nonneg {d : ℕ} (hd : 0 < d) {P : Finset (Point d)} (hP : P.Nonempty) :
    0 ≤ bboxMaxSide hd P hP :=
  le_trans (bboxSide_nonneg hP ⟨0, hd⟩) (bboxSide_le_bboxMaxSide hd hP ⟨0, hd⟩)

theorem bboxMaxSide_mono {d : ℕ} (hd : 0 < d) {Q P : Finset (Point d)}
    (hQ : Q.Nonempty) (hP : P.Nonempty) (hQP : Q ⊆ P) :
    bboxMaxSide hd Q hQ ≤ bboxMaxSide hd P hP := by
  obtain ⟨j, hj⟩ := exists_axis_bboxMaxSide hd hQ
  rw [← hj]
  refine le_trans ?_ (bboxSide_le_bboxMaxSide hd hP j)
  obtain ⟨p, hpQ, hpLo⟩ := exists_mem_eq_bboxLo hQ j
  obtain ⟨q, hqQ, hqHi⟩ := exists_mem_eq_bboxHi hQ j
  have h1 := bboxLo_le hP (hQP hpQ) j
  have h2 := le_bboxHi hP (hQP hqQ) j
  dsimp [bboxSide]
  linarith

theorem bboxMaxSide_singleton {d : ℕ} (hd : 0 < d) (p : Point d) :
    bboxMaxSide hd {p} (Finset.singleton_nonempty p) = 0 := by
  obtain ⟨j, hj⟩ := exists_axis_bboxMaxSide hd (Finset.singleton_nonempty p)
  rw [← hj]
  obtain ⟨a, ha, haLo⟩ := exists_mem_eq_bboxLo (Finset.singleton_nonempty p) j
  obtain ⟨b, hb, hbHi⟩ := exists_mem_eq_bboxHi (Finset.singleton_nonempty p) j
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  dsimp [bboxSide]
  linarith

theorem bboxMaxSide_pos_of_two_le {d : ℕ} (hd : 0 < d) {P : Finset (Point d)}
    (hP : P.Nonempty) (hcard : 2 ≤ P.card) : 0 < bboxMaxSide hd P hP := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hex : ∃ j : Fin d, p j ≠ q j := by
    by_contra hall
    push Not at hall
    apply hpq
    ext j
    exact hall j
  obtain ⟨j, hj⟩ := hex
  have h1 := bboxLo_le hP hp j
  have h2 := le_bboxHi hP hp j
  have h3 := bboxLo_le hP hq j
  have h4 := le_bboxHi hP hq j
  have hpos : 0 < bboxSide P hP j := by
    dsimp [bboxSide]
    rcases lt_or_gt_of_ne hj with hlt | hgt <;> linarith
  exact lt_of_lt_of_le hpos (bboxSide_le_bboxMaxSide hd hP j)

theorem dist_bboxCenter_le {d : ℕ} (hd : 0 < d) {P : Finset (Point d)} (hP : P.Nonempty)
    {p : Point d} (hp : p ∈ P) :
    dist p (bboxCenter P hP) ≤ (Real.sqrt d / 2) * bboxMaxSide hd P hP := by
  have hL := bboxMaxSide_nonneg hd hP
  have hsq : dist p (bboxCenter P hP) ^ 2 ≤ ((Real.sqrt d / 2) * bboxMaxSide hd P hP) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    have hsum : ∑ j : Fin d, dist (p j) ((bboxCenter P hP) j) ^ 2 ≤
        ∑ _j : Fin d, (bboxMaxSide hd P hP / 2) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hlo := bboxLo_le hP hp j
      have hhi := le_bboxHi hP hp j
      have hside : bboxHi P hP j - bboxLo P hP j ≤ bboxMaxSide hd P hP :=
        bboxSide_le_bboxMaxSide hd hP j
      have hcj : (bboxCenter P hP) j = (bboxLo P hP j + bboxHi P hP j) / 2 := by
        simp [bboxCenter]
      have habs : |p j - (bboxCenter P hP) j| ≤ bboxMaxSide hd P hP / 2 := by
        rw [hcj, abs_le]
        constructor <;> linarith
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc
      ∑ j : Fin d, dist (p j) ((bboxCenter P hP) j) ^ 2
        ≤ ∑ _j : Fin d, (bboxMaxSide hd P hP / 2) ^ 2 := hsum
      _ = (d : ℝ) * (bboxMaxSide hd P hP / 2) ^ 2 := by simp
      _ = (Real.sqrt d ^ 2) * (bboxMaxSide hd P hP / 2) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d)]
      _ = ((Real.sqrt d / 2) * bboxMaxSide hd P hP) ^ 2 := by ring
  nlinarith [dist_nonneg (x := p) (y := bboxCenter P hP),
    show 0 ≤ (Real.sqrt d / 2) * bboxMaxSide hd P hP by positivity]

/-! ### Half-open outer boxes and lattice-point packing -/

/-- A half-open axis-aligned box `∏_j [lo_j, hi_j)` in `ℝ^d`, where `none` means unbounded. -/
abbrev OuterBox (d : ℕ) := Fin d → Option ℝ × Option ℝ

/-- Membership `p ∈ ∏_j [lo_j, hi_j)`. -/
@[expose] def OuterBox.Mem {d : ℕ} (B : OuterBox d) (p : Point d) : Prop :=
  ∀ j : Fin d,
    (match (B j).1 with | some a => a ≤ p j | none => True) ∧
    (match (B j).2 with | some b => p j < b | none => True)

/-- Every bounded side of `B` has length at least `r`. -/
@[expose] def OuterBox.SideGe {d : ℕ} (r : ℝ) (B : OuterBox d) : Prop :=
  ∀ j : Fin d, match B j with
    | (some a, some b) => r ≤ b - a
    | _ => True

theorem OuterBox.SideGe.mono {d : ℕ} {r₁ r₂ : ℝ} {B : OuterBox d}
    (h : B.SideGe r₂) (hle : r₁ ≤ r₂) : B.SideGe r₁ := by
  intro j
  have hj := h j
  cases hBj : B j with
  | mk lo hi =>
    rw [hBj] at hj
    cases lo <;> cases hi <;> simp only at hj ⊢
    linarith

/-- The entire space `ℝ^d` as an unbounded `OuterBox`. -/
@[expose] def OuterBox.univ (d : ℕ) : OuterBox d := fun _ ↦ (none, none)

/-- Left half of `B` cut at hyperplane `x_j = m`. -/
@[expose] def OuterBox.splitLeft {d : ℕ} (B : OuterBox d) (j : Fin d) (m : ℝ) : OuterBox d :=
  Function.update B j ((B j).1, some m)

@[simp] theorem OuterBox.splitLeft_self {d : ℕ} (B : OuterBox d) (j : Fin d) (m : ℝ) :
    B.splitLeft j m j = ((B j).1, some m) := by simp [OuterBox.splitLeft]

@[simp] theorem OuterBox.splitLeft_ne {d : ℕ} (B : OuterBox d) {j c : Fin d} (m : ℝ)
    (h : c ≠ j) : B.splitLeft j m c = B c := by simp [OuterBox.splitLeft, h]

/-- Right half of `B` cut at hyperplane `x_j = m`. -/
@[expose] def OuterBox.splitRight {d : ℕ} (B : OuterBox d) (j : Fin d) (m : ℝ) : OuterBox d :=
  Function.update B j (some m, (B j).2)

@[simp] theorem OuterBox.splitRight_self {d : ℕ} (B : OuterBox d) (j : Fin d) (m : ℝ) :
    B.splitRight j m j = (some m, (B j).2) := by simp [OuterBox.splitRight]

@[simp] theorem OuterBox.splitRight_ne {d : ℕ} (B : OuterBox d) {j c : Fin d} (m : ℝ)
    (h : c ≠ j) : B.splitRight j m c = B c := by simp [OuterBox.splitRight, h]

/-- Coordinate-wise lattice-point witness: any half-open interval `[lo, hi)` of length `≥ δ`
containing a point `q` with `|q - c| ≤ R` contains an integer multiple `k * δ` with
`|k * δ - c| ≤ R + δ`. -/
private theorem exists_lattice_coord {lo hi : Option ℝ} {q c R δ : ℝ}
    (hδ : 0 < δ)
    (hlo : ∀ a, lo = some a → a ≤ q)
    (hhi : ∀ b, hi = some b → q < b)
    (hside : ∀ a b, lo = some a → hi = some b → δ ≤ b - a)
    (hdist : |q - c| ≤ R) :
    ∃ k : ℤ,
      (∀ a, lo = some a → a ≤ (k : ℝ) * δ) ∧
      (∀ b, hi = some b → (k : ℝ) * δ < b) ∧
      |(k : ℝ) * δ - c| ≤ R + δ := by
  let u : ℝ := match lo, hi with
    | none, none => q
    | some _, none => q
    | none, some b => min q (b - δ)
    | some a, some b => max a (min q (b - δ))
  have hu_lo : ∀ a, lo = some a → a ≤ u := by
    intro a ha
    subst ha
    cases hi with
    | none => exact hlo a rfl
    | some b => exact le_max_left a _
  have hu_hi : ∀ b, hi = some b → u + δ ≤ b := by
    intro b hb
    subst hb
    cases lo with
    | none => dsimp [u]; linarith [min_le_right q (b - δ)]
    | some a =>
      dsimp [u]
      have h1 : δ ≤ b - a := hside a b rfl rfl
      have h2 : min q (b - δ) ≤ b - δ := min_le_right _ _
      have h3 : max a (min q (b - δ)) ≤ b - δ := max_le (by linarith) h2
      linarith
  have hu_le_q : u ≤ q := by
    cases lo with
    | none =>
      cases hi with
      | none => exact le_rfl
      | some b => exact min_le_left q (b - δ)
    | some a =>
      cases hi with
      | none => exact le_rfl
      | some b => exact max_le (hlo a rfl) (min_le_left q (b - δ))
  have hq_sub_lt_u : q - δ < u := by
    cases lo with
    | none =>
      cases hi with
      | none => dsimp [u]; linarith
      | some b =>
        dsimp [u]
        have := hhi b rfl
        exact lt_min (by linarith) (by linarith)
    | some a =>
      cases hi with
      | none => dsimp [u]; linarith
      | some b =>
        dsimp [u]
        have := hhi b rfl
        exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)
  let k : ℤ := Int.ceil (u / δ)
  have hk1 : u ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp (Int.le_ceil (u / δ))
  have hk2 : (k : ℝ) * δ < u + δ := by
    have h := Int.ceil_lt_add_one (u / δ)
    have h' : (k : ℝ) * δ < (u / δ + 1) * δ := mul_lt_mul_of_pos_right h hδ
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hδ), one_mul] at h'
    exact h'
  refine ⟨k, fun a ha ↦ le_trans (hu_lo a ha) hk1, fun b hb ↦ lt_of_lt_of_le hk2 (hu_hi b hb), ?_⟩
  have hkq : |(k : ℝ) * δ - q| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |(k : ℝ) * δ - c| ≤ |(k : ℝ) * δ - q| + |q - c| := by
    have : (k : ℝ) * δ - c = ((k : ℝ) * δ - q) + (q - c) := by ring
    rw [this]
    exact abs_add_le _ _
  linarith

/-- Lattice-point packing for pairwise disjoint half-open boxes in `ℝ^d`:
a list of pairwise disjoint boxes of side `≥ δ`, each containing a point within `L∞` distance
`R` of `center`, has length at most `(2 * ⌈(R + δ) / δ⌉ + 1)^d`. -/
theorem length_le_packing_boxes {d : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    (center : Point d) (boxes : List (OuterBox d))
    (hSide : ∀ B ∈ boxes, B.SideGe δ)
    (hNear : ∀ B ∈ boxes, ∃ q : Point d, B.Mem q ∧ ∀ j : Fin d, |q j - center j| ≤ R)
    (hDisj : ∀ (i₁ i₂ : Fin boxes.length), i₁ ≠ i₂ →
      ∀ p : Point d, ¬ ((boxes.get i₁).Mem p ∧ (boxes.get i₂).Mem p)) :
    boxes.length ≤ (2 * Nat.ceil ((R + δ) / δ) + 1) ^ d := by
  classical
  set M : ℕ := Nat.ceil ((R + δ) / δ)
  have hM : (R + δ) / δ ≤ (M : ℝ) := Nat.le_ceil _
  have hex : ∀ i : Fin boxes.length, ∃ k : Fin d → ℤ,
      (boxes.get i).Mem ((EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (k j : ℝ) * δ) ∧
      ∀ j : Fin d, |(k j : ℝ) * δ - center j| ≤ R + δ := by
    intro i
    have hBi : boxes.get i ∈ boxes := List.get_mem boxes i
    obtain ⟨q, hqMem, hqNear⟩ := hNear _ hBi
    have hcoord : ∀ j : Fin d, ∃ kj : ℤ,
        (∀ a, ((boxes.get i) j).1 = some a → a ≤ (kj : ℝ) * δ) ∧
        (∀ b, ((boxes.get i) j).2 = some b → (kj : ℝ) * δ < b) ∧
        |(kj : ℝ) * δ - center j| ≤ R + δ := by
      intro j
      refine exists_lattice_coord hδ ?_ ?_ ?_ (hqNear j)
      · intro a ha; have h := (hqMem j).1; rwa [ha] at h
      · intro b hb; have h := (hqMem j).2; rwa [hb] at h
      · intro a b ha hb
        have h := hSide _ hBi j
        cases hBj : boxes.get i j with
        | mk lo hi =>
          rw [hBj] at ha hb h
          simp only at ha hb
          rw [ha, hb] at h
          exact h
    choose k hk using hcoord
    refine ⟨k, fun j ↦ ?_, fun j ↦ (hk j).2.2⟩
    have hpt : ((EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (k j : ℝ) * δ) j = (k j : ℝ) * δ :=
      by simp
    rw [hpt]
    constructor
    · cases h1 : ((boxes.get i) j).1 with
      | none => trivial
      | some a => exact (hk j).1 a h1
    · cases h2 : ((boxes.get i) j).2 with
      | none => trivial
      | some b => exact (hk j).2.1 b h2
  choose k hkMem hkNear using hex
  let loZ (j : Fin d) : ℤ := Int.ceil (center j / δ - (M : ℝ))
  have hk_tight : ∀ i : Fin boxes.length, ∀ j : Fin d,
      k i j ∈ Finset.Icc (loZ j) (loZ j + 2 * (M : ℤ)) := by
    intro i j
    rw [Finset.mem_Icc]
    have habs : |(k i j : ℝ) - center j / δ| ≤ (M : ℝ) := by
      have h1 : |(k i j : ℝ) * δ - center j| / δ ≤ (R + δ) / δ :=
        div_le_div_of_nonneg_right (hkNear i j) (le_of_lt hδ)
      have h2 : |(k i j : ℝ) * δ - center j| / δ = |(k i j : ℝ) - center j / δ| := by
        conv_lhs => rw [show |(k i j : ℝ) * δ - center j| / δ =
          |(k i j : ℝ) * δ - center j| / |δ| by rw [abs_of_pos hδ]]
        rw [← abs_div, sub_div, mul_div_cancel_right₀ _ (ne_of_gt hδ)]
      linarith
    rw [abs_le] at habs
    have h1 : loZ j ≤ k i j := Int.ceil_le.mpr (by linarith)
    have h2 : (k i j : ℝ) < ((loZ j + 2 * (M : ℤ) + 1 : ℤ) : ℝ) := by
      have hc : center j / δ - (M : ℝ) ≤ (loZ j : ℝ) := Int.le_ceil _
      push_cast
      linarith
    have h2' : k i j < loZ j + 2 * (M : ℤ) + 1 := Int.cast_lt.mp h2
    exact ⟨h1, by omega⟩
  have hinj : Function.Injective k := by
    intro i₁ i₂ heq
    by_contra hne
    have hpt := hDisj i₁ i₂ hne ((EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ (k i₁ j : ℝ) * δ)
    exact hpt ⟨hkMem i₁, heq ▸ hkMem i₂⟩
  have hsub : Finset.univ.image k ⊆ Fintype.piFinset (fun j : Fin d ↦
      Finset.Icc (loZ j) (loZ j + 2 * (M : ℤ))) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    rw [Fintype.mem_piFinset]
    exact hk_tight i
  calc
    boxes.length = (Finset.univ : Finset (Fin boxes.length)).card := (Finset.card_fin _).symm
    _ = (Finset.univ.image k).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Fintype.piFinset fun j : Fin d ↦
          Finset.Icc (loZ j) (loZ j + 2 * (M : ℤ))).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d, (Finset.Icc (loZ j) (loZ j + 2 * (M : ℤ))).card :=
        Fintype.card_piFinset _
    _ = (2 * M + 1) ^ d := by
        have hcard : ∀ j : Fin d, (Finset.Icc (loZ j) (loZ j + 2 * (M : ℤ))).card = 2 * M + 1 := by
          intro j
          rw [Int.card_Icc]
          omega
        simp [hcard]

/-! ### Fair split tree -/

/-- A node of a fair split tree on a finite point set in `ℝ^d`. -/
inductive SplitTree (d : ℕ) where
  | leaf (p : Point d) (outer : OuterBox d)
  | node (pts : Finset (Point d)) (outer : OuterBox d) (left right : SplitTree d)

/-- The point set represented by a `SplitTree` node. -/
@[expose] def SplitTree.pts {d : ℕ} : SplitTree d → Finset (Point d)
  | .leaf p _ => {p}
  | .node P _ _ _ => P

@[simp] theorem SplitTree.pts_leaf {d : ℕ} (p : Point d) (B : OuterBox d) :
    (SplitTree.leaf p B).pts = {p} := rfl

@[simp] theorem SplitTree.pts_node {d : ℕ} (P : Finset (Point d)) (B : OuterBox d)
    (l r : SplitTree d) : (SplitTree.node P B l r).pts = P := rfl

/-- The half-open outer box of a `SplitTree` node. -/
@[expose] def SplitTree.outer {d : ℕ} : SplitTree d → OuterBox d
  | .leaf _ B => B
  | .node _ B _ _ => B

/-- Number of nodes in a `SplitTree`. -/
@[expose] def SplitTree.nodeCount {d : ℕ} : SplitTree d → ℕ
  | .leaf _ _ => 1
  | .node _ _ l r => 1 + l.nodeCount + r.nodeCount

@[simp] theorem SplitTree.nodeCount_leaf {d : ℕ} (p : Point d) (B : OuterBox d) :
    (SplitTree.leaf p B).nodeCount = 1 := rfl

@[simp] theorem SplitTree.nodeCount_node {d : ℕ} (P : Finset (Point d)) (B : OuterBox d)
    (l r : SplitTree d) :
    (SplitTree.node P B l r).nodeCount = 1 + l.nodeCount + r.nodeCount := rfl

/-- Number of internal nodes in a `SplitTree`. -/
@[expose] def SplitTree.internalCount {d : ℕ} : SplitTree d → ℕ
  | .leaf _ _ => 0
  | .node _ _ l r => 1 + l.internalCount + r.internalCount

@[simp] theorem SplitTree.internalCount_leaf {d : ℕ} (p : Point d) (B : OuterBox d) :
    (SplitTree.leaf p B).internalCount = 0 := rfl

@[simp] theorem SplitTree.internalCount_node {d : ℕ} (P : Finset (Point d)) (B : OuterBox d)
    (l r : SplitTree d) :
    (SplitTree.internalCount (.node P B l r)) = 1 + l.internalCount + r.internalCount := rfl

/-- Well-formedness invariant of a fair split tree. -/
@[expose] def SplitTree.WF {d : ℕ} (hd : 0 < d) : SplitTree d → Prop
  | .leaf p B => B.Mem p
  | .node P B l r =>
      ∃ (hP : P.Nonempty),
        2 ≤ P.card ∧
        l.pts ∪ r.pts = P ∧
        Disjoint l.pts r.pts ∧
        (∀ p ∈ P, B.Mem p) ∧
        (∀ p, l.outer.Mem p → B.Mem p) ∧
        (∀ p, r.outer.Mem p → B.Mem p) ∧
        (∀ p, ¬ (l.outer.Mem p ∧ r.outer.Mem p)) ∧
        l.outer.SideGe (bboxMaxSide hd P hP / 2) ∧
        r.outer.SideGe (bboxMaxSide hd P hP / 2) ∧
        l.WF hd ∧
        r.WF hd

theorem SplitTree.WF.nonempty {d : ℕ} {hd : 0 < d} {t : SplitTree d} (ht : t.WF hd) :
    t.pts.Nonempty := by
  cases t with
  | leaf p _ => exact Finset.singleton_nonempty p
  | node P _ _ _ => exact ht.choose

theorem SplitTree.WF.mem_outer {d : ℕ} {hd : 0 < d} {t : SplitTree d} (ht : t.WF hd)
    {p : Point d} (hp : p ∈ t.pts) : t.outer.Mem p := by
  cases t with
  | leaf q B =>
    simp only [SplitTree.pts, Finset.mem_singleton] at hp
    subst hp; exact ht
  | node P B l r =>
    rcases ht with ⟨_, _, _, _, hmem, _, _, _, _, _, _, _⟩
    exact hmem p hp

theorem SplitTree.WF.internalCount_eq {d : ℕ} {hd : 0 < d} {t : SplitTree d} (ht : t.WF hd) :
    t.internalCount + 1 = t.pts.card := by
  induction t with
  | leaf p B => simp [SplitTree.internalCount, SplitTree.pts]
  | node P B l r ihl ihr =>
    rcases ht with ⟨_, _, hunion, hdisj, _, _, _, _, _, _, hwl, hwr⟩
    have hcard : P.card = l.pts.card + r.pts.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hl := ihl hwl
    have hr := ihr hwr
    simp only [SplitTree.internalCount, SplitTree.pts]
    omega

/-- Maximum bounding-box side length of a `SplitTree` node. -/
noncomputable def SplitTree.maxSide {d : ℕ} (hd : 0 < d) (t : SplitTree d) : ℝ :=
  if h : t.pts.Nonempty then bboxMaxSide hd t.pts h else 0

theorem SplitTree.maxSide_eq {d : ℕ} (hd : 0 < d) {t : SplitTree d} (h : t.pts.Nonempty) :
    t.maxSide hd = bboxMaxSide hd t.pts h :=
  dite_eq_left h

theorem SplitTree.maxSide_leaf {d : ℕ} (hd : 0 < d) (p : Point d) (B : OuterBox d) :
    (SplitTree.leaf p B).maxSide hd = 0 := by
  rw [SplitTree.maxSide_eq hd (t := .leaf p B) (Finset.singleton_nonempty p)]
  exact bboxMaxSide_singleton hd p

theorem SplitTree.maxSide_pos_of_node {d : ℕ} {hd : 0 < d} {P : Finset (Point d)}
    {B : OuterBox d} {l r : SplitTree d} (h : (SplitTree.node P B l r).WF hd) :
    0 < (SplitTree.node P B l r).maxSide hd := by
  rcases h with ⟨hP, h2, _⟩
  rw [SplitTree.maxSide_eq hd (t := .node P B l r) hP]
  exact bboxMaxSide_pos_of_two_le hd hP h2

private noncomputable def buildSplitTreeAux {d : ℕ} (hd : 0 < d)
    (P : Finset (Point d)) (B : OuterBox d) : SplitTree d := by
  classical
  exact if h2 : 2 ≤ P.card then
    have hP : P.Nonempty := Finset.card_pos.mp (by omega)
    let j : Fin d := (exists_axis_bboxMaxSide hd hP).choose
    let m : ℝ := (bboxLo P hP j + bboxHi P hP j) / 2
    let P₁ : Finset (Point d) := P.filter fun p ↦ p j < m
    let P₂ : Finset (Point d) := P.filter fun p ↦ m ≤ p j
    have hcard1 : P₁.card < P.card := by
      obtain ⟨q, hqP, hqHi⟩ := exists_mem_eq_bboxHi hP j
      have hpos : 0 < bboxSide P hP j := by
        rw [(exists_axis_bboxMaxSide hd hP).choose_spec]
        exact bboxMaxSide_pos_of_two_le hd hP h2
      have hqNot : q ∉ P₁ := by
        simp only [P₁, Finset.mem_filter, not_and, not_lt]
        intro _; dsimp [m, bboxSide] at hpos ⊢; linarith
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ P, fun heq ↦ hqNot (heq.symm ▸ hqP)⟩)
    have hcard2 : P₂.card < P.card := by
      obtain ⟨p, hpP, hpLo⟩ := exists_mem_eq_bboxLo hP j
      have hpos : 0 < bboxSide P hP j := by
        rw [(exists_axis_bboxMaxSide hd hP).choose_spec]
        exact bboxMaxSide_pos_of_two_le hd hP h2
      have hpNot : p ∉ P₂ := by
        simp only [P₂, Finset.mem_filter, not_and, not_le]
        intro _; dsimp [m, bboxSide] at hpos ⊢; linarith
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ P, fun heq ↦ hpNot (heq.symm ▸ hpP)⟩)
    .node P B (buildSplitTreeAux hd P₁ (B.splitLeft j m))
      (buildSplitTreeAux hd P₂ (B.splitRight j m))
  else if hne : P.Nonempty then
    .leaf hne.choose B
  else
    .leaf 0 B
termination_by P.card

private theorem buildSplitTreeAux_spec {d : ℕ} (hd : 0 < d) (P : Finset (Point d))
    (hP : P.Nonempty) (B : OuterBox d)
    (hMem : ∀ p ∈ P, B.Mem p)
    (hSide : B.SideGe (bboxMaxSide hd P hP / 2)) :
    (buildSplitTreeAux hd P B).pts = P ∧
    (buildSplitTreeAux hd P B).outer = B ∧
    (buildSplitTreeAux hd P B).WF hd := by
  classical
  induction hn : P.card using Nat.strong_induction_on generalizing P B with
  | ind k ih =>
    unfold buildSplitTreeAux
    by_cases h2 : 2 ≤ P.card
    · rw [dite_eq_left h2]
      set j : Fin d := (exists_axis_bboxMaxSide hd hP).choose
      have hj : bboxSide P hP j = bboxMaxSide hd P hP :=
        (exists_axis_bboxMaxSide hd hP).choose_spec
      set m : ℝ := (bboxLo P hP j + bboxHi P hP j) / 2
      set P₁ : Finset (Point d) := P.filter fun p ↦ p j < m
      set P₂ : Finset (Point d) := P.filter fun p ↦ m ≤ p j
      have hpos : 0 < bboxSide P hP j := hj ▸ bboxMaxSide_pos_of_two_le hd hP h2
      obtain ⟨pLo, hpLoP, hpLo⟩ := exists_mem_eq_bboxLo hP j
      obtain ⟨pHi, hpHiP, hpHi⟩ := exists_mem_eq_bboxHi hP j
      have hP1ne : P₁.Nonempty := ⟨pLo, Finset.mem_filter.mpr ⟨hpLoP, by
        dsimp [m, bboxSide] at hpos ⊢; linarith⟩⟩
      have hP2ne : P₂.Nonempty := ⟨pHi, Finset.mem_filter.mpr ⟨hpHiP, by
        dsimp [m, bboxSide] at hpos ⊢; linarith⟩⟩
      have hP1sub : P₁ ⊆ P := Finset.filter_subset _ P
      have hP2sub : P₂ ⊆ P := Finset.filter_subset _ P
      have hP1lt : P₁.card < k := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hP1sub, fun heq ↦ ?_⟩
        have hmem : pHi ∈ P₁ := heq.symm ▸ hpHiP
        rw [Finset.mem_filter] at hmem
        dsimp [m, bboxSide] at hpos hmem
        linarith
      have hP2lt : P₂.card < k := by
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hP2sub, fun heq ↦ ?_⟩
        have hmem : pLo ∈ P₂ := heq.symm ▸ hpLoP
        rw [Finset.mem_filter] at hmem
        dsimp [m, bboxSide] at hpos hmem
        linarith
      have hL1 : bboxMaxSide hd P₁ hP1ne ≤ bboxMaxSide hd P hP :=
        bboxMaxSide_mono hd hP1ne hP hP1sub
      have hL2 : bboxMaxSide hd P₂ hP2ne ≤ bboxMaxSide hd P hP :=
        bboxMaxSide_mono hd hP2ne hP hP2sub
      have hB1_side : (B.splitLeft j m).SideGe (bboxMaxSide hd P hP / 2) := by
        intro c
        by_cases hc : c = j
        · subst hc
          simp only [OuterBox.splitLeft, Function.update_self]
          have hlo := (hMem pLo hpLoP j).1
          cases hBj1 : (B j).1 with
          | none => trivial
          | some a =>
            rw [hBj1] at hlo
            dsimp [m, bboxSide] at hj ⊢
            linarith
        · simpa [OuterBox.splitLeft, Function.update_of_ne hc] using hSide c
      have hB2_side : (B.splitRight j m).SideGe (bboxMaxSide hd P hP / 2) := by
        intro c
        by_cases hc : c = j
        · subst hc
          simp only [OuterBox.splitRight, Function.update_self]
          have hhi := (hMem pHi hpHiP j).2
          cases hBj2 : (B j).2 with
          | none => trivial
          | some b =>
            rw [hBj2] at hhi
            dsimp [m, bboxSide] at hj ⊢
            linarith
        · simpa [OuterBox.splitRight, Function.update_of_ne hc] using hSide c
      have hB1_mem : ∀ p ∈ P₁, (B.splitLeft j m).Mem p := by
        intro p hp c
        rw [Finset.mem_filter] at hp
        by_cases hc : c = j
        · subst hc
          simpa [OuterBox.splitLeft] using ⟨(hMem p hp.1 j).1, hp.2⟩
        · simpa [OuterBox.splitLeft, Function.update_of_ne hc] using hMem p hp.1 c
      have hB2_mem : ∀ p ∈ P₂, (B.splitRight j m).Mem p := by
        intro p hp c
        rw [Finset.mem_filter] at hp
        by_cases hc : c = j
        · subst hc
          simpa [OuterBox.splitRight] using ⟨hp.2, (hMem p hp.1 j).2⟩
        · simpa [OuterBox.splitRight, Function.update_of_ne hc] using hMem p hp.1 c
      obtain ⟨hpts1, houter1, hwf1⟩ := ih P₁.card hP1lt P₁ hP1ne (B.splitLeft j m) hB1_mem
        (hB1_side.mono (by linarith)) rfl
      obtain ⟨hpts2, houter2, hwf2⟩ := ih P₂.card hP2lt P₂ hP2ne (B.splitRight j m) hB2_mem
        (hB2_side.mono (by linarith)) rfl
      refine ⟨rfl, rfl, hP, h2, ?_, ?_, hMem, ?_, ?_, ?_, ?_, ?_, hwf1, hwf2⟩
      · rw [hpts1, hpts2]
        ext p
        simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          rcases lt_or_ge (p j) m with hlt | hge
          · exact Or.inl ⟨hp, hlt⟩
          · exact Or.inr ⟨hp, hge⟩
      · rw [hpts1, hpts2, Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.mem_filter] at hp1 hp2
        linarith
      · intro p hp c
        rw [houter1] at hp
        by_cases hc : c = j
        · subst hc
          have hpj := hp j
          simp only [OuterBox.splitLeft, Function.update_self] at hpj
          refine ⟨hpj.1, ?_⟩
          have hhi := (hMem pHi hpHiP j).2
          cases hBj2 : (B j).2 with
          | none => trivial
          | some b =>
            rw [hBj2] at hhi
            simp only at hhi
            dsimp [m, bboxSide] at hpos hpj ⊢
            linarith [hpj.2]
        · simpa [OuterBox.splitLeft, Function.update_of_ne hc] using hp c
      · intro p hp c
        rw [houter2] at hp
        by_cases hc : c = j
        · subst hc
          have hpj := hp j
          simp only [OuterBox.splitRight, Function.update_self] at hpj
          refine ⟨?_, hpj.2⟩
          have hlo := (hMem pLo hpLoP j).1
          cases hBj1 : (B j).1 with
          | none => trivial
          | some a =>
            rw [hBj1] at hlo
            simp only at hlo
            dsimp [m, bboxSide] at hpos hpj ⊢
            linarith [hpj.1]
        · simpa [OuterBox.splitRight, Function.update_of_ne hc] using hp c
      · intro p ⟨h1, h2'⟩
        rw [houter1] at h1; rw [houter2] at h2'
        have h1j := h1 j; have h2j := h2' j
        simp only [OuterBox.splitLeft, OuterBox.splitRight, Function.update_self] at h1j h2j
        linarith [h1j.2, h2j.1]
      · rw [houter1]; exact hB1_side
      · rw [houter2]; exact hB2_side
    · rw [dite_eq_right h2, dite_eq_left hP]
      have hcard1 : P.card = 1 := by
        have := Finset.card_pos.mpr hP; omega
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hch : hP.choose = p := Finset.mem_singleton.mp hP.choose_spec
      refine ⟨by simp [SplitTree.pts, hch], rfl, ?_⟩
      simp only [SplitTree.WF, hch]
      exact hMem p (Finset.mem_singleton_self p)

/-- Build a fair split tree on a nonempty finite point set `S ⊆ ℝ^d` (`d ≥ 1`). -/
noncomputable def buildSplitTree {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) : SplitTree d :=
  buildSplitTreeAux hd S (OuterBox.univ d)

theorem buildSplitTree_spec {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} (hS : S.Nonempty) :
    (buildSplitTree hd S).pts = S ∧ (buildSplitTree hd S).WF hd := by
  have hspec := buildSplitTreeAux_spec hd S hS (OuterBox.univ d)
    (fun _ _ _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ trivial)
  exact ⟨hspec.1, hspec.2.2⟩

end Papers.arxiv_2502_17600
