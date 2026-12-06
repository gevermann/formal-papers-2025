module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.JointIncrement

/-!
# Total Variation, Bounded Variation, and Prepartition Equivalence

This module defines Hardy-Krause bounded variation and total variation on closed rectangles
`Icc a b ⊆ Fin n → ℝ` (`eTotalVariation`, `IsJointBVOn`, `totalVariation`) and proves equivalence
between the uniform coordinate-grid supremum and suprema over `BoxIntegral.Prepartition` and
full partitions.

## Main declarations

* `Papers.arxiv_2505_01300.eTotalVariation`,
  `Papers.arxiv_2505_01300.IsJointBVOn`,
  `Papers.arxiv_2505_01300.totalVariation`.
* `Papers.arxiv_2505_01300.jointIncrement_abs_le_totalVariation`.
* `Papers.arxiv_2505_01300.eTotalVariation_eq_iSup_prepartition`,
  `Papers.arxiv_2505_01300.eTotalVariation_eq_iSup_partition`.

## Source correspondence

Formalized from `main.tex` (Section 1, Definition 1.4 at
lines 78–87).
-/

public section

open Filter Set MeasureTheory
open scoped Topology BoxIntegral ENNReal Function

namespace Papers.arxiv_2505_01300

section TotalVariation

variable {n : ℕ}

/-! ### Bounded variation and total variation (extended and real-valued) -/

/-- Extended total variation of `f : (Fin n → ℝ) → ℝ` on `[a, b]`, defined as the supremum over
all strictly monotone coordinate grids `a i = x i 0 < x i 1 < ... < x i N = b i` (`0 < N`) of
the sum of `ENNReal.ofReal |jointIncrement f ...|` over the `N^n` grid cells. Returns `0` when
`∃ i, b i ≤ a i`, and `⊤` when unbounded. -/
noncomputable def eTotalVariation (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (_ : 0 < N) (x : Fin n → Fin (N + 1) → ℝ)
    (_ : ∀ i, StrictMono (x i)) (_ : ∀ i, x i 0 = a i) (_ : ∀ i, x i (Fin.last N) = b i),
    ∑ k : Fin n → Fin N,
      ENNReal.ofReal |jointIncrement f (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|

theorem eTotalVariation_def (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    eTotalVariation f a b =
      ⨆ (N : ℕ) (_ : 0 < N) (x : Fin n → Fin (N + 1) → ℝ)
        (_ : ∀ i, StrictMono (x i)) (_ : ∀ i, x i 0 = a i) (_ : ∀ i, x i (Fin.last N) = b i),
        ∑ k : Fin n → Fin N,
          ENNReal.ofReal
            |jointIncrement f (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)| := by
  rw [eTotalVariation]

/-- `f` is of Hardy-Krause bounded variation on `[a, b]` if its extended total variation
`eTotalVariation f a b` is finite. -/
def IsJointBVOn (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : Prop :=
  eTotalVariation f a b < ⊤

theorem isJointBVOn_def (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointBVOn f a b ↔ eTotalVariation f a b < ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem isJointBVOn_iff (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointBVOn f a b ↔ eTotalVariation f a b < ⊤ :=
  Iff.rfl

/-- Real-valued total variation of `f` on `[a, b]`, defined as `(eTotalVariation f a b).toReal`. -/
noncomputable def totalVariation (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : ℝ :=
  (eTotalVariation f a b).toReal

theorem totalVariation_def (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    totalVariation f a b = (eTotalVariation f a b).toReal := by
  rw [totalVariation]

/-- Extended total variation vanishes on degenerate rectangles where `¬ ∀ i, a i < b i`. -/
theorem eTotalVariation_eq_zero_of_not_lt (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (h : ¬∀ i, a i < b i) : eTotalVariation f a b = 0 := by
  rw [eTotalVariation_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun N hN ↦ iSup_le fun x ↦ iSup_le fun hx ↦
    iSup_le fun ha ↦ iSup_le fun hb ↦ ?_)
  exfalso
  apply h
  intro i
  rw [← ha i, ← hb i]
  exact hx i (show (0 : ℕ) < N from hN)

/-- Extended total variation vanishes whenever `b i ≤ a i` in some coordinate `i`. -/
theorem eTotalVariation_eq_zero_of_le (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    {i : Fin n} (h : b i ≤ a i) : eTotalVariation f a b = 0 :=
  eTotalVariation_eq_zero_of_not_lt f fun hall ↦ (hall i).not_ge h

/-- Real-valued total variation vanishes on degenerate rectangles where `¬ ∀ i, a i < b i`. -/
theorem totalVariation_eq_zero_of_not_lt (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (h : ¬∀ i, a i < b i) : totalVariation f a b = 0 := by
  rw [totalVariation_def, eTotalVariation_eq_zero_of_not_lt f h, ENNReal.toReal_zero]

/-- Real-valued total variation vanishes whenever `b i ≤ a i` in some coordinate `i`. -/
theorem totalVariation_eq_zero_of_le (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    {i : Fin n} (h : b i ≤ a i) : totalVariation f a b = 0 :=
  totalVariation_eq_zero_of_not_lt f fun hall ↦ (hall i).not_ge h

/-- Functions of bounded variation have finite extended total variation. -/
theorem IsJointBVOn.eTotalVariation_lt_top {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) : eTotalVariation f a b < ⊤ :=
  hf

/-- Functions of bounded variation have non-infinite extended total variation. -/
theorem IsJointBVOn.eTotalVariation_ne_top {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) : eTotalVariation f a b ≠ ⊤ :=
  hf.ne

/-- Conversion from `totalVariation` back to `eTotalVariation` under `IsJointBVOn`. -/
theorem ofReal_totalVariation {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) : ENNReal.ofReal (totalVariation f a b) = eTotalVariation f a b := by
  rw [totalVariation_def, ENNReal.ofReal_toReal hf.eTotalVariation_ne_top]

/-- `totalVariation` is always nonnegative. -/
theorem totalVariation_nonneg (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    0 ≤ totalVariation f a b :=
  ENNReal.toReal_nonneg

/-- Single-rectangle increment lower bound on `eTotalVariation`. -/
theorem ofReal_abs_jointIncrement_le_eTotalVariation (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : a ≤ b) : ENNReal.ofReal |jointIncrement f a b| ≤ eTotalVariation f a b := by
  by_cases hlt : ∀ i, a i < b i
  · rw [eTotalVariation_def]
    let x : Fin n → Fin 2 → ℝ := fun i j ↦ if j = 0 then a i else b i
    have hx : ∀ i, StrictMono (x i) := fun i j₁ j₂ hj ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all [x, hlt i]
    have ha : ∀ i, x i 0 = a i := fun i ↦ rfl
    have hb : ∀ i, x i (Fin.last 1) = b i := fun i ↦ rfl
    refine le_iSup₂_of_le 1 Nat.one_pos <| le_iSup_of_le x <| le_iSup_of_le hx <|
      le_iSup_of_le ha <| le_iSup_of_le hb ?_
    rw [Fintype.sum_unique]
    have hlo : (fun i ↦ x i ((default : Fin n → Fin 1) i).castSucc) = a := by ext i; simp [x]
    have hhi : (fun i ↦ x i ((default : Fin n → Fin 1) i).succ) = b := by ext i; simp [x]
    rw [hlo, hhi]
  · push Not at hlt
    rcases hlt with ⟨i, hi⟩
    rw [jointIncrement_eq_zero_of_eq f (le_antisymm (hab i) hi), abs_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- On `[a, b]` with `a ≤ b` where `f` is of bounded variation, `|jointIncrement f a b|` is
bounded by `totalVariation f a b`. -/
theorem jointIncrement_abs_le_totalVariation {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointBVOn f a b) (hab : a ≤ b) : |jointIncrement f a b| ≤ totalVariation f a b := by
  rw [totalVariation_def, ← ENNReal.ofReal_le_iff_le_toReal hf.eTotalVariation_ne_top]
  exact ofReal_abs_jointIncrement_le_eTotalVariation f hab

end TotalVariation

section PrepartitionEquiv

variable {n : ℕ}

/-! ### Equivalence with `BoxIntegral.Prepartition` -/

private def gridBox {N : ℕ} (x : Fin n → Fin (N + 1) → ℝ) (hx : ∀ i, StrictMono (x i))
    (k : Fin n → Fin N) : BoxIntegral.Box (Fin n) :=
  ⟨fun i ↦ x i (k i).castSucc, fun i ↦ x i (k i).succ,
    fun i ↦ hx i (k i).castSucc_lt_succ⟩

private lemma gridBox_injective {N : ℕ} (x : Fin n → Fin (N + 1) → ℝ)
    (hx : ∀ i, StrictMono (x i)) : Function.Injective (gridBox x hx) := by
  intro k₁ k₂ h
  funext i
  have hlo : x i (k₁ i).castSucc = x i (k₂ i).castSucc :=
    congrFun (congrArg BoxIntegral.Box.lower h) i
  exact Fin.castSucc_inj.mp ((hx i).injective hlo)

private lemma gridBox_pairwiseDisjoint {N : ℕ} (x : Fin n → Fin (N + 1) → ℝ)
    (hx : ∀ i, StrictMono (x i)) :
    Pairwise (Disjoint on fun k : Fin n → Fin N ↦ (gridBox x hx k : Set (Fin n → ℝ))) := by
  intro k₁ k₂ hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hle : (k₁ i).succ ≤ (k₂ i).castSucc := by
      change (k₁ i).1 + 1 ≤ (k₂ i).1; exact hlt
    exact (hy₂ i).1.not_ge ((hy₁ i).2.trans ((hx i).monotone hle))
  · have hle : (k₂ i).succ ≤ (k₁ i).castSucc := by
      change (k₂ i).1 + 1 ≤ (k₁ i).1; exact hlt
    exact (hy₁ i).1.not_ge ((hy₂ i).2.trans ((hx i).monotone hle))

private noncomputable def gridPrepartition {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {N : ℕ}
    (x : Fin n → Fin (N + 1) → ℝ) (hx : ∀ i, StrictMono (x i))
    (ha : ∀ i, x i 0 = a i) (hb : ∀ i, x i (Fin.last N) = b i) :
    BoxIntegral.Prepartition ⟨a, b, hab⟩ := by
  classical
  exact
    { boxes := Finset.univ.image (gridBox x hx)
      le_of_mem' := fun J hJ ↦ by
        rcases Finset.mem_image.mp hJ with ⟨k, _, rfl⟩
        refine BoxIntegral.Box.le_iff_bounds.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · dsimp only; rw [← ha i]; exact (hx i).monotone (Fin.zero_le _)
        · dsimp only; rw [← hb i]; exact (hx i).monotone (Fin.le_last _)
      pairwiseDisjoint := by
        intro J₁ h₁ J₂ h₂ hne
        rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
        exact gridBox_pairwiseDisjoint x hx (fun h ↦ hne (congrArg (gridBox x hx) h)) }

private lemma gridPrepartition_isPartition {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {N : ℕ}
    (hN : 0 < N) (x : Fin n → Fin (N + 1) → ℝ) (hx : ∀ i, StrictMono (x i))
    (ha : ∀ i, x i 0 = a i) (hb : ∀ i, x i (Fin.last N) = b i) :
    (gridPrepartition hab x hx ha hb).IsPartition := by
  classical
  intro y hy
  have hcoord : ∀ i : Fin n, ∃ m : Fin N, y i ∈ Ioc (x i m.castSucc) (x i m.succ) := by
    intro i
    let s : Finset (Fin N) := Finset.univ.filter fun m : Fin N ↦ y i ≤ x i m.succ
    have hs_ne : s.Nonempty := by
      refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hlast : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ = Fin.last N :=
        Fin.ext (by simp; omega)
      rw [hlast, hb i]
      exact (hy i).2
    let m := s.min' hs_ne
    refine ⟨m, ?_, (Finset.mem_filter.mp (s.min'_mem hs_ne)).2⟩
    by_cases hm0 : m.1 = 0
    · have hm : m.castSucc = 0 := Fin.ext hm0
      rw [hm, ha i]
      exact (hy i).1
    · let m' : Fin N := ⟨m.1 - 1, by omega⟩
      have hm'_lt : m' < m := by change m.1 - 1 < m.1; omega
      have hm'_not : m' ∉ s := fun hmem ↦ hm'_lt.not_ge (s.min'_le m' hmem)
      have hm'_succ : m'.succ = m.castSucc := Fin.ext (by simp [m']; omega)
      rw [← hm'_succ]
      exact lt_of_not_ge fun hle ↦ hm'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
  choose k hk using hcoord
  refine ⟨gridBox x hx k, ?_, hk⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private lemma sum_gridPrepartition {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {N : ℕ}
    (x : Fin n → Fin (N + 1) → ℝ) (hx : ∀ i, StrictMono (x i))
    (ha : ∀ i, x i 0 = a i) (hb : ∀ i, x i (Fin.last N) = b i)
    (g : BoxIntegral.Box (Fin n) → ℝ≥0∞) :
    ∑ J ∈ (gridPrepartition hab x hx ha hb).boxes, g J =
      ∑ k : Fin n → Fin N, g (gridBox x hx k) := by
  classical
  change ∑ J ∈ Finset.univ.image (gridBox x hx), g J = _
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ gridBox_injective x hx h)]

private lemma exists_grid_of_prepartition {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (π : BoxIntegral.Prepartition ⟨a, b, hab⟩) :
    ∃ (N : ℕ) (_ : 0 < N) (x : Fin n → Fin (N + 1) → ℝ)
      (hx : ∀ i, StrictMono (x i)),
      (∀ i, x i 0 = a i) ∧ (∀ i, x i (Fin.last N) = b i) ∧
      ∀ J ∈ π.boxes, ∀ k : Fin n → Fin N,
        gridBox x hx k ≤ J ∨
          Disjoint (gridBox x hx k : WithBot (BoxIntegral.Box (Fin n))) J := by
  classical
  let S : Fin n → Finset ℝ := fun i ↦
    insert (a i) (insert (b i)
      (π.boxes.image (fun J ↦ J.lower i) ∪ π.boxes.image (fun J ↦ J.upper i)))
  have haS : ∀ i, a i ∈ S i := fun i ↦ Finset.mem_insert_self _ _
  have hbS : ∀ i, b i ∈ S i := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hS_sub : ∀ i, (S i : Set ℝ) ⊆ Icc (a i) (b i) := by
    intro i z hz
    simp only [S, Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with rfl | rfl | ⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩
    · exact ⟨le_rfl, (hab i).le⟩
    · exact ⟨(hab i).le, le_rfl⟩
    · have hle := BoxIntegral.Box.le_iff_bounds.mp (π.le_of_mem hJ)
      exact ⟨hle.1 i, (J.lower_lt_upper i).le.trans (hle.2 i)⟩
    · have hle := BoxIntegral.Box.le_iff_bounds.mp (π.le_of_mem hJ)
      exact ⟨(hle.1 i).trans (J.lower_lt_upper i).le, hle.2 i⟩
  let N : ℕ := max 1 (Finset.univ.sup fun i ↦ (S i).card - 1)
  have hN : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hcard_le : ∀ i, (S i).card ≤ N + 1 := by
    intro i
    have hsup : (S i).card - 1 ≤ N :=
      le_trans (Finset.le_sup (f := fun j ↦ (S j).card - 1) (Finset.mem_univ i)) (le_max_right _ _)
    omega
  have hpad : ∀ i : Fin n, ∃ T : Finset ℝ,
      (T : Set ℝ) ⊆ Ioo (a i) (b i) \ (S i : Set ℝ) ∧ T.card = N + 1 - (S i).card :=
    fun i ↦ ((Set.Ioo_infinite (hab i)).sdiff (S i).finite_toSet).exists_subset_card_eq _
  choose T hT_sub hT_card using hpad
  let S' : Fin n → Finset ℝ := fun i ↦ S i ∪ T i
  have hS'_card : ∀ i, (S' i).card = N + 1 := by
    intro i
    have hdisj : Disjoint (S i) (T i) := Finset.disjoint_left.mpr fun z hzS hzT ↦
      (hT_sub i hzT).2 hzS
    have hci := hcard_le i
    rw [Finset.card_union_of_disjoint hdisj, hT_card i]
    omega
  have hS'_sub : ∀ i, (S' i : Set ℝ) ⊆ Icc (a i) (b i) := by
    intro i z hz
    rcases Finset.mem_union.mp hz with hzS | hzT
    · exact hS_sub i hzS
    · exact Ioo_subset_Icc_self (hT_sub i hzT).1
  let x : Fin n → Fin (N + 1) → ℝ := fun i ↦ (S' i).orderEmbOfFin (hS'_card i)
  have hx : ∀ i, StrictMono (x i) := fun i ↦ (S' i).orderEmbOfFin (hS'_card i) |>.strictMono
  have ha_eq : ∀ i, x i 0 = a i := by
    intro i
    have h0_mem : x i 0 ∈ S' i := (S' i).orderEmbOfFin_mem (hS'_card i) 0
    have h0_ge : a i ≤ x i 0 := (hS'_sub i h0_mem).1
    have ha_mem : a i ∈ Set.range (x i) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_union_left _ (haS i)
    rcases ha_mem with ⟨m, hm⟩
    have h0_le : x i 0 ≤ a i := hm ▸ (hx i).monotone (Fin.zero_le m)
    exact le_antisymm h0_le h0_ge
  have hb_eq : ∀ i, x i (Fin.last N) = b i := by
    intro i
    have hl_mem : x i (Fin.last N) ∈ S' i := (S' i).orderEmbOfFin_mem (hS'_card i) (Fin.last N)
    have hl_le : x i (Fin.last N) ≤ b i := (hS'_sub i hl_mem).2
    have hb_mem : b i ∈ Set.range (x i) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_union_left _ (hbS i)
    rcases hb_mem with ⟨m, hm⟩
    have hl_ge : b i ≤ x i (Fin.last N) := hm ▸ (hx i).monotone (Fin.le_last m)
    exact le_antisymm hl_le hl_ge
  refine ⟨N, hN, x, hx, ha_eq, hb_eq, fun J hJ k ↦ ?_⟩
  by_cases hle : gridBox x hx k ≤ J
  · exact Or.inl hle
  · right
    rw [BoxIntegral.Box.disjoint_coe, Set.disjoint_left]
    intro y hyK hyJ
    apply hle
    rw [BoxIntegral.Box.le_iff_bounds]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hlow : J.lower i ∈ Set.range (x i) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hJ))))
      rcases hlow with ⟨p, hp⟩
      rw [← hp]
      refine (hx i).monotone ?_
      by_contra! hp_gt
      have hsucc : (k i).succ ≤ p := by
        change (k i).1 + 1 ≤ p.1; exact hp_gt
      have h1 : y i ≤ x i (k i).succ := (hyK i).2
      have h2 : x i p < y i := hp ▸ (hyJ i).1
      exact h2.not_ge (h1.trans ((hx i).monotone hsucc))
    · have hupp : J.upper i ∈ Set.range (x i) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ))))
      rcases hupp with ⟨q, hq⟩
      rw [← hq]
      refine (hx i).monotone ?_
      by_contra! hq_lt
      have hcast : q ≤ (k i).castSucc := by
        change q.1 ≤ (k i).1; exact Nat.lt_succ_iff.mp hq_lt
      have h1 : x i (k i).castSucc < y i := (hyK i).1
      have h2 : y i ≤ x i q := hq ▸ (hyJ i).2
      exact h1.not_ge (h2.trans ((hx i).monotone hcast))

/-- When `∀ i, a i < b i`, `eTotalVariation f a b` equals the supremum over all
`BoxIntegral.Prepartition`s of `⟨a, b, hab⟩`. -/
theorem eTotalVariation_eq_iSup_prepartition (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) :
    eTotalVariation f a b =
      ⨆ (π : BoxIntegral.Prepartition ⟨a, b, hab⟩),
        ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper| := by
  classical
  refine le_antisymm ?_ ?_
  · rw [eTotalVariation_def]
    refine iSup₂_le fun N hN ↦ iSup_le fun x ↦ iSup_le fun hx ↦
      iSup_le fun ha ↦ iSup_le fun hb ↦ ?_
    refine le_iSup_of_le (gridPrepartition hab x hx ha hb) ?_
    rw [sum_gridPrepartition]
    rfl
  · refine iSup_le fun π ↦ ?_
    obtain ⟨N, hN, x, hx, ha, hb, hsplit⟩ := exists_grid_of_prepartition hab π
    let πg := gridPrepartition hab x hx ha hb
    have hpart := gridPrepartition_isPartition hab hN x hx ha hb
    have hsub_boxes : ∀ J ∈ π.boxes,
        ∀ K ∈ (πg.restrict J).boxes, K ∈ πg.boxes ∧ K ≤ J := by
      intro J hJ K hK
      rw [BoxIntegral.Prepartition.mem_boxes, BoxIntegral.Prepartition.mem_restrict] at hK
      rcases hK with ⟨K', hK', hK_eq⟩
      rcases Finset.mem_image.mp hK' with ⟨k, _, rfl⟩
      rcases hsplit J hJ k with hle | hdisj
      · have hinf : (J : WithBot (BoxIntegral.Box (Fin n))) ⊓ gridBox x hx k =
            gridBox x hx k := inf_of_le_right (WithBot.coe_le_coe.mpr hle)
        rw [hinf, WithBot.coe_inj] at hK_eq
        subst hK_eq
        exact ⟨hK', hle⟩
      · exfalso
        rw [hdisj.symm.eq_bot] at hK_eq
        exact WithBot.coe_ne_bot hK_eq
    have hsub_boxes_all : ∀ J ∈ π.boxes, (πg.restrict J).boxes ⊆ πg.boxes :=
      fun J hJ K hK ↦ (hsub_boxes J hJ K hK).1
    have hle_boxes : ∀ J ∈ π.boxes, ∀ K ∈ (πg.restrict J).boxes, K ≤ J :=
      fun J hJ K hK ↦ (hsub_boxes J hJ K hK).2
    have hdisj_boxes : (π.boxes : Set (BoxIntegral.Box (Fin n))).PairwiseDisjoint
        fun J ↦ (πg.restrict J).boxes := by
      intro J₁ h₁ J₂ h₂ hne
      refine Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ ?_
      have hle₁ := hle_boxes J₁ h₁ K hK₁
      have hle₂ := hle_boxes J₂ h₂ K hK₂
      exact (π.disjoint_coe_of_mem h₁ h₂ hne).le_bot ⟨hle₁ K.upper_mem, hle₂ K.upper_mem⟩
    have hcell : ∀ J ∈ π.boxes,
        ENNReal.ofReal |jointIncrement f J.lower J.upper| ≤
          ∑ K ∈ (πg.restrict J).boxes, ENNReal.ofReal |jointIncrement f K.lower K.upper| := by
      intro J hJ
      have hJ_part := hpart.restrict (π.le_of_mem hJ)
      rw [← sum_jointIncrement_partition f hJ_part]
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans_eq ?_
      exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    calc
      ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|
          ≤ ∑ J ∈ π.boxes, ∑ K ∈ (πg.restrict J).boxes,
              ENNReal.ofReal |jointIncrement f K.lower K.upper| :=
          Finset.sum_le_sum hcell
      _ = ∑ K ∈ π.boxes.biUnion (fun J ↦ (πg.restrict J).boxes),
            ENNReal.ofReal |jointIncrement f K.lower K.upper| :=
          (Finset.sum_biUnion hdisj_boxes).symm
      _ ≤ ∑ K ∈ πg.boxes, ENNReal.ofReal |jointIncrement f K.lower K.upper| :=
          Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr hsub_boxes_all)
      _ = ∑ k : Fin n → Fin N,
            ENNReal.ofReal |jointIncrement f (fun i ↦ x i (k i).castSucc)
              (fun i ↦ x i (k i).succ)| := by
          rw [sum_gridPrepartition]; rfl
      _ ≤ eTotalVariation f a b := by
          rw [eTotalVariation_def]
          exact le_iSup₂_of_le N hN <| le_iSup_of_le x <| le_iSup_of_le hx <|
            le_iSup_of_le ha <| le_iSup_of_le hb le_rfl

/-- When `∀ i, a i < b i`, `eTotalVariation f a b` equals the supremum over all partitions
(`π.IsPartition`) of `⟨a, b, hab⟩`. -/
theorem eTotalVariation_eq_iSup_partition (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) :
    eTotalVariation f a b =
      ⨆ (π : BoxIntegral.Prepartition ⟨a, b, hab⟩) (_ : π.IsPartition),
        ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper| := by
  refine le_antisymm ?_ ?_
  · rw [eTotalVariation_def]
    refine iSup₂_le fun N hN ↦ iSup_le fun x ↦ iSup_le fun hx ↦
      iSup_le fun ha ↦ iSup_le fun hb ↦ ?_
    refine le_iSup₂_of_le (gridPrepartition hab x hx ha hb)
      (gridPrepartition_isPartition hab hN x hx ha hb) ?_
    rw [sum_gridPrepartition]
    rfl
  · rw [eTotalVariation_eq_iSup_prepartition f hab]
    exact iSup₂_le fun π _ ↦
      le_iSup (fun π : BoxIntegral.Prepartition ⟨a, b, hab⟩ ↦
        ∑ J ∈ π.boxes, ENNReal.ofReal |jointIncrement f J.lower J.upper|) π

end PrepartitionEquiv

end Papers.arxiv_2505_01300
