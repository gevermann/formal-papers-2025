module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.Order.BooleanAlgebra.Probability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Subfield Half-Open Interval Boolean Algebras on `(0, 1]`

For any subfield `K : Subfield ℝ`, this module constructs the Boolean subalgebra
`intervalSubalgebra K` of `Set (Set.Ioc (0 : ℝ) 1)` consisting of finite unions of left-open
right-closed subintervals `(a, b] ⊆ (0, 1]` with endpoints `a, b ∈ K`, restricts Lebesgue measure on
`(0, 1]` to a strictly positive finitely additive probability measure `intervalProb K`, and
establishes its structural and measure-theoretic properties:

1. **Restricted Lebesgue probability space on `(0, 1]`**: pullback measure `unitIocMeasure` on
   `Set.Ioc (0 : ℝ) 1`, its `MeasureTheory.IsProbabilityMeasure` instance, elementary left-open
   right-closed subintervals `halfOpenIoc`, and exact set-algebraic and Lebesgue measure formulas.
2. **Subfield interval Boolean subalgebra (`intervalSubalgebra`)**: closure under complements,
   finite unions, and finite intersections via sorted endpoint partitions, the pairwise-disjoint
   elementary interval normal form `mem_intervalSubalgebra_iff_disjoint_union`, the elementary
   interval constructor `intervalElem`, and measurability of all algebra elements.
3. **Lebesgue probability measure restriction (`intervalProb`)**: evaluation on elementary
   intervals `b - a`, subfield-valuedness `intervalProb K x ∈ K`, strict positivity
   `(intervalProb K).IsStrictlyPositive`, the `K`-Darboux divisibility theorem
   `exists_le_and_intervalProb_eq`, and order-theoretic atomlessness
   `isAtomless_intervalSubalgebra`.

## Main declarations

- `Papers.arxiv_2501_14567.unitIocMeasure`,
  `Papers.arxiv_2501_14567.instIsProbabilityMeasureUnitIocMeasure`,
  `Papers.arxiv_2501_14567.halfOpenIoc`,
  `Papers.arxiv_2501_14567.unitIocMeasure_real_halfOpenIoc`
- `Papers.arxiv_2501_14567.intervalSubalgebra`,
  `Papers.arxiv_2501_14567.mem_intervalSubalgebra_iff_disjoint_union`,
  `Papers.arxiv_2501_14567.intervalElem`,
  `Papers.arxiv_2501_14567.measurableSet_of_mem_intervalSubalgebra`
- `Papers.arxiv_2501_14567.intervalProb`,
  `Papers.arxiv_2501_14567.intervalProb_intervalElem`,
  `Papers.arxiv_2501_14567.intervalProb_mem_subfield`,
  `Papers.arxiv_2501_14567.intervalProb_isStrictlyPositive`,
  `Papers.arxiv_2501_14567.exists_le_and_intervalProb_eq`,
  `Papers.arxiv_2501_14567.isAtomless_intervalSubalgebra`,
  `Papers.arxiv_2501_14567.instIsAtomlessIntervalSubalgebra`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Section 3):
  - Half-open interval Boolean algebra and restricted Lebesgue measure (Proposition 3.5, lines
    219–224): `unitIocMeasure`, `halfOpenIoc`, `intervalSubalgebra`,
    `mem_intervalSubalgebra_iff_disjoint_union`, `intervalElem`, `intervalProb`,
    `intervalProb_mem_subfield`, `intervalProb_isStrictlyPositive`,
    `exists_le_and_intervalProb_eq`, `isAtomless_intervalSubalgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra

/-! ### Lebesgue probability space and half-open subintervals on `(0, 1]` -/

/-- Lebesgue probability measure on the half-open unit interval `Set.Ioc (0 : ℝ) 1`, defined as
the pullback of `MeasureTheory.volume` along `Subtype.val`. -/
@[nolint defsWithUnderscore]
noncomputable def unitIocMeasure : MeasureTheory.Measure (Set.Ioc (0 : ℝ) 1) :=
  MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume

lemma unitIocMeasure_def :
    unitIocMeasure = MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume := by
  delta unitIocMeasure; rfl

/-- Restricted Lebesgue measure on `Set.Ioc (0 : ℝ) 1` is a countably additive probability measure
of total mass `1`. -/
instance instIsProbabilityMeasureUnitIocMeasure :
    MeasureTheory.IsProbabilityMeasure unitIocMeasure where
  measure_univ := by
    rw [unitIocMeasure_def,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply,
      Set.image_univ, Subtype.range_coe, Real.volume_Ioc]
    norm_num

/-- Left-open right-closed subinterval `{x ∈ (0, 1] | a < x ≤ b}` of `Set.Ioc (0 : ℝ) 1`. -/
@[nolint defsWithUnderscore]
def halfOpenIoc (a b : ℝ) : Set (Set.Ioc (0 : ℝ) 1) :=
  {x | a < (x : ℝ) ∧ (x : ℝ) ≤ b}

lemma halfOpenIoc_def (a b : ℝ) :
    halfOpenIoc a b = {x : Set.Ioc (0 : ℝ) 1 | a < (x : ℝ) ∧ (x : ℝ) ≤ b} := by
  delta halfOpenIoc; rfl

@[simp, grind =]
lemma mem_halfOpenIoc_iff {a b : ℝ} {x : Set.Ioc (0 : ℝ) 1} :
    x ∈ halfOpenIoc a b ↔ a < (x : ℝ) ∧ (x : ℝ) ≤ b := Iff.rfl

/-- When `b ≤ a`, the half-open subinterval `halfOpenIoc a b` is empty. -/
lemma halfOpenIoc_eq_empty_of_le {a b : ℝ} (hab : b ≤ a) : halfOpenIoc a b = ∅ := by
  ext x
  simp only [mem_halfOpenIoc_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hax hxb
  linarith

@[simp]
lemma halfOpenIoc_self (a : ℝ) : halfOpenIoc a a = ∅ :=
  halfOpenIoc_eq_empty_of_le le_rfl

@[simp]
lemma halfOpenIoc_zero_one : halfOpenIoc 0 1 = Set.univ := by
  ext x
  simp [x.2.1, x.2.2]

/-- Intersection of two half-open subintervals in `(0, 1]` is again a half-open subinterval with
endpoints `max a₁ a₂` and `min b₁ b₂`. -/
lemma halfOpenIoc_inter_halfOpenIoc (a₁ b₁ a₂ b₂ : ℝ) :
    halfOpenIoc a₁ b₁ ∩ halfOpenIoc a₂ b₂ = halfOpenIoc (max a₁ a₂) (min b₁ b₂) := by
  ext x
  simp only [Set.mem_inter_iff, mem_halfOpenIoc_iff, max_lt_iff, le_min_iff]
  tauto

/-- Complement of `halfOpenIoc a b` inside `(0, 1]` decomposes as
`halfOpenIoc 0 a ∪ halfOpenIoc b 1`. -/
lemma compl_halfOpenIoc (a b : ℝ) :
    (halfOpenIoc a b)ᶜ = halfOpenIoc 0 a ∪ halfOpenIoc b 1 := by
  ext x
  simp only [Set.mem_compl_iff, mem_halfOpenIoc_iff, Set.mem_union, x.2.1, x.2.2, true_and,
    and_true]
  constructor
  · intro h
    rcases le_or_gt (x : ℝ) a with hxa | hax
    · exact Or.inl hxa
    · exact Or.inr (lt_of_not_ge fun hxb ↦ h ⟨hax, hxb⟩)
  · rintro (hxa | hbx) ⟨hax, hxb⟩ <;> linarith

/-- Two half-open subintervals `halfOpenIoc a₁ b₁` and `halfOpenIoc a₂ b₂` are disjoint whenever
`b₁ ≤ a₂`. -/
lemma disjoint_halfOpenIoc_of_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (halfOpenIoc a₁ b₁) (halfOpenIoc a₂ b₂) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨_, hxb₁⟩, ⟨ha₂x, _⟩⟩
  linarith

/-- Adjacent half-open subintervals `halfOpenIoc a b` and `halfOpenIoc b c` with `a ≤ b ≤ c` join
to `halfOpenIoc a c`. -/
lemma halfOpenIoc_union_halfOpenIoc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    halfOpenIoc a b ∪ halfOpenIoc b c = halfOpenIoc a c := by
  ext x
  simp only [Set.mem_union, mem_halfOpenIoc_iff]
  constructor
  · rintro (⟨hax, hxb⟩ | ⟨hbx, hxc⟩)
    · exact ⟨hax, hxb.trans hbc⟩
    · exact ⟨hab.trans_lt hbx, hxc⟩
  · rintro ⟨hax, hxc⟩
    rcases le_or_gt (x : ℝ) b with hxb | hbx
    · exact Or.inl ⟨hax, hxb⟩
    · exact Or.inr ⟨hbx, hxc⟩

/-- Every subinterval `halfOpenIoc a b` is a measurable subset of `Set.Ioc (0 : ℝ) 1`. -/
lemma measurableSet_halfOpenIoc (a b : ℝ) : MeasurableSet (halfOpenIoc a b) := by
  change MeasurableSet (Subtype.val ⁻¹' Set.Ioc a b)
  exact measurable_subtype_coe measurableSet_Ioc

/-- Real-valued Lebesgue probability of `halfOpenIoc a b` equals `b - a` whenever
`0 ≤ a ≤ b ≤ 1`. -/
lemma unitIocMeasure_real_halfOpenIoc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIocMeasure.real (halfOpenIoc a b) = b - a := by
  have himg : Subtype.val '' halfOpenIoc a b = Set.Ioc a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · rintro ⟨hay, hyb⟩
      exact ⟨⟨y, ha.trans_lt hay, hyb.trans hb⟩, ⟨hay, hyb⟩, rfl⟩
  rw [MeasureTheory.measureReal_def, unitIocMeasure_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply, himg,
    ← MeasureTheory.measureReal_def, Real.volume_real_Ioc_of_le hab]

/-! ### Sorted endpoint partitions and subfield interval Boolean subalgebras -/

section GridHelpers

private lemma halfOpenIoc_eq_biUnion_cells {n : ℕ} (e : Fin (n + 1) ↪o ℝ) :
    ∀ (k : ℕ) (hk : k < n + 1) (j : Fin (n + 1)), j.1 ≤ k →
      (⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 + 1 ≤ k),
        halfOpenIoc (e i.castSucc) (e i.succ)) = halfOpenIoc (e j) (e ⟨k, hk⟩)
  | 0, hk, j, hjk => by
    have hj0 : j = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hjk)
    subst hj0
    simp
  | k + 1, hk, j, hjk => by
    rcases eq_or_lt_of_le hjk with hjeq | hjlt
    · have hj : j = ⟨k + 1, hk⟩ := Fin.ext hjeq
      subst hj
      have hempty : Finset.univ.filter (fun i : Fin n ↦ k + 1 ≤ i.1 ∧ i.1 + 1 ≤ k + 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hempty]
      simp
    · have hjk' : j.1 ≤ k := Nat.le_of_lt_succ hjlt
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have hkn : k < n := Nat.lt_of_succ_lt_succ hk
      let ik : Fin n := ⟨k, hkn⟩
      have hfilt :
          Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 + 1 ≤ k + 1) =
            insert ik (Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 + 1 ≤ k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          ik]
        omega
      rw [hfilt, Finset.set_biUnion_insert, halfOpenIoc_eq_biUnion_cells e k hk' j hjk',
        Set.union_comm]
      have hcast : ik.castSucc = ⟨k, hk'⟩ := rfl
      have hsucc : ik.succ = ⟨k + 1, hk⟩ := rfl
      rw [hcast, hsucc]
      exact halfOpenIoc_union_halfOpenIoc (e.monotone hjk')
        (e.monotone (Nat.le_succ k : (⟨k, hk'⟩ : Fin (n + 1)) ≤ ⟨k + 1, hk⟩))

private lemma exists_cell_partition {K : Subfield ℝ} {s : Set (Set.Ioc (0 : ℝ) 1)}
    (hs : ∃ F : Finset (ℝ × ℝ),
      (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      s = ⋃ p ∈ F, halfOpenIoc p.1 p.2) :
    ∃ (n : ℕ) (e : Fin (n + 1) ↪o ℝ) (I : Finset (Fin n)),
      e 0 = 0 ∧ e (Fin.last n) = 1 ∧ (∀ j, e j ∈ K ∧ 0 ≤ e j ∧ e j ≤ 1) ∧
      s = ⋃ i ∈ I, halfOpenIoc (e i.castSucc) (e i.succ) := by
  classical
  obtain ⟨F, hF, rfl⟩ := hs
  let P : Finset ℝ := {0, 1} ∪ F.image Prod.fst ∪ F.image Prod.snd
  have h0P : (0 : ℝ) ∈ P := by simp [P]
  have h1P : (1 : ℝ) ∈ P := by simp [P]
  have hPK : ∀ x ∈ P, x ∈ K ∧ 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Prod.exists] at hx
    rcases hx with ((rfl | rfl) | ⟨a, b, hab, rfl⟩) | ⟨a, b, hab, rfl⟩
    · exact ⟨zero_mem K, le_rfl, zero_le_one⟩
    · exact ⟨one_mem K, zero_le_one, le_rfl⟩
    · obtain ⟨haK, _, ha0, hab', hb1⟩ := hF (a, b) hab
      exact ⟨haK, ha0, hab'.trans hb1⟩
    · obtain ⟨_, hbK, ha0, hab', hb1⟩ := hF (a, b) hab
      exact ⟨hbK, ha0.trans hab', hb1⟩
  have hcard2 : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (by norm_num : ({0, 1} : Finset ℝ).card = 2) ▸ Finset.card_le_card hsub
  let n : ℕ := P.card - 1
  have hn : P.card = n + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ P.card)).symm
  let e : Fin (n + 1) ↪o ℝ := P.orderEmbOfFin hn
  have he0 : e 0 = 0 := by
    change P.orderEmbOfFin hn ⟨0, Nat.succ_pos n⟩ = 0
    rw [Finset.orderEmbOfFin_zero hn (Nat.succ_pos n)]
    exact le_antisymm (Finset.min'_le P 0 h0P)
      (Finset.le_min' P _ 0 fun x hx ↦ (hPK x hx).2.1)
  have helast : e (Fin.last n) = 1 := by
    change P.orderEmbOfFin hn ⟨n + 1 - 1, _⟩ = 1
    rw [Finset.orderEmbOfFin_last hn (Nat.succ_pos n)]
    exact le_antisymm (Finset.max'_le P _ 1 fun x hx ↦ (hPK x hx).2.2)
      (Finset.le_max' P 1 h1P)
  have heK : ∀ j : Fin (n + 1), e j ∈ K ∧ 0 ≤ e j ∧ e j ≤ 1 :=
    fun j ↦ hPK (e j) (Finset.orderEmbOfFin_mem P hn j)
  have hmem_range : ∀ x ∈ P, ∃ j : Fin (n + 1), e j = x := by
    intro x hx
    have hx' : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin P hn]
      exact hx
    exact hx'
  have hp_cell : ∀ p : F, ∃ J : Finset (Fin n),
      halfOpenIoc p.1.1 p.1.2 = ⋃ i ∈ J, halfOpenIoc (e i.castSucc) (e i.succ) := by
    intro p
    have hp1P : p.1.1 ∈ P := by
      simp only [P, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)
    have hp2P : p.1.2 ∈ P := by
      simp only [P, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨p.1, p.2, rfl⟩
    obtain ⟨j, hj⟩ := hmem_range p.1.1 hp1P
    obtain ⟨k, hk⟩ := hmem_range p.1.2 hp2P
    have hjk : j ≤ k := e.le_iff_le.mp (by rw [hj, hk]; exact (hF p.1 p.2).2.2.2.1)
    refine ⟨Finset.univ.filter (fun i : Fin n ↦ j.1 ≤ i.1 ∧ i.1 + 1 ≤ k.1), ?_⟩
    rw [← hj, ← hk]
    exact (halfOpenIoc_eq_biUnion_cells e k.1 k.2 j hjk).symm
  choose J hJ using hp_cell
  refine ⟨n, e, F.attach.biUnion J, he0, helast, heK, ?_⟩
  rw [Finset.set_biUnion_biUnion]
  have hatt :
      (⋃ p ∈ F, halfOpenIoc p.1 p.2) = ⋃ q ∈ F.attach, halfOpenIoc q.1.1 q.1.2 := by
    ext x
    simp
  rw [hatt]
  exact Set.iUnion₂_congr fun q _ ↦ hJ q

private lemma cells_pairwiseDisjoint {n : ℕ} (e : Fin (n + 1) ↪o ℝ) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (fun i ↦ halfOpenIoc (e i.castSucc) (e i.succ)) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_halfOpenIoc_of_le (e.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
  · exact (disjoint_halfOpenIoc_of_le (e.monotone (Fin.succ_le_castSucc_iff.mpr hgt))).symm

private lemma iUnion_cells_eq_univ {n : ℕ} (e : Fin (n + 1) ↪o ℝ)
    (he0 : e 0 = 0) (helast : e (Fin.last n) = 1) :
    (⋃ i : Fin n, halfOpenIoc (e i.castSucc) (e i.succ)) = Set.univ := by
  have h := halfOpenIoc_eq_biUnion_cells e n (Nat.lt_succ_self n) 0 (Nat.zero_le n)
  have hfilt :
      Finset.univ.filter (fun i : Fin n ↦ (0 : Fin (n + 1)).1 ≤ i.1 ∧ i.1 + 1 ≤ n) =
        Finset.univ := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun _ ↦ Finset.mem_univ i, fun hi ↦ ⟨hi, Nat.zero_le i.1, Nat.succ_le_of_lt i.2⟩⟩
  rw [hfilt] at h
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [he0, hlast, helast, halfOpenIoc_zero_one] at h
  simpa using h

private lemma isIntervalUnion_compl {K : Subfield ℝ} {s : Set (Set.Ioc (0 : ℝ) 1)}
    (hs : ∃ F : Finset (ℝ × ℝ),
      (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      s = ⋃ p ∈ F, halfOpenIoc p.1 p.2) :
    ∃ F : Finset (ℝ × ℝ),
      (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      sᶜ = ⋃ p ∈ F, halfOpenIoc p.1 p.2 := by
  classical
  obtain ⟨n, e, I, he0, helast, heK, rfl⟩ := exists_cell_partition hs
  have hdisj := cells_pairwiseDisjoint e
  have huniv := iUnion_cells_eq_univ e he0 helast
  have hcompl :
      (⋃ i ∈ I, halfOpenIoc (e i.castSucc) (e i.succ))ᶜ =
        ⋃ i ∈ Iᶜ, halfOpenIoc (e i.castSucc) (e i.succ) := by
    ext x
    have hxuniv : x ∈ ⋃ i : Fin n, halfOpenIoc (e i.castSucc) (e i.succ) :=
      huniv.symm ▸ Set.mem_univ x
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hxuniv
    have huniq : ∀ i : Fin n, x ∈ halfOpenIoc (e i.castSucc) (e i.succ) ↔ i = i₀ := by
      intro i
      refine ⟨fun hi ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hi₀⟩
      exact Set.disjoint_left.mp (hdisj trivial trivial hne) hi hi₀
    simp [huniq]
  rw [hcompl]
  refine ⟨Iᶜ.image (fun i : Fin n ↦ (e i.castSucc, e i.succ)), ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(heK i.castSucc).1, (heK i.succ).1, (heK i.castSucc).2.1,
      (e.strictMono (Fin.castSucc_lt_succ (i := i))).le, (heK i.succ).2.2⟩
  · rw [Finset.set_biUnion_finset_image]

end GridHelpers

/-- The Boolean subalgebra of `Set (Set.Ioc (0 : ℝ) 1)` generated by left-open right-closed
subintervals `(a, b] ⊆ (0, 1]` with endpoints `a, b ∈ K` for a subfield `K : Subfield ℝ`. -/
@[nolint defsWithUnderscore]
def intervalSubalgebra (K : Subfield ℝ) : BooleanSubalgebra (Set (Set.Ioc (0 : ℝ) 1)) where
  carrier := {s | ∃ F : Finset (ℝ × ℝ),
    (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
    s = ⋃ p ∈ F, halfOpenIoc p.1 p.2}
  supClosed' := by
    classical
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    refine ⟨F₁ ∪ F₂, fun p hp ↦ ?_, by rw [Finset.set_biUnion_union]⟩
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact hF₁ p hp₁
    · exact hF₂ p hp₂
  infClosed' := by
    rintro s₁ hs₁ s₂ hs₂
    rw [← compl_compl (s₁ ∩ s₂), Set.compl_inter]
    obtain ⟨F₁, hF₁, hU₁⟩ := isIntervalUnion_compl hs₁
    obtain ⟨F₂, hF₂, hU₂⟩ := isIntervalUnion_compl hs₂
    classical
    refine isIntervalUnion_compl ⟨F₁ ∪ F₂, fun p hp ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hF₁ p hp₁
      · exact hF₂ p hp₂
    · rw [hU₁, hU₂, Finset.set_biUnion_union]
  compl_mem' := by
    intro _ hs
    exact isIntervalUnion_compl hs
  bot_mem' := ⟨∅, by simp, by simp⟩

lemma intervalSubalgebra_def (K : Subfield ℝ) :
    (intervalSubalgebra K : Set (Set (Set.Ioc (0 : ℝ) 1))) =
      {s | ∃ F : Finset (ℝ × ℝ),
        (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
        s = ⋃ p ∈ F, halfOpenIoc p.1 p.2} := by
  delta intervalSubalgebra; rfl

lemma mem_intervalSubalgebra_iff {K : Subfield ℝ} {s : Set (Set.Ioc (0 : ℝ) 1)} :
    s ∈ intervalSubalgebra K ↔
      ∃ F : Finset (ℝ × ℝ),
        (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
        s = ⋃ p ∈ F, halfOpenIoc p.1 p.2 := Iff.rfl

/-- Pairwise-disjoint interval normal form: a subset `s ⊆ (0, 1]` belongs to
`intervalSubalgebra K` if and only if `s` is a finite union of pairwise disjoint nontrivial
subintervals `halfOpenIoc a b` with `a, b ∈ K` and `0 ≤ a < b ≤ 1`. -/
theorem mem_intervalSubalgebra_iff_disjoint_union {K : Subfield ℝ}
    {s : Set (Set.Ioc (0 : ℝ) 1)} :
    s ∈ intervalSubalgebra K ↔
      ∃ F : Finset (ℝ × ℝ),
        (∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
        (F : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ halfOpenIoc p.1 p.2) ∧
        (⋃ p ∈ F, halfOpenIoc p.1 p.2) = s := by
  classical
  refine ⟨fun hs ↦ ?_,
    fun ⟨F, hF, _, hs⟩ ↦ mem_intervalSubalgebra_iff.mpr ⟨F, fun p hp ↦ ?_, hs.symm⟩⟩
  · obtain ⟨n, e, I, _, _, heK, rfl⟩ := exists_cell_partition (mem_intervalSubalgebra_iff.mp hs)
    let g : Fin n → ℝ × ℝ := fun i ↦ (e i.castSucc, e i.succ)
    refine ⟨I.image g, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(heK i.castSucc).1, (heK i.succ).1, (heK i.castSucc).2.1,
        e.strictMono (Fin.castSucc_lt_succ (i := i)), (heK i.succ).2.2⟩
    · intro p₁ hp₁ p₂ hp₂ hpne
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      exact cells_pairwiseDisjoint e trivial trivial (fun h ↦ hpne (congrArg g h))
    · rw [Finset.set_biUnion_finset_image]
  · obtain ⟨hp1K, hp2K, hp0, hplt, hp1⟩ := hF p hp
    exact ⟨hp1K, hp2K, hp0, hplt.le, hp1⟩

/-- Every subset belonging to `intervalSubalgebra K` is measurable in `Set.Ioc (0 : ℝ) 1`. -/
lemma measurableSet_of_mem_intervalSubalgebra {K : Subfield ℝ} {s : Set (Set.Ioc (0 : ℝ) 1)}
    (hs : s ∈ intervalSubalgebra K) : MeasurableSet s := by
  obtain ⟨F, _, rfl⟩ := mem_intervalSubalgebra_iff.mp hs
  exact F.measurableSet_biUnion fun p _ ↦ measurableSet_halfOpenIoc p.1 p.2

/-- Elementary left-open right-closed subinterval `(a, b]` viewed as an element of
`intervalSubalgebra K` when `a, b ∈ K` and `0 ≤ a ≤ b ≤ 1`. -/
@[nolint defsWithUnderscore]
def intervalElem (K : Subfield ℝ) (a b : ℝ) (haK : a ∈ K) (hbK : b ∈ K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : intervalSubalgebra K :=
  ⟨halfOpenIoc a b,
    mem_intervalSubalgebra_iff.mpr ⟨{(a, b)}, by simp [haK, hbK, ha, hab, hb], by simp⟩⟩

lemma intervalElem_def (K : Subfield ℝ) (a b : ℝ) (haK : a ∈ K) (hbK : b ∈ K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    intervalElem K a b haK hbK ha hab hb =
      ⟨halfOpenIoc a b,
        mem_intervalSubalgebra_iff.mpr ⟨{(a, b)}, by simp [haK, hbK, ha, hab, hb], by simp⟩⟩ := by
  delta intervalElem; rfl

@[simp, grind =]
lemma coe_intervalElem (K : Subfield ℝ) (a b : ℝ) (haK : a ∈ K) (hbK : b ∈ K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((intervalElem K a b haK hbK ha hab hb : intervalSubalgebra K) : Set (Set.Ioc (0 : ℝ) 1)) =
      halfOpenIoc a b := by
  delta intervalElem; rfl

@[simp]
lemma intervalElem_self (K : Subfield ℝ) (a : ℝ) (haK₁ haK₂ : a ∈ K)
    (ha : 0 ≤ a) (hab : a ≤ a) (hb : a ≤ 1) :
    intervalElem K a a haK₁ haK₂ ha hab hb = ⊥ := by
  ext x
  simp

@[simp]
lemma intervalElem_zero_one (K : Subfield ℝ) (h0K : (0 : ℝ) ∈ K) (h1K : (1 : ℝ) ∈ K)
    (h0 : (0 : ℝ) ≤ 0) (h01 : (0 : ℝ) ≤ 1) (h1 : (1 : ℝ) ≤ 1) :
    intervalElem K 0 1 h0K h1K h0 h01 h1 = ⊤ := by
  ext x
  simp

/-- Inclusion of nested elementary intervals in `intervalSubalgebra K` when `a₂ ≤ a₁` and
`b₁ ≤ b₂`. -/
lemma intervalElem_le_intervalElem (K : Subfield ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁K : a₁ ∈ K) (hb₁K : b₁ ∈ K) (ha₂K : a₂ ∈ K) (hb₂K : b₂ ∈ K)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1)
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    intervalElem K a₁ b₁ ha₁K hb₁K ha₁ hab₁ hb₁ ≤
      intervalElem K a₂ b₂ ha₂K hb₂K ha₂ hab₂ hb₂ := by
  intro x hx
  simp only [coe_intervalElem, mem_halfOpenIoc_iff] at hx ⊢
  exact ⟨ha.trans_lt hx.1, hx.2.trans hb⟩

/-- Meet of two overlapping elementary intervals in `intervalSubalgebra K` when
`max a₁ a₂ ≤ min b₁ b₂`. -/
lemma intervalElem_inf_intervalElem (K : Subfield ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁K : a₁ ∈ K) (hb₁K : b₁ ∈ K) (ha₂K : a₂ ∈ K) (hb₂K : b₂ ∈ K)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1)
    (h : max a₁ a₂ ≤ min b₁ b₂) :
    intervalElem K a₁ b₁ ha₁K hb₁K ha₁ hab₁ hb₁ ⊓
      intervalElem K a₂ b₂ ha₂K hb₂K ha₂ hab₂ hb₂ =
      intervalElem K (max a₁ a₂) (min b₁ b₂)
        (by rcases max_choice a₁ a₂ with hm | hm <;> rwa [hm])
        (by rcases min_choice b₁ b₂ with hm | hm <;> rwa [hm])
        (ha₁.trans (le_max_left a₁ a₂)) h ((min_le_left b₁ b₂).trans hb₁) := by
  apply Subtype.ext
  change halfOpenIoc a₁ b₁ ∩ halfOpenIoc a₂ b₂ = halfOpenIoc (max a₁ a₂) (min b₁ b₂)
  exact halfOpenIoc_inter_halfOpenIoc a₁ b₁ a₂ b₂

/-- Disjointness of separated elementary intervals in `intervalSubalgebra K` when `b₁ ≤ a₂`. -/
lemma disjoint_intervalElem_of_le (K : Subfield ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁K : a₁ ∈ K) (hb₁K : b₁ ∈ K) (ha₂K : a₂ ∈ K) (hb₂K : b₂ ∈ K)
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1)
    (h : b₁ ≤ a₂) :
    Disjoint (intervalElem K a₁ b₁ ha₁K hb₁K ha₁ hab₁ hb₁)
      (intervalElem K a₂ b₂ ha₂K hb₂K ha₂ hab₂ hb₂) := by
  rw [disjoint_iff]
  apply Subtype.ext
  change halfOpenIoc a₁ b₁ ∩ halfOpenIoc a₂ b₂ = ∅
  exact Set.disjoint_iff_inter_eq_empty.mp (disjoint_halfOpenIoc_of_le h)

/-! ### Lebesgue probability measure restriction, `K`-Darboux divisibility, and atomlessness -/

/-- Finitely additive probability measure on `intervalSubalgebra K` obtained by restricting
Lebesgue measure `unitIocMeasure` on `Set.Ioc (0 : ℝ) 1`. -/
@[nolint defsWithUnderscore]
noncomputable def intervalProb (K : Subfield ℝ) : ProbMeasure (intervalSubalgebra K) :=
  ProbMeasure.ofMeasureSubalgebra unitIocMeasure (intervalSubalgebra K)
    fun _ hs ↦ measurableSet_of_mem_intervalSubalgebra hs

lemma intervalProb_def (K : Subfield ℝ) :
    intervalProb K =
      ProbMeasure.ofMeasureSubalgebra unitIocMeasure (intervalSubalgebra K)
        (fun _ hs ↦ measurableSet_of_mem_intervalSubalgebra hs) := by
  delta intervalProb; rfl

/-- Definitional evaluation of `intervalProb` as restricted Lebesgue measure. -/
lemma intervalProb_apply (K : Subfield ℝ) (x : intervalSubalgebra K) :
    intervalProb K x = unitIocMeasure.real (x : Set (Set.Ioc (0 : ℝ) 1)) := by
  delta intervalProb; rfl

@[simp, grind =]
lemma intervalProb_intervalElem (K : Subfield ℝ) (a b : ℝ) (haK : a ∈ K) (hbK : b ∈ K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    intervalProb K (intervalElem K a b haK hbK ha hab hb) = b - a := by
  rw [intervalProb_apply, coe_intervalElem, unitIocMeasure_real_halfOpenIoc ha hab hb]

private lemma coe_finset_sup_intervalSubalgebra {ι : Type*} {K : Subfield ℝ} (s : Finset ι)
    (f : ι → intervalSubalgebra K) :
    ((s.sup f : intervalSubalgebra K) : Set (Set.Ioc (0 : ℝ) 1)) =
      ⋃ i ∈ s, (f i : Set (Set.Ioc (0 : ℝ) 1)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, BooleanSubalgebra.val_sup, ih, Finset.set_biUnion_insert]

private lemma exists_finset_sup_disjoint_intervalElem {K : Subfield ℝ}
    (x : intervalSubalgebra K) :
    ∃ (F : Finset (ℝ × ℝ))
      (hF : ∀ p ∈ F, p.1 ∈ K ∧ p.2 ∈ K ∧ 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1),
      (F.attach : Set {p // p ∈ F}).PairwiseDisjoint
        (fun q ↦ intervalElem K q.1.1 q.1.2 (hF q.1 q.2).1 (hF q.1 q.2).2.1
          (hF q.1 q.2).2.2.1 (hF q.1 q.2).2.2.2.1.le (hF q.1 q.2).2.2.2.2) ∧
      F.attach.sup
        (fun q ↦ intervalElem K q.1.1 q.1.2 (hF q.1 q.2).1 (hF q.1 q.2).2.1
          (hF q.1 q.2).2.2.1 (hF q.1 q.2).2.2.2.1.le (hF q.1 q.2).2.2.2.2) = x := by
  obtain ⟨F, hF, hdisj, hU⟩ := mem_intervalSubalgebra_iff_disjoint_union.mp x.2
  refine ⟨F, hF, ?_, ?_⟩
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [disjoint_iff]
    apply Subtype.ext
    change halfOpenIoc q₁.1.1 q₁.1.2 ∩ halfOpenIoc q₂.1.1 q₂.1.2 = ∅
    exact Set.disjoint_iff_inter_eq_empty.mp
      (hdisj q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne))
  · apply Subtype.ext
    rw [coe_finset_sup_intervalSubalgebra, ← hU]
    ext y
    simp

/-- The Lebesgue probability `intervalProb K x` of any element `x : intervalSubalgebra K` belongs
to the subfield `K`. -/
theorem intervalProb_mem_subfield (K : Subfield ℝ) (x : intervalSubalgebra K) :
    intervalProb K x ∈ K := by
  obtain ⟨F, hF, hdisj, rfl⟩ := exists_finset_sup_disjoint_intervalElem x
  rw [(intervalProb K).map_finset_sup_disjoint F.attach _ hdisj]
  refine K.sum_mem fun q _ ↦ ?_
  rw [intervalProb_intervalElem]
  exact K.sub_mem (hF q.1 q.2).2.1 (hF q.1 q.2).1

/-- Restricted Lebesgue probability `intervalProb K` is strictly positive on
`intervalSubalgebra K`: only `⊥` has probability zero. -/
theorem intervalProb_isStrictlyPositive (K : Subfield ℝ) :
    (intervalProb K).IsStrictlyPositive := by
  intro x hx0
  obtain ⟨F, hF, hdisj, rfl⟩ := exists_finset_sup_disjoint_intervalElem x
  rw [(intervalProb K).map_finset_sup_disjoint F.attach _ hdisj] at hx0
  have hempty : F.attach = ∅ := by
    by_contra hne
    have hpos : 0 < ∑ q ∈ F.attach,
        intervalProb K (intervalElem K q.1.1 q.1.2 (hF q.1 q.2).1 (hF q.1 q.2).2.1
          (hF q.1 q.2).2.2.1 (hF q.1 q.2).2.2.2.1.le (hF q.1 q.2).2.2.2.2) := by
      refine Finset.sum_pos (fun q _ ↦ ?_) (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [intervalProb_intervalElem]
      exact sub_pos.mpr (hF q.1 q.2).2.2.2.1
    linarith
  simp [hempty]

/-- Subfield Darboux divisibility for `intervalProb K`: for any `x : intervalSubalgebra K` and any
value `v ∈ K` with `0 ≤ v ≤ intervalProb K x`, there exists `c : intervalSubalgebra K` such that
`c ≤ x` and `intervalProb K c = v`. -/
theorem exists_le_and_intervalProb_eq (K : Subfield ℝ) (x : intervalSubalgebra K) {v : ℝ}
    (hvK : v ∈ K) (hv0 : 0 ≤ v) (hvx : v ≤ intervalProb K x) :
    ∃ c : intervalSubalgebra K, c ≤ x ∧ intervalProb K c = v := by
  classical
  obtain ⟨F, hF, hdisj, rfl⟩ := exists_finset_sup_disjoint_intervalElem x
  let elem : {p // p ∈ F} → intervalSubalgebra K := fun q ↦
    intervalElem K q.1.1 q.1.2 (hF q.1 q.2).1 (hF q.1 q.2).2.1
      (hF q.1 q.2).2.2.1 (hF q.1 q.2).2.2.2.1.le (hF q.1 q.2).2.2.2.2
  suffices ∀ (G : Finset {p // p ∈ F}), (G : Set {p // p ∈ F}).PairwiseDisjoint elem →
      ∀ {w : ℝ}, w ∈ K → 0 ≤ w → w ≤ intervalProb K (G.sup elem) →
        ∃ c : intervalSubalgebra K, c ≤ G.sup elem ∧ intervalProb K c = w from
    this F.attach hdisj hvK hv0 hvx
  intro G
  induction G using Finset.induction with
  | empty =>
    intro _ w _ hw0 hwx
    rw [Finset.sup_empty, (intervalProb K).map_bot] at hwx
    exact ⟨⊥, le_rfl, by rw [(intervalProb K).map_bot]; linarith⟩
  | insert q G hqG ih =>
    intro hGdisj w hwK hw0 hwx
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hGdisj
    have hdisj_q : Disjoint (elem q) (G.sup elem) :=
      Finset.disjoint_sup_right.mpr fun r hr ↦
        hGdisj.2 r hr (ne_of_mem_of_not_mem hr hqG).symm
    rw [Finset.sup_insert, (intervalProb K).map_sup_disjoint hdisj_q] at hwx
    have hlen : intervalProb K (elem q) = q.1.2 - q.1.1 := by
      dsimp only [elem]
      rw [intervalProb_intervalElem]
    rcases le_or_gt w (q.1.2 - q.1.1) with hw_le | hw_gt
    · have hqwK : q.1.1 + w ∈ K := K.add_mem (hF q.1 q.2).1 hwK
      have hqw_le : q.1.1 + w ≤ q.1.2 := by linarith
      let c := intervalElem K q.1.1 (q.1.1 + w) (hF q.1 q.2).1 hqwK
        (hF q.1 q.2).2.2.1 (by linarith) (hqw_le.trans (hF q.1 q.2).2.2.2.2)
      have hc_le : c ≤ elem q :=
        intervalElem_le_intervalElem K (hF q.1 q.2).1 hqwK (hF q.1 q.2).1 (hF q.1 q.2).2.1
          (hF q.1 q.2).2.2.1 (by linarith) (hqw_le.trans (hF q.1 q.2).2.2.2.2)
          (hF q.1 q.2).2.2.1 (hF q.1 q.2).2.2.2.1.le (hF q.1 q.2).2.2.2.2 le_rfl hqw_le
      refine ⟨c, ?_, ?_⟩
      · rw [Finset.sup_insert]
        exact hc_le.trans le_sup_left
      · dsimp only [c]
        rw [intervalProb_intervalElem]
        ring
    · have hw'K : w - (q.1.2 - q.1.1) ∈ K :=
        K.sub_mem hwK (K.sub_mem (hF q.1 q.2).2.1 (hF q.1 q.2).1)
      have hw'0 : 0 ≤ w - (q.1.2 - q.1.1) := by linarith
      have hw'le : w - (q.1.2 - q.1.1) ≤ intervalProb K (G.sup elem) := by linarith
      obtain ⟨c', hc'le, hc'prob⟩ := ih hGdisj.1 hw'K hw'0 hw'le
      refine ⟨elem q ⊔ c', ?_, ?_⟩
      · rw [Finset.sup_insert]
        exact sup_le_sup_left hc'le (elem q)
      · rw [(intervalProb K).map_sup_disjoint (hdisj_q.mono_right hc'le), hlen, hc'prob]
        ring

/-- For every subfield `K : Subfield ℝ`, `intervalSubalgebra K` is an atomless Boolean algebra. -/
theorem isAtomless_intervalSubalgebra (K : Subfield ℝ) :
    BooleanAlgebra.IsAtomless (intervalSubalgebra K) where
  exists_lt_lt x hx := by
    have hpos : 0 < intervalProb K x :=
      (intervalProb_isStrictlyPositive K).map_pos_iff.mpr hx.ne'
    have hvK : intervalProb K x / 2 ∈ K :=
      K.div_mem (intervalProb_mem_subfield K x) (ofNat_mem K 2)
    obtain ⟨c, hcx, hcprob⟩ := exists_le_and_intervalProb_eq K x hvK (by linarith) (by linarith)
    refine ⟨c, bot_lt_iff_ne_bot.mpr ?_, (intervalProb K).lt_of_le_of_map_lt hcx (by linarith)⟩
    exact (intervalProb_isStrictlyPositive K).map_pos_iff.mp (by linarith)

/-- Atomless Boolean algebra instance on `intervalSubalgebra K`. -/
instance instIsAtomlessIntervalSubalgebra (K : Subfield ℝ) :
    BooleanAlgebra.IsAtomless (intervalSubalgebra K) :=
  isAtomless_intervalSubalgebra K

end Papers.arxiv_2501_14567
