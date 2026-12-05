module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.QAPDeficitAccounting

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Theorem 4.1: Exact MWIS–QAP Correspondence Under `δ > 2 M`

This module completes the sharp repaired proof of Theorem 4.1 (`thm:qap-reduction`,
`main.tex:752-791`) for the QAP-to-UDG-MWIS reduction `qapCompiled hm I`.

As demonstrated in `QAPCounterexample.lean`, the literal penalty threshold `δ > M` stated at
`main.tex:754` (where `M = qapWireWeightBound hm I` is the maximum total bias weight incident to
a single wire) is false for `n = 5` (`m = 4`), because a single unit-deficit wire break inside
a `(1,1)`-restriction tile can decouple one wire from a second conflicting wire and force two
wire changes when repairing to a valid reduced QAP assignment. Replacing `δ > M` with the sharp
bound `δ > 2 * M` yields an unconditional exact correspondence for all `m ≥ 1` and all
`I : QAPInstance (m + 1)`.

## Main definitions

- `qapWireWeight`: total absolute bias weight `|w_{xi}| + ∑_{y ≠ x, j ≠ i} |w_{xi,yj}|` incident
  to wire `(x, i)`.
- `qapWireWeightBound`: `M = max_{x, i} qapWireWeight I x i`.

## Main results

- `exists_repaired_reducedQAP`: 3-step combinatorial repair constructing a valid reduced QAP
  assignment `b*` whose changed/broken wire set has cardinality `≤ 2 * qapTotalDeficit hm I S`.
- `sum_qapTileBias_sub_reducedQAPWeight_le`: bounds the bias excess
  `∑_p qapTileBias S p - reducedQAPWeight I b*` by `Changed.card * qapWireWeightBound hm I`.
- `qap_circuit_mwis_correspondence`: exact MWIS-to-circuit-optimal correspondence for `δ > 2 * M`.
- `qap_reduction_mwis_correspondence`: repaired Theorem 4.1 (CBOP form) for `δ > 2 * M`.
- `qap_reduction_perm_correspondence`: repaired Theorem 4.1 (permutation form) for `δ > 2 * M`.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Wire-Weight Bound `M` -/

/-- Total absolute bias weight `|w_{xi}| + ∑_{y ≠ x, j ≠ i} |w_{xi,yj}|` incident to wire `(x, i)`
in `qapCircuit hm I` (`main.tex:754`, `main.tex:781`). -/
@[expose]
def qapWireWeight {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) : ℝ :=
  |reducedLinearWeight I x i| +
    ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ x),
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ i),
        |reducedQuadWeight I x i y j|

theorem qapWireWeight_eq_abs_add_sum {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    qapWireWeight I x i =
      |reducedLinearWeight I x i| +
        ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ x),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ i),
            |reducedQuadWeight I x i y j| := rfl

theorem qapWireWeight_nonneg {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    0 ≤ qapWireWeight I x i := by
  unfold qapWireWeight
  exact add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem qapWireWeight_le_bound {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1)) (x i : Fin m) :
    qapWireWeight I x i ≤ qapWireWeightBound hm I :=
  le_qapWireWeightBound hm I x i

/-! ### Three-Step Combinatorial Repair Lemma -/

private theorem nat_or_discrepancy (r y : ℕ) (hy : y ≤ 1) :
    (r - min 1 r) + (y - min 1 r) ≤ ((r : ℤ) - (y : ℤ)).natAbs := by
  cases r with
  | zero => omega
  | succ k => omega

private theorem sub_min_one_mono {a b : ℕ} (hab : a ≤ b) :
    a - min 1 a ≤ b - min 1 b := by
  omega

private theorem sum_boolToNat_eq_card_filter {α : Type*} [Fintype α] (f : α → Bool) :
    (∑ a : α, boolToNat (f a)) = (Finset.univ.filter fun a : α ↦ f a = true).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  cases f a <;> simp

private theorem card_filter_lt_fin (k a : ℕ) (ha : a ≤ k) :
    (Finset.univ.filter fun t : Fin k ↦ t.1 < a).card = a := by
  have himg : Finset.univ.filter (fun t : Fin k ↦ t.1 < a) =
      (Finset.univ : Finset (Fin a)).image (fun u : Fin a ↦ (⟨u.1, lt_of_lt_of_le u.2 ha⟩ : Fin k))
      := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht; exact ⟨⟨t.1, ht⟩, Fin.ext rfl⟩
    · rintro ⟨u, rfl⟩; exact u.2
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro u₁ u₂ h; exact Fin.ext (congrArg (fun x : Fin k ↦ x.1) h)

/-- **3-step combinatorial repair lemma**: for any independent set `S` of
`(qapCompiled hm I).graph`, there exists a valid reduced QAP assignment `b*` whose set of
broken-or-changed wires has cardinality at most `2 * qapTotalDeficit hm I S`. -/
theorem exists_repaired_reducedQAP {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) :
    ∃ b : Fin m × Fin m → Bool,
      IsValidReducedQAP b ∧
      (Finset.univ.filter fun xi : Fin m × Fin m ↦
          1 ≤ qapWireDef hm I S xi ∨
          b xi ≠ qapLocalWVal hm I S ((m : ℤ), qapRow m xi.1 xi.2) .right).card ≤
        2 * qapTotalDeficit hm I S := by
  let v : Fin m × Fin m → Bool := fun xi ↦ qapLocalWVal hm I S ((m : ℤ), qapRow m xi.1 xi.2) .right
  let B : Finset (Fin m × Fin m) := Finset.univ.filter fun xi ↦ 1 ≤ qapWireDef hm I S xi
  let B₁ : Finset (Fin m × Fin m) := B.filter fun xi ↦ v xi = true
  let v₁ : Fin m × Fin m → Bool := fun xi ↦ if qapWireDef hm I S xi = 0 then v xi else false
  -- Bounds on `B` and `B₁`.
  have hB₁_le_B : B₁.card ≤ B.card := Finset.card_filter_le _ _
  have hB_le_wire : B.card ≤ ∑ xi : Fin m × Fin m, qapWireDef hm I S xi := by
    calc B.card = ∑ _xi ∈ B, 1 := by simp
      _ ≤ ∑ xi ∈ B, qapWireDef hm I S xi :=
          Finset.sum_le_sum fun xi hxi ↦ (Finset.mem_filter.mp hxi).2
      _ ≤ ∑ xi : Fin m × Fin m, qapWireDef hm I S xi :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ B)
  -- Step 1: Row deduplication `v₁ → v₁'`.
  let R : Fin m → Finset (Fin m) := fun x ↦ Finset.univ.filter fun i ↦ v₁ (x, i) = true
  let v₁' : Fin m × Fin m → Bool := fun xi ↦
    if h : (R xi.1).Nonempty then decide (xi.2 = (R xi.1).min' h) else false
  let D_row : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun xi ↦ v₁ xi = true ∧ v₁' xi = false
  have hv₁'_imp : ∀ xi, v₁' xi = true → v₁ xi = true := by
    rintro ⟨x, i⟩ h
    dsimp only [v₁'] at h
    split_ifs at h with hne
    have hi : i = (R x).min' hne := of_decide_eq_true h
    rw [hi]; exact (Finset.mem_filter.mp (Finset.min'_mem (R x) hne)).2
  have hrow_v₁' : ∀ x : Fin m, (∑ i : Fin m, boolToNat (v₁' (x, i))) = min 1 (R x).card := by
    intro x
    rw [sum_boolToNat_eq_card_filter]
    by_cases hne : (R x).Nonempty
    · have hfilt : Finset.univ.filter (fun i : Fin m ↦ v₁' (x, i) = true) = {(R x).min' hne} := by
        ext i; simp [v₁', hne]
      have hpos : 1 ≤ (R x).card := Finset.Nonempty.card_pos hne
      rw [hfilt, Finset.card_singleton]; omega
    · have hfilt : Finset.univ.filter (fun i : Fin m ↦ v₁' (x, i) = true) = ∅ := by
        ext i; simp [v₁', hne]
      have h0 : (R x).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      rw [hfilt, Finset.card_empty, h0]; simp
  let rx : Fin m → ℕ := fun x ↦ ∑ i : Fin m, boolToNat (v (x, i))
  have hR_le_rx : ∀ x : Fin m, (R x).card ≤ rx x := by
    intro x
    dsimp only [rx]
    rw [sum_boolToNat_eq_card_filter]
    refine Finset.card_le_card fun i hi ↦ ?_
    have h1 := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    dsimp only [v₁] at h1
    split_ifs at h1
    exact h1
  have hD_row_card : D_row.card ≤ ∑ x : Fin m, (rx x - min 1 (rx x)) := by
    have hpart : D_row.card =
        ∑ x : Fin m, (Finset.univ.filter fun i : Fin m ↦ v₁ (x, i) = true ∧ v₁' (x, i) = false).card
        := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [hpart]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hdiff : (Finset.univ.filter fun i : Fin m ↦ v₁ (x, i) = true ∧ v₁' (x, i) = false).card =
        (R x).card - min 1 (R x).card := by
      by_cases hne : (R x).Nonempty
      · have hfilt : Finset.univ.filter (fun i : Fin m ↦ v₁ (x, i) = true ∧ v₁' (x, i) = false) =
            (R x).erase ((R x).min' hne) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R, v₁', hne,
            ↓reduceDIte, decide_eq_false_iff_not]
          exact and_comm
        rw [hfilt, Finset.card_erase_of_mem (Finset.min'_mem (R x) hne)]
        have hpos : 1 ≤ (R x).card := Finset.Nonempty.card_pos hne
        omega
      · have h0 : (R x) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ v₁ (x, i) = true ∧ v₁' (x, i) = false) =
            ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hv1
          have : i ∈ R x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv1⟩
          rw [h0] at this; exact absurd this (Finset.notMem_empty i)
        rw [hfilt, h0]; simp
    rw [hdiff]
    exact sub_min_one_mono (hR_le_rx x)
  have hmin_rx_le : ∑ x : Fin m, min 1 (rx x) ≤ (∑ x : Fin m, min 1 (R x).card) + B₁.card := by
    have hB₁_sum : B₁.card = ∑ x : Fin m, (B₁.filter fun xi ↦ xi.1 = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext xi; simp
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro xi h1 h2
        exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hB₁_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hrx : rx x = 0
    · rw [hrx]; simp
    · have hne_v : (Finset.univ.filter fun i : Fin m ↦ v (x, i) = true).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hrx
        dsimp only [rx]; rw [sum_boolToNat_eq_card_filter, hemp]; simp
      obtain ⟨i₀, hi₀⟩ := hne_v
      have hv0 : v (x, i₀) = true := (Finset.mem_filter.mp hi₀).2
      by_cases hwd : qapWireDef hm I S (x, i₀) = 0
      · have hi₀R : i₀ ∈ R x := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [v₁, hwd, hv0]⟩
        have hpos : 1 ≤ (R x).card := Finset.card_pos.mpr ⟨i₀, hi₀R⟩
        omega
      · have hmemB₁ : (x, i₀) ∈ B₁.filter (fun xi ↦ xi.1 = x) := by
          simp [B₁, B, hv0]; omega
        have hpos : 1 ≤ (B₁.filter fun xi ↦ xi.1 = x).card := Finset.card_pos.mpr ⟨(x, i₀), hmemB₁⟩
        omega
  -- Step 2: Column deduplication `v₁' → v₂`.
  let C' : Fin m → Finset (Fin m) := fun i ↦ Finset.univ.filter fun x ↦ v₁' (x, i) = true
  let v₂ : Fin m × Fin m → Bool := fun xi ↦
    if h : (C' xi.2).Nonempty then decide (xi.1 = (C' xi.2).min' h) else false
  let D_col : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun xi ↦ v₁' xi = true ∧ v₂ xi = false
  have hv₂_imp : ∀ xi, v₂ xi = true → v₁' xi = true := by
    rintro ⟨x, i⟩ h
    dsimp only [v₂] at h
    split_ifs at h with hne
    have hx : x = (C' i).min' hne := of_decide_eq_true h
    rw [hx]; exact (Finset.mem_filter.mp (Finset.min'_mem (C' i) hne)).2
  have hv₂_row : ∀ x : Fin m, (∑ i : Fin m, boolToNat (v₂ (x, i))) ≤ 1 := by
    intro x
    calc ∑ i : Fin m, boolToNat (v₂ (x, i))
        ≤ ∑ i : Fin m, boolToNat (v₁' (x, i)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            cases h2 : v₂ (x, i)
            · simp
            · rw [hv₂_imp (x, i) h2]
      _ = min 1 (R x).card := hrow_v₁' x
      _ ≤ 1 := min_le_left _ _
  have hv₂_col : ∀ i : Fin m, (∑ x : Fin m, boolToNat (v₂ (x, i))) ≤ 1 := by
    intro i
    rw [sum_boolToNat_eq_card_filter]
    by_cases hne : (C' i).Nonempty
    · have hfilt : Finset.univ.filter (fun x : Fin m ↦ v₂ (x, i) = true) = {(C' i).min' hne} := by
        ext x; simp [v₂, hne]
      rw [hfilt, Finset.card_singleton]
    · have hfilt : Finset.univ.filter (fun x : Fin m ↦ v₂ (x, i) = true) = ∅ := by
        ext x; simp [v₂, hne]
      rw [hfilt, Finset.card_empty]; exact Nat.zero_le 1
  have hD_col_le : D_col.card ≤ qapColCollDef hm I S := by
    have hpart : D_col.card =
        ∑ i : Fin m, (Finset.univ.filter fun x : Fin m ↦ v₁' (x, i) = true ∧ v₂ (x, i) = false).card
        := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
    rw [hpart]
    calc ∑ i : Fin m,
          (Finset.univ.filter fun x : Fin m ↦ v₁' (x, i) = true ∧ v₂ (x, i) = false).card
        = ∑ i : Fin m, ((C' i).card - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hne : (C' i).Nonempty
          · have hfilt : Finset.univ.filter (fun x : Fin m ↦ v₁' (x, i) = true ∧ v₂ (x, i) = false)
                = (C' i).erase ((C' i).min' hne) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, C', v₂,
                hne, ↓reduceDIte, decide_eq_false_iff_not]
              exact and_comm
            rw [hfilt, Finset.card_erase_of_mem (Finset.min'_mem (C' i) hne)]
          · have h0 : C' i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
            have hfilt : Finset.univ.filter (fun x : Fin m ↦ v₁' (x, i) = true ∧ v₂ (x, i) = false)
                = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro h1
              have : x ∈ C' i := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩
              rw [h0] at this; exact absurd this (Finset.notMem_empty x)
            rw [hfilt, h0]; simp
      _ ≤ ∑ i : Fin m, ((Finset.univ.filter fun x : Fin m ↦ v₁ (x, i) = true).card - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (Finset.card_le_card ?_) 1
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            hv₁'_imp (x, i) (Finset.mem_filter.mp hx).2⟩
      _ ≤ qapColCollDef hm I S := qapCol_collision_bound hm I S
  let s : ℕ := ∑ x : Fin m, ∑ i : Fin m, boolToNat (v₂ (x, i))
  have hv₁'_sum_eq : (∑ x : Fin m, min 1 (R x).card) = s + D_col.card := by
    have h1 : (∑ x : Fin m, min 1 (R x).card) = ∑ x : Fin m, ∑ i : Fin m, boolToNat (v₁' (x, i)) :=
      Finset.sum_congr rfl fun x _ ↦ (hrow_v₁' x).symm
    rw [h1]
    dsimp only [s, D_col]
    rw [Finset.card_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h2 : v₂ (x, i)
    · cases h1' : v₁' (x, i) <;> simp
    · rw [hv₂_imp (x, i) h2]; simp
  -- Step 3: Completion `v₂ → b*` by matching empty rows with empty columns.
  let emptyRows : Finset (Fin m) := Finset.univ.filter fun x ↦ ∀ i : Fin m, v₂ (x, i) = false
  let emptyCols : Finset (Fin m) := Finset.univ.filter fun i ↦ ∀ x : Fin m, v₂ (x, i) = false
  have hrow_dich : ∀ x : Fin m,
      (∑ i : Fin m, boolToNat (v₂ (x, i))) = if x ∈ emptyRows then 0 else 1 := by
    intro x
    have hle := hv₂_row x
    by_cases hx : x ∈ emptyRows
    · simp only [hx, ↓reduceIte]
      have hf := (Finset.mem_filter.mp hx).2
      simp [hf]
    · simp only [hx, ↓reduceIte]
      have hne : ∃ i, v₂ (x, i) = true := by
        simp only [emptyRows, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          Bool.not_eq_false] at hx
        exact hx
      obtain ⟨i₀, hi₀⟩ := hne
      have hge1 : 1 ≤ ∑ i : Fin m, boolToNat (v₂ (x, i)) := by
        calc 1 = boolToNat (v₂ (x, i₀)) := by simp [hi₀]
          _ ≤ ∑ i : Fin m, boolToNat (v₂ (x, i)) :=
              Finset.single_le_sum (f := fun i ↦ boolToNat (v₂ (x, i)))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
  have hcol_dich : ∀ i : Fin m,
      (∑ x : Fin m, boolToNat (v₂ (x, i))) = if i ∈ emptyCols then 0 else 1 := by
    intro i
    have hle := hv₂_col i
    by_cases hi : i ∈ emptyCols
    · simp only [hi, ↓reduceIte]
      have hf := (Finset.mem_filter.mp hi).2
      simp [hf]
    · simp only [hi, ↓reduceIte]
      have hne : ∃ x, v₂ (x, i) = true := by
        simp only [emptyCols, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          Bool.not_eq_false] at hi
        exact hi
      obtain ⟨x₀, hx₀⟩ := hne
      have hge1 : 1 ≤ ∑ x : Fin m, boolToNat (v₂ (x, i)) := by
        calc 1 = boolToNat (v₂ (x₀, i)) := by simp [hx₀]
          _ ≤ ∑ x : Fin m, boolToNat (v₂ (x, i)) :=
              Finset.single_le_sum (f := fun x ↦ boolToNat (v₂ (x, i)))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)
      omega
  have hemptyR_card : s + emptyRows.card = m := by
    have hcard : emptyRows.card = ∑ x : Fin m, if x ∈ emptyRows then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc s + emptyRows.card
        = (∑ x : Fin m, if x ∈ emptyRows then 0 else 1) +
            ∑ x : Fin m, if x ∈ emptyRows then 1 else 0 := by
          rw [hcard]; congr 1; exact Finset.sum_congr rfl fun x _ ↦ hrow_dich x
      _ = ∑ x : Fin m, ((if x ∈ emptyRows then 0 else 1) + if x ∈ emptyRows then 1 else 0) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ _x : Fin m, 1 := Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
      _ = m := by simp
  have hemptyC_card : s + emptyCols.card = m := by
    have hcard : emptyCols.card = ∑ i : Fin m, if i ∈ emptyCols then 1 else 0 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hs_swap : s = ∑ i : Fin m, ∑ x : Fin m, boolToNat (v₂ (x, i)) := Finset.sum_comm
    calc s + emptyCols.card
        = (∑ i : Fin m, if i ∈ emptyCols then 0 else 1) +
            ∑ i : Fin m, if i ∈ emptyCols then 1 else 0 := by
          rw [hcard, hs_swap]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hcol_dich i
      _ = ∑ i : Fin m, ((if i ∈ emptyCols then 0 else 1) + if i ∈ emptyCols then 1 else 0) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
      _ = m := by simp
  let k : ℕ := emptyRows.card
  let eR : Fin k ≃o emptyRows := emptyRows.orderIsoOfFin rfl
  let eC : Fin k ≃o emptyCols := emptyCols.orderIsoOfFin (by omega)
  let a : ℕ := (m - 1) - s
  have ha_le_k : a ≤ k := by dsimp only [a, k]; omega
  let A : Finset (Fin m × Fin m) :=
    (Finset.univ.filter fun t : Fin k ↦ t.1 < a).image fun t ↦ ((eR t).1, (eC t).1)
  have hA_inj : Function.Injective (fun t : Fin k ↦ ((eR t).1, (eC t).1)) := by
    intro t₁ t₂ h
    exact eR.injective (Subtype.ext (congrArg Prod.fst h))
  have hA_card : A.card = a := by
    rw [Finset.card_image_of_injective _ hA_inj, card_filter_lt_fin k a ha_le_k]
  let bStar : Fin m × Fin m → Bool := fun xi ↦ v₂ xi || decide (xi ∈ A)
  have hA_disj_v₂ : ∀ xi ∈ A, v₂ xi = false := by
    intro xi hxi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxi
    exact (Finset.mem_filter.mp (eR t).2).2 (eC t).1
  have hbStar_row : ∀ x : Fin m, (∑ i : Fin m, boolToNat (bStar (x, i))) ≤ 1 := by
    intro x
    by_cases hx : x ∈ emptyRows
    · have hv2_0 : ∀ i : Fin m, v₂ (x, i) = false := (Finset.mem_filter.mp hx).2
      rw [sum_boolToNat_eq_card_filter]
      have hsub : Finset.univ.filter (fun i : Fin m ↦ bStar (x, i) = true) ⊆
          {(eC (eR.symm ⟨x, hx⟩)).1} := by
        intro i hi
        have hbi := (Finset.mem_filter.mp hi).2
        simp only [bStar, hv2_0 i, Bool.false_or, decide_eq_true_eq] at hbi
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hbi
        have htx : (eR t).1 = x := congrArg Prod.fst ht
        have hti : (eC t).1 = i := congrArg Prod.snd ht
        have ht_eq : t = eR.symm ⟨x, hx⟩ := by
          apply eR.injective; exact Subtype.ext (by simpa using htx)
        rw [Finset.mem_singleton, ← hti, ht_eq]
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hnotA : ∀ i : Fin m, (x, i) ∉ A := by
        intro i hmem
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        have htx : (eR t).1 = x := congrArg Prod.fst ht
        exact hx (htx ▸ (eR t).2)
      have heq : ∀ i : Fin m, bStar (x, i) = v₂ (x, i) := fun i ↦ by
        simp [bStar, hnotA i]
      simpa [heq] using hv₂_row x
  have hbStar_col : ∀ i : Fin m, (∑ x : Fin m, boolToNat (bStar (x, i))) ≤ 1 := by
    intro i
    by_cases hi : i ∈ emptyCols
    · have hv2_0 : ∀ x : Fin m, v₂ (x, i) = false := (Finset.mem_filter.mp hi).2
      rw [sum_boolToNat_eq_card_filter]
      have hsub : Finset.univ.filter (fun x : Fin m ↦ bStar (x, i) = true) ⊆
          {(eR (eC.symm ⟨i, hi⟩)).1} := by
        intro x hx
        have hbx := (Finset.mem_filter.mp hx).2
        simp only [bStar, hv2_0 x, Bool.false_or, decide_eq_true_eq] at hbx
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hbx
        have htx : (eR t).1 = x := congrArg Prod.fst ht
        have hti : (eC t).1 = i := congrArg Prod.snd ht
        have ht_eq : t = eC.symm ⟨i, hi⟩ := by
          apply eC.injective; exact Subtype.ext (by simpa using hti)
        rw [Finset.mem_singleton, ← htx, ht_eq]
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hnotA : ∀ x : Fin m, (x, i) ∉ A := by
        intro x hmem
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        have hti : (eC t).1 = i := congrArg Prod.snd ht
        exact hi (hti ▸ (eC t).2)
      have heq : ∀ x : Fin m, bStar (x, i) = v₂ (x, i) := fun x ↦ by
        simp [bStar, hnotA x]
      simpa [heq] using hv₂_col i
  have hbStar_tot : (∑ x : Fin m, ∑ i : Fin m, boolToNat (bStar (x, i))) = s + a := by
    have hsplit : ∀ xi : Fin m × Fin m,
        boolToNat (bStar xi) = boolToNat (v₂ xi) + (if xi ∈ A then 1 else 0) := by
      intro xi
      by_cases hA : xi ∈ A
      · simp [bStar, hA, hA_disj_v₂ xi hA]
      · simp [bStar, hA]
    have hsum : (∑ x : Fin m, ∑ i : Fin m, boolToNat (bStar (x, i))) =
        (∑ x : Fin m, ∑ i : Fin m, boolToNat (v₂ (x, i))) +
        (∑ x : Fin m, ∑ i : Fin m, if (x, i) ∈ A then 1 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ hsplit (x, i)
    have hA_sum : (∑ x : Fin m, ∑ i : Fin m, if (x, i) ∈ A then 1 else 0) = a := by
      rw [← Fintype.sum_prod_type (fun xi : Fin m × Fin m ↦ if xi ∈ A then 1 else 0),
        ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hA_card]
    rw [hsum, hA_sum]
  have hbStar_valid : IsValidReducedQAP bStar :=
    ⟨hbStar_row, hbStar_col, by rw [hbStar_tot]; dsimp only [a]; omega⟩
  -- Bound the set `Changed` of broken-or-changed wires by `2 * qapTotalDeficit hm I S`.
  let Changed : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun xi ↦ 1 ≤ qapWireDef hm I S xi ∨ bStar xi ≠ v xi
  have hChanged_sub : Changed ⊆ B ∪ D_row ∪ D_col ∪ A := by
    intro xi hxi
    have hcond := (Finset.mem_filter.mp hxi).2
    by_cases hB : 1 ≤ qapWireDef hm I S xi
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ xi, hB⟩)))
    · have hwd0 : qapWireDef hm I S xi = 0 := by omega
      have hne : bStar xi ≠ v xi := hcond.resolve_left hB
      have hv1eq : v₁ xi = v xi := by simp [v₁, hwd0]
      cases hb : bStar xi
      · -- `bStar xi = false`, so `v₁ xi = v xi = true` and `v₂ xi = false`.
        have hvtrue : v₁ xi = true := by rw [hv1eq]; cases h : v xi <;> simp_all
        have hv2f : v₂ xi = false := by
          dsimp only [bStar] at hb; cases h2 : v₂ xi <;> simp_all
        cases h1' : v₁' xi
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ xi, hvtrue, h1'⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ xi, h1', hv2f⟩))
      · -- `bStar xi = true`, so `v₁ xi = v xi = false`, hence `v₂ xi = false` and `xi ∈ A`.
        have hvfalse : v₁ xi = false := by rw [hv1eq]; cases h : v xi <;> simp_all
        have hv2f : v₂ xi = false := by
          by_contra h2
          have h2t : v₂ xi = true := by cases h : v₂ xi <;> simp_all
          have h1t : v₁ xi = true := hv₁'_imp xi (hv₂_imp xi h2t)
          simp [hvfalse] at h1t
        have hmemA : xi ∈ A := by
          dsimp only [bStar] at hb; simpa [hv2f] using hb
        exact Finset.mem_union_right _ hmemA
  have hChanged_card : Changed.card ≤ B.card + D_row.card + D_col.card + a := by
    calc Changed.card ≤ (B ∪ D_row ∪ D_col ∪ A).card := Finset.card_le_card hChanged_sub
      _ ≤ (B ∪ D_row ∪ D_col).card + A.card := Finset.card_union_le _ _
      _ ≤ ((B ∪ D_row).card + D_col.card) + A.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((B.card + D_row.card) + D_col.card) + A.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ = B.card + D_row.card + D_col.card + a := by rw [hA_card]
  -- Combine telescoping bounds from `C_AND`, `C_Bus`, `C_OR`, and `qapDeficit_five_bucket_le`.
  have hAND := qapAND_telescoping hm I hSind
  have hBus : (∑ x : Fin m, boolToNat (qapLocalWVal hm I S (qapBusCol m x, 0) .top)) ≤
      (∑ x : Fin m, boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left)) +
      (∑ x : Fin m, qapBusDef hm I S x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ qapBus_telescoping hm I hSind x
  have hOR_all :
      (∑ x : Fin m, (rx x - min 1 (rx x))) +
      (∑ x : Fin m,
        (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left) - min 1 (rx x))) ≤
        ∑ x : Fin m, qapORDef hm I S x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hy_le : boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left) ≤ 1 := by
      cases qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left <;> simp
    exact (nat_or_discrepancy (rx x) _ hy_le).trans (qapOR_telescoping hm I hSind x)
  have hy_split :
      (∑ x : Fin m, boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left)) ≤
        (∑ x : Fin m, min 1 (rx x)) +
        (∑ x : Fin m,
          (boolToNat (qapLocalWVal hm I S ((m : ℤ), qapSpRow m x) .left) - min 1 (rx x))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ by omega
  have hfive := qapDeficit_five_bucket_le hm I hSind
  refine ⟨bStar, hbStar_valid, ?_⟩
  change Changed.card ≤ 2 * qapTotalDeficit hm I S
  dsimp only [a] at hChanged_card
  omega

/-! ### Bias Difference Bound -/

/-- **Bias excess bound**: for any independent set `S` in the king's graph and any reduced
assignment `b`, the excess of `∑_p qapTileBias S p` over `reducedQAPWeight I b` is at most
`Changed.card * qapWireWeightBound hm I`. -/
theorem sum_qapTileBias_sub_reducedQAPWeight_le {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {S : Finset (ℤ × ℤ)} (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)))
    (b : Fin m × Fin m → Bool) :
    let Changed := Finset.univ.filter fun xi : Fin m × Fin m ↦
      1 ≤ qapWireDef hm I S xi ∨
      b xi ≠ qapLocalWVal hm I S ((m : ℤ), qapRow m xi.1 xi.2) .right
    (∑ p ∈ qapCells hm, qapTileBias hm I S p) - reducedQAPWeight I b ≤
      (Changed.card : ℝ) * qapWireWeightBound hm I := by
  intro Changed
  let varCells : Finset (ℤ × ℤ) :=
    (Finset.univ : Finset (Fin m × Fin m)).image fun xi ↦ (qapCol m xi.1 xi.2, qapTopRow m)
  let quadIdx : Finset ((Fin m × Fin m) × (Fin m × Fin m)) :=
    Finset.univ.filter fun p ↦ p.1.1 < p.2.1 ∧ p.2.2 ≠ p.1.2
  let xingCells : Finset (ℤ × ℤ) :=
    quadIdx.image fun p ↦ (qapCol m p.1.1 p.1.2, qapRow m p.2.1 p.2.2)
  have hvar_sub : varCells ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_qapCells_iff, qapClassify_varBias hm x i]; rfl
  have hxing_sub : xingCells ⊆ qapCells hm := by
    intro p hp
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, hidx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hidx).2
    rw [mem_qapCells_iff, qapClassify_xingBias hm hxy hji.symm]; rfl
  have hdisj : Disjoint varCells xingCells := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨⟨⟨u, k⟩, ⟨y, j⟩⟩, _, heq⟩ := Finset.mem_image.mp hp2
    have hr := congrArg Prod.snd heq
    have hrb := qapRow_bounds y j
    dsimp only at hr; rw [qapTopRow_eq] at hr; omega
  have hzero_outside : ∀ p ∈ qapCells hm, p ∉ varCells ∪ xingCells → qapTileBias hm I S p = 0 := by
    intro p hp hnot
    have hsome := (mem_qapCells_iff hm).mp hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
    rw [qapTileBias_of_some hm I S ht]
    cases t with
    | varBias x i =>
      have hpeq := eq_of_qapClassify_varBias hm ht
      exfalso; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, hpeq.symm⟩)
    | xingBias x i y j hxy hij =>
      have hpeq := eq_of_qapClassify_xingBias hm ht
      exfalso; apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((x, i), (y, j)), ?_, hpeq.symm⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hij.symm⟩
    | varCap3 | wireH | wireV | turn12 | turn14 | turn23 | xing11Restr _ _ _ _ | or11 | and00 =>
      simp
  have hbias_decomp :
      ∑ p ∈ qapCells hm, qapTileBias hm I S p =
        (∑ p ∈ varCells, qapTileBias hm I S p) + ∑ p ∈ xingCells, qapTileBias hm I S p := by
    rw [← Finset.sum_subset (Finset.union_subset hvar_sub hxing_sub) hzero_outside,
      Finset.sum_union hdisj]
  -- Evaluate `∑ varCells` and `∑ xingCells` by injectivity.
  have hvar_inj : Set.InjOn (fun xi : Fin m × Fin m ↦ (qapCol m xi.1 xi.2, qapTopRow m))
      ((Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)) := by
    intro a _ b _ heq
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq)
    exact Prod.ext hx hi
  have hxing_inj : Set.InjOn
      (fun p : (Fin m × Fin m) × (Fin m × Fin m) ↦ (qapCol m p.1.1 p.1.2, qapRow m p.2.1 p.2.2))
      (quadIdx : Set ((Fin m × Fin m) × (Fin m × Fin m))) := by
    intro a _ b _ heq
    obtain ⟨hx, hi⟩ := qapCol_inj (congrArg Prod.fst heq)
    obtain ⟨hy, hj⟩ := qapRow_inj (congrArg Prod.snd heq)
    exact Prod.ext (Prod.ext hx hi) (Prod.ext hy hj)
  have hvar_sum :
      (∑ p ∈ varCells, qapTileBias hm I S p) -
        (∑ x : Fin m, ∑ i : Fin m, reducedLinearWeight I x i * boolToReal (b (x, i))) ≤
        ∑ xi : Fin m × Fin m,
          (if xi ∈ Changed then (1 : ℝ) else 0) * |reducedLinearWeight I xi.1 xi.2| := by
    have hlin :
        (∑ x : Fin m, ∑ i : Fin m, reducedLinearWeight I x i * boolToReal (b (x, i))) =
          ∑ xi : Fin m × Fin m, reducedLinearWeight I xi.1 xi.2 * boolToReal (b xi) :=
      (Fintype.sum_prod_type
        (fun xi : Fin m × Fin m ↦ reducedLinearWeight I xi.1 xi.2 * boolToReal (b xi))).symm
    rw [Finset.sum_image hvar_inj, hlin, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun xi _ ↦ ?_
    rcases xi with ⟨x, i⟩
    have hcl := qapClassify_varBias hm x i
    rw [qapTileBias_of_some hm I S hcl, qapTagBias_varBias]
    have hmul : reducedLinearWeight I x i * boolToReal (b (x, i)) =
        if b (x, i) then reducedLinearWeight I x i else 0 := by
      cases b (x, i) <;> simp
    rw [hmul]
    have hdiff := varBias_diff_bound (reducedLinearWeight I x i) (b (x, i))
      (localWireAssign (varBiasCompiled (reducedLinearWeight I x i))
        (localTileSlice (qapCompiled hm I) (qapCol m x i, qapTopRow m) S) .bottom)
    refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    by_cases hC : (x, i) ∈ Changed
    · simp only [hC, ↓reduceIte]; split_ifs <;> norm_num
    · have hwd0 : qapWireDef hm I S (x, i) = 0 := by
        simp only [Changed, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hC; omega
      have hbeq : b (x, i) = qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right := by
        simp only [Changed, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
          not_ne_iff] at hC
        exact hC.2
      have hbot := (qapLocalWVal_eq_colM_of_wireDef_zero hm I S x i hwd0).1
      rw [qapLocalWVal_of_tag hm I S hcl] at hbot
      simp only [qapTileOfTag_varBias, qapCompiledOfTag_varBias] at hbot
      rw [hbot, hbeq]; simp [hC]
  have hxing_sum :
      (∑ p ∈ xingCells, qapTileBias hm I S p) -
        (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j))) ≤
        ∑ xi : Fin m × Fin m,
          (if xi ∈ Changed then (1 : ℝ) else 0) *
            ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                |reducedQuadWeight I xi.1 xi.2 y j| := by
    have hquad_rew :
        (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j))) =
          ∑ p ∈ quadIdx,
            reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2 *
              boolToReal (b p.1) * boolToReal (b p.2) := by
      dsimp only [quadIdx]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x < y
      · simp only [hxy, true_and, ↓reduceIte, Finset.sum_filter]
      · simp [hxy]
    rw [Finset.sum_image hxing_inj, hquad_rew, ← Finset.sum_sub_distrib]
    have hterm :
        ∀ p ∈ quadIdx,
          qapTileBias hm I S (qapCol m p.1.1 p.1.2, qapRow m p.2.1 p.2.2) -
            reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2 * boolToReal (b p.1) * boolToReal (b p.2) ≤
            ((if p.2 ∈ Changed then (1 : ℝ) else 0) + (if p.1 ∈ Changed then (1 : ℝ) else 0)) *
              |reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2| := by
      rintro ⟨⟨x, i⟩, ⟨y, j⟩⟩ hp
      obtain ⟨hxy, hji⟩ := (Finset.mem_filter.mp hp).2
      have hcl := qapClassify_xingBias hm hxy hji.symm
      have hpC : (qapCol m x i, qapRow m y j) ∈ (qapCircuit hm I).cells := by
        rw [qapCircuit_cells_eq, mem_qapCells_iff, hcl]; rfl
      obtain ⟨hsub_loc, _, _⟩ := qapTag_bridge hm I hcl 1 S
      have hind_loc := localTileSlice_isLocalIndep (qapCompiled hm I) hpC hSind
      have hxb := (xingBias_deficit_and_bias (reducedQuadWeight I x i y j) 1
        hsub_loc hind_loc).2.2.2.2 (b (y, j)) (b (x, i))
      rw [qapTileBias_of_some hm I S hcl, qapTagBias_xingBias]
      have hmul : reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j)) =
          if (b (y, j) && b (x, i)) then reducedQuadWeight I x i y j else 0 := by
        cases b (x, i) <;> cases b (y, j) <;> simp
      rw [hmul]
      refine hxb.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (abs_nonneg _))
      · by_cases hC : (y, j) ∈ Changed
        · simp only [hC, ↓reduceIte]; split_ifs <;> norm_num
        · have hwd0 : qapWireDef hm I S (y, j) = 0 := by
            simp only [Changed, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hC; omega
          have hbeq : b (y, j) = qapLocalWVal hm I S ((m : ℤ), qapRow m y j) .right := by
            simp only [Changed, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
              not_ne_iff] at hC
            exact hC.2
          have hcol_lt : qapCol m x i < qapCol m y j := by
            rw [qapCol_eq, qapCol_eq]; have : (x : ℤ) < (y : ℤ) := by exact_mod_cast hxy
            nlinarith [i.isLt, j.isLt]
          have hcb := qapCol_bounds x i
          have hhl := (qapLocalWVal_eq_colM_of_wireDef_zero hm I S y j hwd0).2.2
            (qapCol m x i) hcb.1 hcol_lt
          rw [qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl] at hhl
          simp only [qapTileOfTag_xingBias, qapCompiledOfTag_xingBias] at hhl
          rw [hhl.1, hhl.2, hbeq]; simp [hC]
      · by_cases hC : (x, i) ∈ Changed
        · simp only [hC, ↓reduceIte]; split_ifs <;> norm_num
        · have hwd0 : qapWireDef hm I S (x, i) = 0 := by
            simp only [Changed, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hC; omega
          have hbeq : b (x, i) = qapLocalWVal hm I S ((m : ℤ), qapRow m x i) .right := by
            simp only [Changed, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
              not_ne_iff] at hC
            exact hC.2
          have hrow_lt : qapRow m x i < qapRow m y j := by
            rw [qapRow_eq, qapRow_eq]; have : (x : ℤ) < (y : ℤ) := by exact_mod_cast hxy
            nlinarith [i.isLt, j.isLt]
          have hrb := qapRow_bounds y j
          have hvt := (qapLocalWVal_eq_colM_of_wireDef_zero hm I S x i hwd0).2.1
            (qapRow m y j) hrow_lt (by rw [qapTopRow_eq]; omega)
          rw [qapLocalWVal_of_tag hm I S hcl, qapLocalWVal_of_tag hm I S hcl] at hvt
          simp only [qapTileOfTag_xingBias, qapCompiledOfTag_xingBias] at hvt
          rw [hvt.1, hvt.2, hbeq]; simp [hC]
    calc ∑ p ∈ quadIdx,
          (qapTileBias hm I S (qapCol m p.1.1 p.1.2, qapRow m p.2.1 p.2.2) -
            reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2 * boolToReal (b p.1) * boolToReal (b p.2))
        ≤ ∑ p ∈ quadIdx,
            ((if p.2 ∈ Changed then (1 : ℝ) else 0) + (if p.1 ∈ Changed then (1 : ℝ) else 0)) *
              |reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2| := Finset.sum_le_sum hterm
      _ = ∑ xi : Fin m × Fin m,
            (if xi ∈ Changed then (1 : ℝ) else 0) *
              ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
                ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                  |reducedQuadWeight I xi.1 xi.2 y j| := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          have h1 :
              (∑ p ∈ quadIdx, (if p.1 ∈ Changed then (1 : ℝ) else 0) *
                  |reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2|) =
                ∑ xi : Fin m × Fin m, (if xi ∈ Changed then (1 : ℝ) else 0) *
                  ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ xi.1 < y),
                    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                      |reducedQuadWeight I xi.1 xi.2 y j| := by
            dsimp only [quadIdx]
            rw [Finset.sum_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun xi _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hxy : xi.1 < y
            · simp only [hxy, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
            · simp [hxy]
          have h2 :
              (∑ p ∈ quadIdx, (if p.2 ∈ Changed then (1 : ℝ) else 0) *
                  |reducedQuadWeight I p.1.1 p.1.2 p.2.1 p.2.2|) =
                ∑ xi : Fin m × Fin m, (if xi ∈ Changed then (1 : ℝ) else 0) *
                  ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y < xi.1),
                    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                      |reducedQuadWeight I xi.1 xi.2 y j| := by
            dsimp only [quadIdx]
            rw [Finset.sum_filter, Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun xi _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hyx : y < xi.1
            · simp only [hyx, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hji : j ≠ xi.2
              · have hij : xi.2 ≠ j := hji.symm
                rw [ite_eq_left hij, ite_eq_left hji, reducedQuadWeight_symm I y j xi.1 xi.2]
              · have hij : ¬ xi.2 ≠ j := fun h ↦ hji h.symm
                simp [hij, hji]
            · simp [hyx]
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun xi _ ↦ ?_
          rw [← mul_add, ← Finset.sum_union]
          · congr 2
            ext y
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, fun h ↦ lt_or_gt_of_ne h⟩
          · rw [Finset.disjoint_left]
            intro y h1' h2'
            have := (Finset.mem_filter.mp h1').2
            have := (Finset.mem_filter.mp h2').2
            exact lt_asymm ‹y < xi.1› ‹xi.1 < y›
  have hcomb :
      (∑ p ∈ qapCells hm, qapTileBias hm I S p) - reducedQAPWeight I b ≤
        ∑ xi : Fin m × Fin m,
          (if xi ∈ Changed then (1 : ℝ) else 0) * qapWireWeight I xi.1 xi.2 := by
    rw [hbias_decomp, reducedQAPWeight_eq_sum]
    dsimp only [qapWireWeight]
    have hsplit : ∀ xi : Fin m × Fin m,
        (if xi ∈ Changed then (1 : ℝ) else 0) *
          (|reducedLinearWeight I xi.1 xi.2| +
            ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                |reducedQuadWeight I xi.1 xi.2 y j|) =
          (if xi ∈ Changed then (1 : ℝ) else 0) * |reducedLinearWeight I xi.1 xi.2| +
          (if xi ∈ Changed then (1 : ℝ) else 0) *
            ∑ y ∈ Finset.univ.filter (fun y : Fin m ↦ y ≠ xi.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ≠ xi.2),
                |reducedQuadWeight I xi.1 xi.2 y j| := fun _ ↦ mul_add _ _ _
    simp_rw [hsplit, Finset.sum_add_distrib]
    linarith
  calc (∑ p ∈ qapCells hm, qapTileBias hm I S p) - reducedQAPWeight I b
      ≤ ∑ xi : Fin m × Fin m,
          (if xi ∈ Changed then (1 : ℝ) else 0) * qapWireWeight I xi.1 xi.2 := hcomb
    _ ≤ ∑ xi : Fin m × Fin m,
          (if xi ∈ Changed then (1 : ℝ) else 0) * qapWireWeightBound hm I := by
        refine Finset.sum_le_sum fun xi _ ↦ mul_le_mul_of_nonneg_left
          (qapWireWeight_le_bound hm I xi.1 xi.2) (by split_ifs <;> norm_num)
    _ = (Changed.card : ℝ) * qapWireWeightBound hm I := by
        rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ### Repaired Theorem 4.1 (`δ > 2 * M`) -/

/-- Strict domination of every invalid independent set by a valid repaired reduced QAP assignment
whenever `δ > 2 * qapWireWeightBound hm I`. -/
theorem qapCompiled_invalid_lt_valid {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {δ : ℝ} (hδ : 2 * qapWireWeightBound hm I < δ) {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ (qapCompiled hm I).vertexSet) (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)))
    (hinv : ¬ (qapCircuit hm I).IsValidAssignment ((qapCompiled hm I).wireAssignment S)) :
    ∃ a : WireId (qapCircuit hm I) → Bool,
      (qapCircuit hm I).IsValidAssignment a ∧
      (qapCompiled hm I).circuitWeight δ S <
        (qapCompiledK hm I : ℝ) * δ + (qapCircuit hm I).assignmentWeight a := by
  have hdef_pos : 1 ≤ qapTotalDeficit hm I S := by
    by_contra h0
    have hzero : qapTotalDeficit hm I S = 0 := by omega
    exact hinv (isValidAssignment_of_qapTotalDeficit_eq_zero hm I hSind hzero)
  obtain ⟨bStar, hbValid, hChanged_le⟩ := exists_repaired_reducedQAP hm I hSind
  have hbias := sum_qapTileBias_sub_reducedQAPWeight_le hm I hSind bStar
  have hdecomp := qapCompiled_circuitWeight_eq_deficit_add_bias hm I δ hS hSind
  let aStar := qapValidAssignOfReduced hm I bStar
  have haValid : (qapCircuit hm I).IsValidAssignment aStar :=
    qapValidAssignOfReduced_isValid hm I hbValid
  have haWeight : (qapCircuit hm I).assignmentWeight aStar = reducedQAPWeight I bStar := by
    rw [qapCircuit_assignmentWeight_of_valid hm I haValid,
      qapExtract_qapValidAssignOfReduced hm I bStar]
  refine ⟨aStar, haValid, ?_⟩
  rw [hdecomp, haWeight]
  have hM0 := qapWireWeightBound_nonneg hm I
  have hChR : ((Finset.univ.filter fun xi : Fin m × Fin m ↦
      1 ≤ qapWireDef hm I S xi ∨
      bStar xi ≠ qapLocalWVal hm I S ((m : ℤ), qapRow m xi.1 xi.2) .right).card : ℝ) ≤
      (2 * qapTotalDeficit hm I S : ℕ) := by exact_mod_cast hChanged_le
  have hdefR : (1 : ℝ) ≤ (qapTotalDeficit hm I S : ℝ) := by exact_mod_cast hdef_pos
  have hmul_le : ((Finset.univ.filter fun xi : Fin m × Fin m ↦
      1 ≤ qapWireDef hm I S xi ∨
      bStar xi ≠ qapLocalWVal hm I S ((m : ℤ), qapRow m xi.1 xi.2) .right).card : ℝ) *
        qapWireWeightBound hm I ≤
      2 * (qapTotalDeficit hm I S : ℝ) * qapWireWeightBound hm I := by
    calc _ ≤ ((2 * qapTotalDeficit hm I S : ℕ) : ℝ) * qapWireWeightBound hm I :=
          mul_le_mul_of_nonneg_right hChR hM0
      _ = 2 * (qapTotalDeficit hm I S : ℝ) * qapWireWeightBound hm I := by push_cast; ring
  have hstrict : (qapTotalDeficit hm I S : ℝ) * (2 * qapWireWeightBound hm I) <
      (qapTotalDeficit hm I S : ℝ) * δ :=
    mul_lt_mul_of_pos_left hδ (by linarith)
  linarith

/-- **Circuit-level MWIS correspondence under `δ > 2 * qapWireWeightBound hm I`**. -/
theorem qap_circuit_mwis_correspondence {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {δ : ℝ} (hδ : 2 * qapWireWeightBound hm I < δ) :
    Set.MapsTo (qapCompiled hm I).graphWireAssignment
      {S : Finset (qapCompiled hm I).vertexSet |
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S}
      {a : WireId (qapCircuit hm I) → Bool | IsOptimalCBOP (qapCircuit hm I).toCBOP a} ∧
    Set.SurjOn (qapCompiled hm I).graphWireAssignment
      {S : Finset (qapCompiled hm I).vertexSet |
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S}
      {a : WireId (qapCircuit hm I) → Bool | IsOptimalCBOP (qapCircuit hm I).toCBOP a} := by
  classical
  have hδpos : 0 < δ := by linarith [qapWireWeightBound_nonneg hm I]
  have hclosed := qapCircuit_isClosed hm I
  have hcorr := isCorrectCompilationWith_iff.mp (qapCompiled_isCorrect hm I)
  let G := qapCompiled hm I
  let C := qapCircuit hm I
  let lift : Finset (ℤ × ℤ) → Finset G.vertexSet := fun S ↦
    Finset.univ.filter fun v : G.vertexSet ↦ v.1 ∈ S
  have hlift_map : ∀ {S : Finset (ℤ × ℤ)}, S ⊆ G.vertexSet →
      (lift S).map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    intro S hS
    ext v
    simp only [lift, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hv ↦ ⟨⟨v, hS hv⟩, hv, rfl⟩⟩
  have hvalid_lift :
      ∀ {a : WireId C → Bool}, C.IsValidAssignment a →
        ∃ S : Finset G.vertexSet,
          G.graph.IsIndepSet (S : Set G.vertexSet) ∧
          G.graphWireAssignment S = a ∧
          subsetWeight (G.graphWeight δ) S =
            (qapCompiledK hm I : ℝ) * δ + C.assignmentWeight a := by
    intro a ha
    obtain ⟨S, hSsub, hSind, hSa, hSw⟩ := (hcorr.2.2 δ hδpos).1 a ha
    refine ⟨lift S, ?_, ?_, ?_⟩
    · rw [G.isIndepSet_graph_iff, hlift_map hSsub]; exact hSind
    · simp only [CompiledCircuit.graphWireAssignment_eq, hlift_map hSsub]; exact hSa
    · rw [G.subsetWeight_graphWeight, hlift_map hSsub,
        ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ S, hSw]
  have hmwis_valid :
      ∀ S : Finset G.vertexSet, IsMWIS G.graph (G.graphWeight δ) S →
        C.IsValidAssignment (G.graphWireAssignment S) := by
    intro S hSmwis
    rw [isMWIS_iff] at hSmwis
    by_contra hnot
    let T := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTsub : T ⊆ G.vertexSet := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
    have hTind : kingGraph.IsIndepSet (T : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff S).mp hSmwis.1
    obtain ⟨aStar, haValid, hlt⟩ := qapCompiled_invalid_lt_valid hm I hδ hTsub hTind
      (by simpa [CompiledCircuit.graphWireAssignment_eq] using hnot)
    obtain ⟨SStar, hSStar_ind, _, hSStar_w⟩ := hvalid_lift haValid
    have hle := hSmwis.2 SStar hSStar_ind
    have hSw : subsetWeight (G.graphWeight δ) S = G.circuitWeight δ T := by
      rw [G.subsetWeight_graphWeight, ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ T]
    linarith
  constructor
  · intro S hSmwis
    change IsMWIS G.graph (G.graphWeight δ) S at hSmwis
    change IsOptimalCBOP C.toCBOP (G.graphWireAssignment S)
    have haval : C.IsValidAssignment (G.graphWireAssignment S) := hmwis_valid S hSmwis
    rw [isMWIS_iff] at hSmwis
    refine isOptimalCBOP_iff.mpr ⟨(C.mem_toCBOP_valid_iff _).mpr haval, fun y hy ↦ ?_⟩
    rw [C.mem_toCBOP_valid_iff] at hy
    rw [C.toCBOP_weight, C.toCBOP_weight]
    obtain ⟨Sy, hSyind, _, hSyw⟩ := hvalid_lift hy
    have hle := hSmwis.2 Sy hSyind
    let T := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTsub : T ⊆ G.vertexSet := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
    have hTind : kingGraph.IsIndepSet (T : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff S).mp hSmwis.1
    have hSw_ub : subsetWeight (G.graphWeight δ) S ≤
        (qapCompiledK hm I : ℝ) * δ + C.assignmentWeight (G.graphWireAssignment S) := by
      rw [G.subsetWeight_graphWeight, ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ T,
        CompiledCircuit.graphWireAssignment_eq]
      exact ((hcorr.2.2 δ hδpos).2 T hTsub hTind).1
        (by simpa [CompiledCircuit.graphWireAssignment_eq] using haval)
    linarith
  · intro aStar haStar
    obtain ⟨haStar_val, haStar_max⟩ := isOptimalCBOP_iff.mp haStar
    rw [C.mem_toCBOP_valid_iff] at haStar_val
    obtain ⟨SStar, hSStar_ind, hSStar_a, hSStar_w⟩ := hvalid_lift haStar_val
    refine ⟨SStar, isMWIS_iff.mpr ⟨hSStar_ind, fun T hTind ↦ ?_⟩, hSStar_a⟩
    let T' := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT'sub : T' ⊆ G.vertexSet := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
    have hT'ind : kingGraph.IsIndepSet (T' : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff T).mp hTind
    rw [hSStar_w, G.subsetWeight_graphWeight,
      ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ T']
    by_cases hTv : C.IsValidAssignment (G.wireAssignment T')
    · have h1 := ((hcorr.2.2 δ hδpos).2 T' hT'sub hT'ind).1 hTv
      have h2 := haStar_max (G.wireAssignment T') ((C.mem_toCBOP_valid_iff _).mpr hTv)
      rw [C.toCBOP_weight, C.toCBOP_weight] at h2
      linarith
    · obtain ⟨aRep, haRep_val, hlt⟩ := qapCompiled_invalid_lt_valid hm I hδ hT'sub hT'ind hTv
      have h2 := haStar_max aRep ((C.mem_toCBOP_valid_iff _).mpr haRep_val)
      rw [C.toCBOP_weight, C.toCBOP_weight] at h2
      linarith

/-- **Repaired Theorem 4.1 (`thm:qap-reduction`, CBOP form)**: for any `m ≥ 1`, any
`(m + 1) × (m + 1)` QAP instance `I`, and any penalty `δ > 2 * qapWireWeightBound hm I`, the map
`qapGraphAssignment hm I` sends every MWIS of the unit-disk graph `(qapCompiled hm I).graph` to an
optimal solution of `canonicalQAPCBOP I`, and maps the set of all MWIS surjectively onto the set of
all optimal solutions of `canonicalQAPCBOP I`. -/
theorem qap_reduction_mwis_correspondence {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {δ : ℝ} (hδ : 2 * qapWireWeightBound hm I < δ) :
    Set.MapsTo (qapGraphAssignment hm I)
      {S : Finset (qapCompiled hm I).vertexSet |
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S}
      {a : Fin (m + 1) × Fin (m + 1) → Bool | IsOptimalCBOP (canonicalQAPCBOP I) a} ∧
    Set.SurjOn (qapGraphAssignment hm I)
      {S : Finset (qapCompiled hm I).vertexSet |
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S}
      {a : Fin (m + 1) × Fin (m + 1) → Bool | IsOptimalCBOP (canonicalQAPCBOP I) a} := by
  obtain ⟨hmaps, hsurj⟩ := qap_circuit_mwis_correspondence hm I hδ
  have henc := qapCircuit_encodes_canonicalQAP hm I
  constructor
  · intro S hS
    have hopt := hmaps hS
    change IsOptimalCBOP (qapCircuit hm I).toCBOP ((qapCompiled hm I).graphWireAssignment S) at hopt
    exact (henc.isOptimalCBOP_iff (isOptimalCBOP_iff.mp hopt).1).mp hopt
  · intro y hy
    obtain ⟨a, haOpt, rfl⟩ := henc.surjOn_optimal hy
    obtain ⟨S, hSMWIS, hSa⟩ := hsurj haOpt
    exact ⟨S, hSMWIS, by funext uv; rw [qapGraphAssignment_apply, hSa]; rfl⟩

/-- **Repaired Theorem 4.1 (`thm:qap-reduction`, permutation form)**: for any `m ≥ 1`, any
`(m + 1) × (m + 1)` QAP instance `I`, and any `δ > 2 * qapWireWeightBound hm I`:
1. `(qapCompiled hm I).graph` is a unit-disk graph;
2. every MWIS `S` of `(qapCompiled hm I).graph` at weight `(qapCompiled hm I).graphWeight δ`
   uniquely decodes to an optimal permutation `π : Equiv.Perm (Fin (m + 1))` of `I`;
3. every optimal permutation `π` of `I` is decoded from at least one MWIS `S`. -/
theorem qap_reduction_perm_correspondence {m : ℕ} (hm : 1 ≤ m) (I : QAPInstance (m + 1))
    {δ : ℝ} (hδ : 2 * qapWireWeightBound hm I < δ) :
    IsUnitDiskGraph (qapCompiled hm I).graph ∧
    (∀ S : Finset (qapCompiled hm I).vertexSet,
      IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S →
      ∃! π : Equiv.Perm (Fin (m + 1)),
        permToAssignment π = qapGraphAssignment hm I S ∧ IsOptimalQAP I π) ∧
    (∀ π : Equiv.Perm (Fin (m + 1)), IsOptimalQAP I π →
      ∃ S : Finset (qapCompiled hm I).vertexSet,
        IsMWIS (qapCompiled hm I).graph ((qapCompiled hm I).graphWeight δ) S ∧
        qapGraphAssignment hm I S = permToAssignment π) := by
  obtain ⟨hmaps, hsurj⟩ := qap_reduction_mwis_correspondence hm I hδ
  refine ⟨isUnitDiskGraph_qapGraph hm I, fun S hS ↦ ?_, fun π hπ ↦ ?_⟩
  · have hopt : IsOptimalCBOP (canonicalQAPCBOP I) (qapGraphAssignment hm I S) := hmaps hS
    have hval := (isOptimalCBOP_iff.mp hopt).1
    obtain ⟨π, hπeq, hπuniq⟩ := exists_perm_of_mem_canonicalQAPCBOP hval
    have hπopt : IsOptimalQAP I π :=
      (isOptimalCBOP_canonicalQAPCBOP_iff I π).mp (hπeq.symm ▸ hopt)
    exact ⟨π, ⟨hπeq, hπopt⟩, fun σ hσ ↦ hπuniq σ hσ.1⟩
  · have hopt : IsOptimalCBOP (canonicalQAPCBOP I) (permToAssignment π) :=
      (isOptimalCBOP_canonicalQAPCBOP_iff I π).mpr hπ
    obtain ⟨S, hSMWIS, hSeq⟩ := hsurj hopt
    exact ⟨S, hSMWIS, hSeq⟩

end Papers.arxiv_2505_00182

end
