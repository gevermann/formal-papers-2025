module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "An elementary question
   of Erdős and Graham", arXiv:2503.24201 (v1), https://arxiv.org/abs/2503.24201v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_24201/README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2503_24201.Intersection

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Conditional Sum-Product Lower Bound via Sum-Fiber Product Intersections

This module formalizes Section 4 (`\subsection{Conditional sum-product problem}`) of Norbert
Hegyvári, "An elementary question of Erdős and Graham" (`arXiv:2503.24201v1`).

## Main declarations

- `Papers.arxiv_2503_24201.hypergraph_order_bound` and
  `Papers.arxiv_2503_24201.card_vertexSet_ge_of_pair_inter_le`: the hypergraph incidence /
  codegree lower bound `|V| ≥ m * R ^ 2 / (R + (m - 1) * k)` (Lemma 4.2) for finite hypergraphs
  `H : Hypergraph V` whose edges each have size at least `R` and pairwise intersect in at most `k`
  vertices.
- `Papers.arxiv_2503_24201.sumFiber`, `Papers.arxiv_2503_24201.heavySums`, and
  `Papers.arxiv_2503_24201.prodFiber`: the additive representation fibers
  `B_k = {(a, a') ∈ A × A : a + a' = k}`, heavy sum indices `U`, and fiber product sets
  `C_k = {a * a' : (a, a') ∈ B_k} ⊆ A_k`.
- `Papers.arxiv_2503_24201.card_sumFiber_le_two_mul_card_prodFiber` and
  `Papers.arxiv_2503_24201.prodFiber_subset_A`: cardinality and containment properties linking
  `C_k` to `A_k`.
- `Papers.arxiv_2503_24201.conditional_sum_product_nat`,
  `Papers.arxiv_2503_24201.conditional_sum_product_int`, and
  `Papers.arxiv_2503_24201.exists_const_conditional_sum_product_int`: the conditional
  sum-product lower bound `max(|A + A|, |A * A|) ≫ n ^ (4 / 3 - 3 / (log log n) ^ (1 - c))` for
  `n`-element integer sets `A ⊂ [1, n ^ ((log log n) ^ c)]` (`0 < c < 1`, Statement 4.1).

## Source correspondence

Section 4 of `main.tex` (`arXiv:2503.24201v1`):
- Lemma 4.2: `hypergraph_order_bound`, `hypergraph_order_div_bound`,
  `card_vertexSet_ge_of_pair_inter_le`.
- Proof constructions `B_k`, `U_k`, `C_k` and fiber properties: `sumFiber`, `heavySums`,
  `prodFiber`, `eq_or_eq_swap_of_sum_eq_of_mul_eq`, `card_sumFiber_le_two_mul_card_prodFiber`,
  `prodFiber_subset_A`, `prodFiber_subset_mul_self`, `card_prodFiber_inter_le`.
- Statement 4.1: `conditional_sum_product_nat`, `conditional_sum_product_int`,
  `exists_const_conditional_sum_product_int`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2503_24201

/-! ### Hypergraph Incidence Lower Bound (Lemma 4.2) -/

section HypergraphBound

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hinner : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      calc
        ∑ j ∈ s, (f i - f j) ^ 2
            = ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _j ∈ s, (f i) ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma finset_hypergraph_quad_bound {V : Type*} [DecidableEq V]
    (V₀ : Finset V) (E₀ : Finset (Finset V)) (hE_ne : E₀.Nonempty)
    (hsub : ∀ e ∈ E₀, e ⊆ V₀) {R k : ℝ} (hR0 : 0 ≤ R) (hk0 : 0 ≤ k)
    (hcardR : ∀ e ∈ E₀, R ≤ (e.card : ℝ))
    (hinter : ∀ e ∈ E₀, ∀ e' ∈ E₀, e ≠ e' → ((e ∩ e').card : ℝ) ≤ k) :
    (E₀.card : ℝ) * R ^ 2 ≤ (V₀.card : ℝ) * (R + ((E₀.card : ℝ) - 1) * k) := by
  have hE_pos : 0 < E₀.card := Finset.card_pos.mpr hE_ne
  let deg : V → ℕ := fun v ↦ (E₀.filter fun e ↦ v ∈ e).card
  have hsum_deg : ∑ v ∈ V₀, deg v = ∑ e ∈ E₀, e.card := by
    simp_rw [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub e he),
      Finset.card_eq_sum_ones]
  have hsum_deg_sq : ∑ v ∈ V₀, (deg v) ^ 2 = ∑ e ∈ E₀, ∑ e' ∈ E₀, (e ∩ e').card := by
    have hsq : ∀ v ∈ V₀, (deg v) ^ 2 =
        ∑ e ∈ E₀, ∑ e' ∈ E₀, if v ∈ e ∧ v ∈ e' then 1 else 0 := by
      intro v _
      simp_rw [deg, sq, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have hfilt : (V₀.filter fun v ↦ v ∈ e ∧ v ∈ e') = e ∩ e' := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub e he h.1, h⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.card_eq_sum_ones]
  have hsplit_pairs : (∑ e ∈ E₀, ∑ e' ∈ E₀, ((e ∩ e').card : ℝ)) =
      (∑ e ∈ E₀, (e.card : ℝ)) +
        ∑ e ∈ E₀, ∑ e' ∈ E₀.erase e, ((e ∩ e').card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Finset.add_sum_erase E₀ _ he, Finset.inter_self]
  have hoff_bound :
      (∑ e ∈ E₀, ∑ e' ∈ E₀.erase e, ((e ∩ e').card : ℝ)) ≤
        (E₀.card : ℝ) * ((E₀.card : ℝ) - 1) * k := by
    have hinner : ∀ e ∈ E₀,
        (∑ e' ∈ E₀.erase e, ((e ∩ e').card : ℝ)) ≤ ((E₀.card : ℝ) - 1) * k := by
      intro e he
      calc
        (∑ e' ∈ E₀.erase e, ((e ∩ e').card : ℝ))
            ≤ ∑ _e' ∈ E₀.erase e, k := by
              refine Finset.sum_le_sum fun e' he' ↦ ?_
              obtain ⟨hne, he'E⟩ := Finset.mem_erase.mp he'
              exact hinter e he e' he'E hne.symm
        _ = ((E₀.erase e).card : ℝ) * k := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((E₀.card : ℝ) - 1) * k := by
              rw [Finset.card_erase_of_mem he, Nat.cast_sub hE_pos, Nat.cast_one]
    calc
      (∑ e ∈ E₀, ∑ e' ∈ E₀.erase e, ((e ∩ e').card : ℝ))
          ≤ ∑ _e ∈ E₀, ((E₀.card : ℝ) - 1) * k := Finset.sum_le_sum hinner
      _ = (E₀.card : ℝ) * ((E₀.card : ℝ) - 1) * k := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  set S : ℝ := ∑ e ∈ E₀, (e.card : ℝ)
  set m : ℝ := (E₀.card : ℝ)
  set Vcard : ℝ := (V₀.card : ℝ)
  set B : ℝ := m * (m - 1) * k
  have hm_ge1 : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 1 ≤ E₀.card by omega)
  have hm_pos : 0 < m := by linarith
  have hB_nonneg : 0 ≤ B := mul_nonneg (mul_nonneg hm_pos.le (by linarith)) hk0
  have hS_ge : m * R ≤ S := by
    calc
      m * R = ∑ _e ∈ E₀, R := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ E₀, (e.card : ℝ) := Finset.sum_le_sum hcardR
      _ = S := rfl
  have hCS : S ^ 2 ≤ Vcard * (S + B) := by
    have h1 : (∑ v ∈ V₀, (deg v : ℝ)) ^ 2 ≤ Vcard * ∑ v ∈ V₀, (deg v : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq_real V₀ (fun v ↦ (deg v : ℝ))
    have hdeg_eq : (∑ v ∈ V₀, (deg v : ℝ)) = S := by
      dsimp [S]
      exact_mod_cast hsum_deg
    have hdeg_sq_eq : (∑ v ∈ V₀, (deg v : ℝ) ^ 2) =
        S + ∑ e ∈ E₀, ∑ e' ∈ E₀.erase e, ((e ∩ e').card : ℝ) := by
      have hcast : (∑ v ∈ V₀, (deg v : ℝ) ^ 2) =
          ∑ e ∈ E₀, ∑ e' ∈ E₀, ((e ∩ e').card : ℝ) := by exact_mod_cast hsum_deg_sq
      rw [hcast, hsplit_pairs]
    rw [hdeg_eq, hdeg_sq_eq] at h1
    have hV_nonneg : 0 ≤ Vcard := Nat.cast_nonneg _
    nlinarith
  have hmono : (m * R) ^ 2 * (S + B) ≤ S ^ 2 * (m * R + B) := by
    have hdiff : S ^ 2 * (m * R + B) - (m * R) ^ 2 * (S + B) =
        (S - m * R) * (S * (m * R) + B * (S + m * R)) := by ring
    have h1 : 0 ≤ S - m * R := sub_nonneg.mpr hS_ge
    have h2 : 0 ≤ m * R := mul_nonneg hm_pos.le hR0
    have h3 : 0 ≤ S := h2.trans hS_ge
    have h4 : 0 ≤ S * (m * R) + B * (S + m * R) :=
      add_nonneg (mul_nonneg h3 h2) (mul_nonneg hB_nonneg (add_nonneg h3 h2))
    linarith [mul_nonneg h1 h4]
  by_cases hSB : S + B = 0
  · have hmR_zero : m * R = 0 := by
      have h2 : 0 ≤ m * R := mul_nonneg hm_pos.le hR0
      linarith
    have hR_zero : R = 0 := (mul_eq_zero.mp hmR_zero).resolve_left hm_pos.ne'
    have hV_nonneg : 0 ≤ Vcard := Nat.cast_nonneg _
    have hmk_nonneg : 0 ≤ (m - 1) * k := mul_nonneg (by linarith) hk0
    simpa [hR_zero] using mul_nonneg hV_nonneg hmk_nonneg
  · have hSB_pos : 0 < S + B := by
      have h2 : 0 ≤ m * R := mul_nonneg hm_pos.le hR0
      have h3 : 0 ≤ S := h2.trans hS_ge
      exact lt_of_le_of_ne (add_nonneg h3 hB_nonneg) (Ne.symm hSB)
    have hcancel : (m * R) ^ 2 ≤ Vcard * (m * R + B) := by
      nlinarith [mul_le_mul_of_nonneg_right hCS (show 0 ≤ m * R + B by positivity)]
    have hfactor : m * (m * R ^ 2) ≤ m * (Vcard * (R + (m - 1) * k)) := by
      have hl : m * (m * R ^ 2) = (m * R) ^ 2 := by ring
      have hr : m * (Vcard * (R + (m - 1) * k)) = Vcard * (m * R + B) := by
        dsimp [B]; ring
      linarith
    exact le_of_mul_le_mul_left hfactor hm_pos

/-- **Hypergraph incidence / codegree lower bound (Lemma 4.2)**: if `H : Hypergraph V` is a
nonempty finite hypergraph in which every edge has cardinality at least `R ≥ 0` and any two
distinct edges intersect in at most `k ≥ 0` vertices, then
`H.size * R ^ 2 ≤ H.order * (R + (H.size - 1) * k)`. -/
theorem hypergraph_order_bound {V : Type*} (H : Hypergraph V)
    (hV : H.vertexSet.Finite) (hE : H.edgeSet.Finite) (hE_ne : H.edgeSet.Nonempty)
    {R k : ℝ} (hR0 : 0 ≤ R) (hk0 : 0 ≤ k)
    (hcardR : ∀ e ∈ H.edgeSet, R ≤ (e.ncard : ℝ))
    (hinter : ∀ e ∈ H.edgeSet, ∀ e' ∈ H.edgeSet, e ≠ e' → ((e ∩ e').ncard : ℝ) ≤ k) :
    (H.size : ℝ) * R ^ 2 ≤ (H.order : ℝ) * (R + ((H.size : ℝ) - 1) * k) := by
  classical
  let V₀ : Finset V := hV.toFinset
  let toFin : Set V → Finset V := fun e ↦
    if he : e ∈ H.edgeSet then
      (hV.subset (H.subset_vertexSet_of_mem_edgeSet' he)).toFinset
    else ∅
  have htoFin_coe : ∀ e ∈ H.edgeSet, (toFin e : Set V) = e := by
    intro e he
    simp [toFin, he]
  let E₀ : Finset (Finset V) := hE.toFinset.image toFin
  have hE₀_ne : E₀.Nonempty := by
    obtain ⟨e, he⟩ := hE_ne
    exact ⟨toFin e, Finset.mem_image.mpr ⟨e, hE.mem_toFinset.mpr he, rfl⟩⟩
  have hinj : Set.InjOn toFin (hE.toFinset : Set (Set V)) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at he₁ he₂
    rw [← htoFin_coe e₁ he₁, ← htoFin_coe e₂ he₂, heq]
  have hE₀_card : E₀.card = H.size := by
    rw [Finset.card_image_of_injOn hinj, Hypergraph.size_def, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset hE]
  have hV₀_card : V₀.card = H.order := by
    rw [Hypergraph.order_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset hV]
  rw [← hE₀_card, ← hV₀_card]
  refine finset_hypergraph_quad_bound V₀ E₀ hE₀_ne ?_ hR0 hk0 ?_ ?_
  · intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    rw [Set.Finite.mem_toFinset] at he
    intro v hv
    rw [← Finset.mem_coe, htoFin_coe e he] at hv
    exact hV.mem_toFinset.mpr (H.subset_vertexSet_of_mem_edgeSet' he hv)
  · intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    rw [Set.Finite.mem_toFinset] at he
    have hnc : (toFin e).card = e.ncard := by
      rw [← Set.ncard_coe_finset, htoFin_coe e he]
    rw [hnc]
    exact hcardR e he
  · intro f hf f' hf' hne
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hf'
    rw [Set.Finite.mem_toFinset] at he he'
    have hee' : e ≠ e' := fun h ↦ hne (congrArg toFin h)
    have hnc : (toFin e ∩ toFin e').card = (e ∩ e').ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_inter, htoFin_coe e he, htoFin_coe e' he']
    rw [hnc]
    exact hinter e he e' he' hee'

/-- Division form of `hypergraph_order_bound` (Lemma 4.2): when `0 < R + (H.size - 1) * k`,
`H.size * R ^ 2 / (R + (H.size - 1) * k) ≤ H.order`. -/
theorem hypergraph_order_div_bound {V : Type*} (H : Hypergraph V)
    (hV : H.vertexSet.Finite) (hE : H.edgeSet.Finite) (hE_ne : H.edgeSet.Nonempty)
    {R k : ℝ} (hR0 : 0 ≤ R) (hk0 : 0 ≤ k)
    (hden : 0 < R + ((H.size : ℝ) - 1) * k)
    (hcardR : ∀ e ∈ H.edgeSet, R ≤ (e.ncard : ℝ))
    (hinter : ∀ e ∈ H.edgeSet, ∀ e' ∈ H.edgeSet, e ≠ e' → ((e ∩ e').ncard : ℝ) ≤ k) :
    (H.size : ℝ) * R ^ 2 / (R + ((H.size : ℝ) - 1) * k) ≤ (H.order : ℝ) := by
  rw [div_le_iff₀ hden]
  exact hypergraph_order_bound H hV hE hE_ne hR0 hk0 hcardR hinter

/-- Finset specialization of Lemma 4.2: for a nonempty finite family `E` of subsets of `V₀` in
which each `e ∈ E` has `R ≤ e.card` and any distinct `e, e' ∈ E` satisfy `(e ∩ e').card ≤ k`,
`E.card * R ^ 2 / (R + (E.card - 1) * k) ≤ V₀.card`. -/
theorem card_vertexSet_ge_of_pair_inter_le {V : Type*} [DecidableEq V]
    (V₀ : Finset V) (E : Finset (Finset V)) (hE_ne : E.Nonempty)
    (hsub : ∀ e ∈ E, e ⊆ V₀) {R k : ℝ} (hR0 : 0 ≤ R) (hk0 : 0 ≤ k)
    (hden : 0 < R + ((E.card : ℝ) - 1) * k)
    (hcardR : ∀ e ∈ E, R ≤ (e.card : ℝ))
    (hinter : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ((e ∩ e').card : ℝ) ≤ k) :
    (E.card : ℝ) * R ^ 2 / (R + ((E.card : ℝ) - 1) * k) ≤ (V₀.card : ℝ) := by
  rw [div_le_iff₀ hden]
  exact finset_hypergraph_quad_bound V₀ E hE_ne hsub hR0 hk0 hcardR hinter

end HypergraphBound

/-! ### Sum Fibers, Heavy Sums, and Fiber Product Sets -/

section SumProductFibers

/-- The additive representation fiber `B_k = {(a, a') ∈ A × A : a + a' = k}`. -/
def sumFiber (S : Finset ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p ↦ p.1 + p.2 = k

/-- Definitional equality for `sumFiber`. -/
theorem sumFiber_def (S : Finset ℕ) (k : ℕ) :
    sumFiber S k = (S ×ˢ S).filter fun p ↦ p.1 + p.2 = k := rfl

/-- Membership characterization for `sumFiber S k`. -/
@[simp, grind =]
theorem mem_sumFiber {S : Finset ℕ} {k : ℕ} {p : ℕ × ℕ} :
    p ∈ sumFiber S k ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 + p.2 = k := by
  simp [sumFiber, and_assoc]

/-- Each additive representation fiber `sumFiber S k` has cardinality at most `S.card`. -/
theorem card_sumFiber_le (S : Finset ℕ) (k : ℕ) : (sumFiber S k).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (mem_sumFiber.mp hp).1
  · intro p hp q hq hpq
    have hp' := mem_sumFiber.mp hp
    have hq' := mem_sumFiber.mp hq
    exact Prod.ext hpq (by omega)

/-- Partition identity: summing `(sumFiber S k).card` over `k ∈ S + S` equals `S.card ^ 2`. -/
theorem sum_card_sumFiber_eq (S : Finset ℕ) :
    ∑ k ∈ S + S, (sumFiber S k).card = S.card ^ 2 := by
  have hmaps : ∀ p ∈ S ×ˢ S, p.1 + p.2 ∈ S + S := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact Finset.add_mem_add hp1 hp2
  rw [sq, ← Finset.card_product, Finset.card_eq_sum_card_fiberwise hmaps]
  rfl

/-- Heavy sum indices `U = {k ∈ S + S : θ < (sumFiber S k).card}`. -/
noncomputable def heavySums (S : Finset ℕ) (θ : ℝ) : Finset ℕ :=
  (S + S).filter fun k ↦ θ < ((sumFiber S k).card : ℝ)

/-- Definitional equality for `heavySums`. -/
theorem heavySums_def (S : Finset ℕ) (θ : ℝ) :
    heavySums S θ = (S + S).filter fun k ↦ θ < ((sumFiber S k).card : ℝ) := rfl

/-- Membership characterization for `heavySums S θ`. -/
@[simp, grind =]
theorem mem_heavySums {S : Finset ℕ} {θ : ℝ} {k : ℕ} :
    k ∈ heavySums S θ ↔ k ∈ S + S ∧ θ < ((sumFiber S k).card : ℝ) := by
  simp [heavySums]

/-- Pigeonhole lower bound on the number of heavy sum indices: for a nonempty `S : Finset ℕ`,
if `((S + S).card : ℝ) ≤ T_bound` and `θ * T_bound ≤ ((S.card : ℝ) ^ 2) / 2` with `0 ≤ θ`, then
`(S.card : ℝ) / 2 < ((heavySums S θ).card : ℝ)`. -/
theorem card_heavySums_gt_half {S : Finset ℕ} (hS_ne : S.Nonempty) {θ T_bound : ℝ} (hθ : 0 ≤ θ)
    (hT : ((S + S).card : ℝ) ≤ T_bound) (hprod : θ * T_bound ≤ ((S.card : ℝ) ^ 2) / 2) :
    (S.card : ℝ) / 2 < ((heavySums S θ).card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  have hpart : ((S.card : ℝ) ^ 2) =
      (∑ k ∈ heavySums S θ, ((sumFiber S k).card : ℝ)) +
        ∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ) := by
    have hnat : S.card ^ 2 =
        (∑ k ∈ heavySums S θ, (sumFiber S k).card) +
          ∑ k ∈ (S + S) \ heavySums S θ, (sumFiber S k).card := by
      have hsub : heavySums S θ ⊆ S + S :=
        Finset.filter_subset (fun k ↦ θ < ((sumFiber S k).card : ℝ)) (S + S)
      rw [← sum_card_sumFiber_eq S, ← Finset.sum_sdiff hsub, add_comm]
    exact_mod_cast hnat
  have hheavy_gt : ((S.card : ℝ) ^ 2) / 2 <
      ∑ k ∈ heavySums S θ, ((sumFiber S k).card : ℝ) := by
    have hsq_pos : 0 < ((S.card : ℝ) ^ 2) / 2 := by positivity
    rcases (heavySums S θ).eq_empty_or_nonempty with hU_emp | hU_ne
    · have hlight_le : (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ)) ≤
          ((S.card : ℝ) ^ 2) / 2 := by
        have h1 : (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ)) ≤
            ∑ _k ∈ (S + S) \ heavySums S θ, θ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_sdiff, mem_heavySums] at hk
          exact not_lt.mp fun hlt ↦ hk.2 ⟨hk.1, hlt⟩
        have h2 : (((S + S) \ heavySums S θ).card : ℝ) ≤ ((S + S).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        calc
          (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ))
              ≤ (((S + S) \ heavySums S θ).card : ℝ) * θ := by
                rwa [Finset.sum_const, nsmul_eq_mul] at h1
          _ ≤ ((S + S).card : ℝ) * θ := mul_le_mul_of_nonneg_right h2 hθ
          _ ≤ T_bound * θ := mul_le_mul_of_nonneg_right hT hθ
          _ = θ * T_bound := mul_comm _ _
          _ ≤ ((S.card : ℝ) ^ 2) / 2 := hprod
      rw [hU_emp, Finset.sum_empty, zero_add] at hpart
      rw [hU_emp] at hlight_le
      linarith
    · have hlight_lt : (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ)) <
          ((S.card : ℝ) ^ 2) / 2 := by
        have h1 : (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ)) ≤
            ∑ _k ∈ (S + S) \ heavySums S θ, θ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_sdiff, mem_heavySums] at hk
          exact not_lt.mp fun hlt ↦ hk.2 ⟨hk.1, hlt⟩
        have hsub : heavySums S θ ⊆ S + S :=
          Finset.filter_subset (fun k ↦ θ < ((sumFiber S k).card : ℝ)) (S + S)
        have hcard_lt_nat : ((S + S) \ heavySums S θ).card < (S + S).card := by
          rw [Finset.card_sdiff_of_subset hsub]
          exact Nat.sub_lt (Finset.card_pos.mpr (hU_ne.mono hsub)) (Finset.card_pos.mpr hU_ne)
        have h2 : (((S + S) \ heavySums S θ).card : ℝ) < ((S + S).card : ℝ) := by
          exact_mod_cast hcard_lt_nat
        have h1' : (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ)) ≤
            (((S + S) \ heavySums S θ).card : ℝ) * θ := by
          rwa [Finset.sum_const, nsmul_eq_mul] at h1
        rcases eq_or_lt_of_le hθ with rfl | hθ_pos
        · simp at h1'
          linarith
        · calc
            (∑ k ∈ (S + S) \ heavySums S θ, ((sumFiber S k).card : ℝ))
                ≤ (((S + S) \ heavySums S θ).card : ℝ) * θ := h1'
            _ < ((S + S).card : ℝ) * θ := mul_lt_mul_of_pos_right h2 hθ_pos
            _ ≤ T_bound * θ := mul_le_mul_of_nonneg_right hT hθ_pos.le
            _ = θ * T_bound := mul_comm _ _
            _ ≤ ((S.card : ℝ) ^ 2) / 2 := hprod
      linarith
  have hheavy_ub : (∑ k ∈ heavySums S θ, ((sumFiber S k).card : ℝ)) ≤
      ((heavySums S θ).card : ℝ) * (S.card : ℝ) := by
    calc
      (∑ k ∈ heavySums S θ, ((sumFiber S k).card : ℝ))
          ≤ ∑ _k ∈ heavySums S θ, (S.card : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by exact_mod_cast card_sumFiber_le S k
      _ = ((heavySums S θ).card : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmul_gt : ((S.card : ℝ) / 2) * (S.card : ℝ) <
      ((heavySums S θ).card : ℝ) * (S.card : ℝ) := by
    have hl : ((S.card : ℝ) / 2) * (S.card : ℝ) = ((S.card : ℝ) ^ 2) / 2 := by ring
    linarith
  exact lt_of_mul_lt_mul_right hmul_gt hS_pos.le

/-- The product set `C_k = {a * a' : (a, a') ∈ B_k}` associated to the additive fiber `B_k`. -/
def prodFiber (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (sumFiber S k).image fun p ↦ p.1 * p.2

/-- Definitional equality for `prodFiber`. -/
theorem prodFiber_def (S : Finset ℕ) (k : ℕ) :
    prodFiber S k = (sumFiber S k).image fun p ↦ p.1 * p.2 := rfl

/-- Membership characterization for `prodFiber S k`. -/
@[simp, grind =]
theorem mem_prodFiber {S : Finset ℕ} {k x : ℕ} :
    x ∈ prodFiber S k ↔ ∃ a ∈ S, ∃ b ∈ S, a + b = k ∧ a * b = x := by
  simp only [prodFiber, Finset.mem_image, mem_sumFiber, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hsum⟩, hprod⟩
    exact ⟨a, ha, b, hb, hsum, hprod⟩
  · rintro ⟨a, ha, b, hb, hsum, hprod⟩
    exact ⟨a, b, ⟨ha, hb, hsum⟩, hprod⟩

/-- Vieta uniqueness up to swap: two pairs with the same sum and product coincide up to order. -/
theorem eq_or_eq_swap_of_sum_eq_of_mul_eq {a b c d : ℕ}
    (hsum : a + b = c + d) (hmul : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hroot : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    have hs : (a : ℤ) + b = c + d := by exact_mod_cast hsum
    have hp : (a : ℤ) * b = c * d := by exact_mod_cast hmul
    nlinarith
  rcases mul_eq_zero.mp hroot with h1 | h2
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- At most two ordered pairs in `sumFiber S k` have the same product, so
`(sumFiber S k).card ≤ 2 * (prodFiber S k).card`. -/
theorem card_sumFiber_le_two_mul_card_prodFiber (S : Finset ℕ) (k : ℕ) :
    (sumFiber S k).card ≤ 2 * (prodFiber S k).card := by
  have hmaps : ∀ p ∈ sumFiber S k, p.1 * p.2 ∈ prodFiber S k := fun p hp ↦
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, mul_comm 2]
  refine (Finset.sum_le_card_nsmul (prodFiber S k) _ 2 fun x hx ↦ ?_).trans_eq (smul_eq_mul _ _)
  obtain ⟨a, ha, b, hb, hsum, rfl⟩ := mem_prodFiber.mp hx
  have hsub : ((sumFiber S k).filter fun p ↦ p.1 * p.2 = a * b) ⊆ {(a, b), (b, a)} := by
    intro p hp
    rw [Finset.mem_filter, mem_sumFiber] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_eq_swap_of_sum_eq_of_mul_eq (hp.1.2.2.trans hsum.symm) hp.2 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- For `S ⊆ [1, ∞)`, every fiber product set `prodFiber S k` is contained in `A k`. -/
theorem prodFiber_subset_A {S : Finset ℕ} (hS1 : ∀ a ∈ S, 1 ≤ a) (k : ℕ) :
    prodFiber S k ⊆ A k := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := mem_prodFiber.mp hx
  rw [mem_A]
  have ha1 : 1 ≤ a := hS1 a ha
  have hb1 : 1 ≤ b := hS1 b hb
  refine ⟨a, ha1, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]

/-- Every fiber product set `prodFiber S k` is contained in the product set `S * S`. -/
theorem prodFiber_subset_mul_self (S : Finset ℕ) (k : ℕ) :
    prodFiber S k ⊆ S * S := by
  intro x hx
  obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_prodFiber.mp hx
  exact Finset.mul_mem_mul ha hb

/-- For `S ⊆ [1, ∞)`, pairwise intersections of fiber product sets satisfy
`(prodFiber S k ∩ prodFiber S j).card ≤ (A k ∩ A j).card`. -/
theorem card_prodFiber_inter_le {S : Finset ℕ} (hS1 : ∀ a ∈ S, 1 ≤ a) (k j : ℕ) :
    (prodFiber S k ∩ prodFiber S j).card ≤ (A k ∩ A j).card :=
  Finset.card_le_card
    (Finset.inter_subset_inter (prodFiber_subset_A hS1 k) (prodFiber_subset_A hS1 j))

end SumProductFibers

/-! ### Conditional Sum-Product Lower Bound (Statement 4.1) -/

section ConditionalSumProduct

private lemma exp_ge_sq_div_two {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ Real.exp y := by
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at hsum
  norm_num at hsum
  linarith

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

private lemma tendsto_rpow_log_log_natCast_atTop {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ α) Filter.atTop Filter.atTop :=
  (_root_.tendsto_rpow_atTop hα).comp tendsto_log_log_natCast_atTop

private lemma tendsto_rpow_log_div_rpow_log_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (1 - c)))
      Filter.atTop Filter.atTop := by
  have hexp_atTop : Filter.Tendsto
      (fun n : ℕ ↦ ((2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (1 - c)) * Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_log_log_natCast_atTop
    filter_upwards [tendsto_log_log_natCast_atTop.eventually (Filter.eventually_ge_atTop 2)]
      with n hn
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have hpow_le : (Real.log (Real.log (n : ℝ))) ^ (1 - c) ≤ Real.log (Real.log (n : ℝ)) := by
      calc
        (Real.log (Real.log (n : ℝ))) ^ (1 - c)
            ≤ (Real.log (Real.log (n : ℝ))) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.log (Real.log (n : ℝ)) := Real.rpow_one _
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      by_contra hle
      have hnonpos : Real.log (Real.log (n : ℝ)) ≤ 0 :=
        Real.log_nonpos (by positivity) (by linarith [not_lt.mp hle])
      linarith
    have hexp_lb : (Real.log (Real.log (n : ℝ))) ^ 2 / 2 ≤ Real.log (n : ℝ) := by
      calc
        (Real.log (Real.log (n : ℝ))) ^ 2 / 2
            ≤ Real.exp (Real.log (Real.log (n : ℝ))) := exp_ge_sq_div_two hll_pos.le
        _ = Real.log (n : ℝ) := Real.exp_log hlog_pos
    have hpow_pos : 0 < (Real.log (Real.log (n : ℝ))) ^ (1 - c) := Real.rpow_pos_of_pos hll_pos _
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
    nlinarith
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Real.tendsto_exp_atTop.comp hexp_atTop)
  filter_upwards [tendsto_log_natCast_atTop.eventually (Filter.eventually_gt_atTop 0)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    simp [hn0] at hn
  dsimp [Function.comp]
  rw [Real.rpow_def_of_pos hn_pos, mul_comm]

private lemma exp_exp_one_lt_sixteen' : Real.exp (Real.exp 1) < 16 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have hexp_lt : Real.exp 1 < Real.log 16 := by linarith
  calc
    Real.exp (Real.exp 1) < Real.exp (Real.log 16) := Real.exp_strictMono hexp_lt
    _ = 16 := Real.exp_log (by norm_num)

private lemma div_log_mono_of_exp_one_le' {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlog_u_ge : 1 ≤ Real.log u := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) hu
  have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge
  have hlog_v_pos : 0 < Real.log v := hlog_u_pos.trans_le (Real.log_le_log hu_pos huv)
  have hsub : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hsub
  have hu_mul : u * (Real.log v - Real.log u) ≤ v - u := by
    calc
      u * (Real.log v - Real.log u) ≤ u * (v / u - 1) :=
        mul_le_mul_of_nonneg_left hsub hu_pos.le
      _ = v - u := by field_simp [hu_pos.ne']
  have hv_sub_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
  have hbound : u * Real.log v - u * Real.log u ≤ (v - u) * Real.log u := by
    calc
      u * Real.log v - u * Real.log u = u * (Real.log v - Real.log u) := by ring
      _ ≤ v - u := hu_mul
      _ ≤ (v - u) * Real.log u := le_mul_of_one_le_right hv_sub_nonneg hlog_u_ge
  have hcross : u * Real.log v ≤ v * Real.log u := by linarith
  exact (div_le_div_iff₀ hlog_u_pos hlog_v_pos).mpr hcross

private lemma log_div_log_log_mono_of_sixteen_le' {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have hlog_x_ge : Real.exp 1 ≤ Real.log x := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (exp_exp_one_lt_sixteen'.le.trans hx)
  exact div_log_mono_of_exp_one_le' hlog_x_ge (Real.log_le_log hx_pos hxy)

private lemma prodFiber_inter_bound_eventually {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ N : ℕ, ∀ S : Finset ℕ, N < S.card →
      (∀ a ∈ S, 1 ≤ a ∧ (a : ℝ) ≤ (S.card : ℝ) ^ ((Real.log (Real.log (S.card : ℝ))) ^ c)) →
      ∀ k ∈ S + S, ∀ j ∈ S + S, k ≠ j →
        ((prodFiber S k ∩ prodFiber S j).card : ℝ) ≤
          (S.card : ℝ) ^ ((2 : ℝ) / (Real.log (Real.log (S.card : ℝ))) ^ (1 - c)) := by
  obtain ⟨N₁, hN₁⟩ := card_inter_A_lt_rpow (by norm_num : (0 : ℝ) < 1 / 10)
  let N_thr : ℕ := max 16 N₁
  obtain ⟨M₁, hM₁⟩ :=
    Filter.eventually_atTop.mp
      (tendsto_log_log_natCast_atTop.eventually (Filter.eventually_ge_atTop 4))
  obtain ⟨M₂, hM₂⟩ :=
    Filter.eventually_atTop.mp
      ((tendsto_rpow_log_log_natCast_atTop hc0).eventually (Filter.eventually_ge_atTop 20))
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_log_div_rpow_log_log hc0 hc1).eventually
      (Filter.eventually_ge_atTop (N_thr : ℝ)))
  refine ⟨max 16 (max M₁ (max M₂ M₃)), fun S hn hS k hk j hj hkj ↦ ?_⟩
  set n : ℕ := S.card
  set L : ℝ := Real.log (Real.log (n : ℝ))
  have hn16 : 16 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hL_ge4 : 4 ≤ L := hM₁ n (by omega)
  have hLc_ge20 : 20 ≤ L ^ c := hM₂ n (by omega)
  have hK_ge_N : (N_thr : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / L ^ (1 - c)) := hM₃ n (by omega)
  have hlogn_gt2 : 2 < Real.log (n : ℝ) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    calc
      (2 : ℝ) < 4 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; ring
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn16)
  have hS1 : ∀ a ∈ S, 1 ≤ a := fun a ha ↦ (hS a ha).1
  have hsum_range : ∀ s ∈ S + S, 2 ≤ s ∧ (s : ℝ) ≤ 2 * (n : ℝ) ^ (L ^ c) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    refine ⟨by have := hS1 a ha; have := hS1 b hb; omega, ?_⟩
    have ha_le := (hS a ha).2
    have hb_le := (hS b hb).2
    push_cast
    linarith
  suffices hord : ∀ {r m : ℕ}, r ∈ S + S → m ∈ S + S → r < m →
      ((prodFiber S r ∩ prodFiber S m).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / L ^ (1 - c)) by
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · exact hord hk hj hlt
    · rw [Finset.inter_comm]
      exact hord hj hk hgt
  intro r m hr hm hrm
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) ^ (L ^ c) := (hsum_range m hm).2
  by_cases hrN : r ≤ N_thr
  · have h1 : ((prodFiber S r ∩ prodFiber S m).card : ℝ) ≤ (r : ℝ) := by
      have hcard : (prodFiber S r ∩ prodFiber S m).card ≤ r := by
        calc
          (prodFiber S r ∩ prodFiber S m).card
              ≤ (prodFiber S r).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ (A r).card := Finset.card_le_card (prodFiber_subset_A hS1 r)
          _ = r / 2 := card_A_eq_div_two r
          _ ≤ r := Nat.div_le_self r 2
      exact_mod_cast hcard
    exact h1.trans ((by exact_mod_cast hrN : (r : ℝ) ≤ (N_thr : ℝ)).trans hK_ge_N)
  · have hr_gt_N : N_thr < r := Nat.lt_of_not_ge hrN
    have hr_gt_N₁ : N₁ < r := lt_of_le_of_lt (le_max_right 16 N₁) hr_gt_N
    have hm_gt16 : 16 < m := (lt_of_le_of_lt (le_max_left 16 N₁) hr_gt_N).trans hrm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hcor := hN₁ (n := r) (m := m) hr_gt_N₁ hrm
    have hcard_lt : ((prodFiber S r ∩ prodFiber S m).card : ℝ) <
        (m : ℝ) ^ ((2 + 1 / 10 : ℝ) * Real.log 2 / Real.log (Real.log (m : ℝ))) := by
      have hle : ((prodFiber S r ∩ prodFiber S m).card : ℝ) ≤ ((A r ∩ A m).card : ℝ) := by
        exact_mod_cast card_prodFiber_inter_le hS1 r m
      exact hle.trans_lt hcor
    let Y : ℝ := 2 * (n : ℝ) ^ (L ^ c)
    have hY_ge16 : 16 ≤ Y := by
      have hpow_ge1 : 1 ≤ (n : ℝ) ^ (L ^ c) := Real.one_le_rpow hn_ge1 (by linarith)
      have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (L ^ c) := by
        calc
          (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (L ^ c) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      dsimp [Y]
      linarith
    have hmono : Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) ≤
        Real.log Y / Real.log (Real.log Y) :=
      log_div_log_log_mono_of_sixteen_le' (by exact_mod_cast hm_gt16.le) hm_le
    have hY_ge_n : (n : ℝ) ≤ Y := by
      have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ (L ^ c) := by
        calc
          (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (n : ℝ) ^ (L ^ c) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hpow_nonneg : 0 ≤ (n : ℝ) ^ (L ^ c) := by positivity
      dsimp [Y]
      linarith
    have hlogY_ge : Real.log (n : ℝ) ≤ Real.log Y := Real.log_le_log hn_pos hY_ge_n
    have hllY_ge_L : L ≤ Real.log (Real.log Y) := Real.log_le_log (by linarith) hlogY_ge
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h := Real.log_two_lt_d9
      linarith
    have hlogY_ub : Real.log Y ≤ (21 / 20 : ℝ) * (L ^ c * Real.log (n : ℝ)) := by
      dsimp [Y]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos]
      nlinarith
    have hL_split : L ^ c / L = 1 / L ^ (1 - c) := by
      have hL_pos : 0 < L := by linarith
      have hprod : L ^ c * L ^ (1 - c) = L := by
        rw [← Real.rpow_add hL_pos]
        norm_num
      have hLc_ne : L ^ c ≠ 0 := (Real.rpow_pos_of_pos hL_pos c).ne'
      have hL1c_ne : L ^ (1 - c) ≠ 0 := (Real.rpow_pos_of_pos hL_pos (1 - c)).ne'
      field_simp [hL_pos.ne', hLc_ne, hL1c_ne]
      linarith
    have hexp_le :
        ((2 + 1 / 10 : ℝ) * Real.log 2 / Real.log (Real.log (m : ℝ))) * Real.log (m : ℝ) ≤
          ((2 : ℝ) / L ^ (1 - c)) * Real.log (n : ℝ) := by
      have h1 : (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) ≤
          ((21 / 20 : ℝ) * (L ^ c * Real.log (n : ℝ))) / L := by
        calc
          Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
              ≤ Real.log Y / Real.log (Real.log Y) := hmono
          _ ≤ ((21 / 20 : ℝ) * (L ^ c * Real.log (n : ℝ))) / L :=
              div_le_div₀ (by positivity) hlogY_ub (by linarith) hllY_ge_L
      have h2 : ((2 + 1 / 10 : ℝ) * Real.log 2 / Real.log (Real.log (m : ℝ))) * Real.log (m : ℝ) =
          ((2 + 1 / 10 : ℝ) * Real.log 2) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by
        ring
      have h3 : ((2 + 1 / 10 : ℝ) * Real.log 2) *
            (((21 / 20 : ℝ) * (L ^ c * Real.log (n : ℝ))) / L) =
          ((441 / 200 : ℝ) * Real.log 2) * (L ^ c / L) * Real.log (n : ℝ) := by ring
      have hconst : (441 / 200 : ℝ) * Real.log 2 ≤ 2 := by
        have h := Real.log_two_lt_d9
        linarith
      have htail_nonneg : 0 ≤ (1 / L ^ (1 - c)) * Real.log (n : ℝ) := by positivity
      calc
        ((2 + 1 / 10 : ℝ) * Real.log 2 / Real.log (Real.log (m : ℝ))) * Real.log (m : ℝ)
            = ((2 + 1 / 10 : ℝ) * Real.log 2) *
                (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := h2
        _ ≤ ((2 + 1 / 10 : ℝ) * Real.log 2) *
              (((21 / 20 : ℝ) * (L ^ c * Real.log (n : ℝ))) / L) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((441 / 200 : ℝ) * Real.log 2) * (1 / L ^ (1 - c)) * Real.log (n : ℝ) := by
            rw [h3, hL_split]
        _ ≤ 2 * ((1 / L ^ (1 - c)) * Real.log (n : ℝ)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hconst htail_nonneg
        _ = ((2 : ℝ) / L ^ (1 - c)) * Real.log (n : ℝ) := by ring
    have hrpow_le :
        (m : ℝ) ^ ((2 + 1 / 10 : ℝ) * Real.log 2 / Real.log (Real.log (m : ℝ))) ≤
          (n : ℝ) ^ ((2 : ℝ) / L ^ (1 - c)) := by
      rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hn_pos,
        mul_comm (Real.log (m : ℝ)), mul_comm (Real.log (n : ℝ))]
      exact Real.exp_le_exp.mpr hexp_le
    exact (hcard_lt.trans_le hrpow_le).le

/-- **Statement 4.1 (natural-number explicit-constant form)**: for every `0 < c < 1`, there exists
`n₀ : ℕ` such that for every finite set `A ⊆ ℕ` with `n₀ < A.card` and
`A ⊆ [1, |A| ^ ((log log |A|) ^ c)]`,
`(1 / 32) * |A| ^ (4 / 3 - 3 / (log log |A|) ^ (1 - c)) ≤ max(|A + A|, |A * A|)`. -/
theorem conditional_sum_product_nat {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ n₀ : ℕ, ∀ A : Finset ℕ, n₀ < A.card →
      (∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ (A.card : ℝ) ^ ((Real.log (Real.log (A.card : ℝ))) ^ c)) →
      (1 / 32 : ℝ) *
          (A.card : ℝ) ^ ((4 : ℝ) / 3 - 3 / (Real.log (Real.log (A.card : ℝ))) ^ (1 - c)) ≤
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := prodFiber_inter_bound_eventually hc0 hc1
  obtain ⟨M₁, hM₁⟩ :=
    Filter.eventually_atTop.mp
      (tendsto_log_log_natCast_atTop.eventually (Filter.eventually_ge_atTop 12))
  obtain ⟨M₂, hM₂⟩ :=
    Filter.eventually_atTop.mp
      ((tendsto_rpow_log_log_natCast_atTop hc0).eventually (Filter.eventually_ge_atTop 4))
  obtain ⟨M₃, hM₃⟩ :=
    Filter.eventually_atTop.mp
      ((tendsto_rpow_log_log_natCast_atTop (by linarith : 0 < 1 - c)).eventually
        (Filter.eventually_ge_atTop 12))
  refine ⟨max N₀ (max 262145 (max M₁ (max M₂ M₃))), fun A hn hA ↦ ?_⟩
  set n : ℕ := A.card
  set L : ℝ := Real.log (Real.log (n : ℝ))
  have hn_gt_N₀ : N₀ < n := by omega
  have hn_big : 262145 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hL_ge12 : 12 ≤ L := hM₁ n (by omega)
  have hLc_ge4 : 4 ≤ L ^ c := hM₂ n (by omega)
  have hL1c_ge12 : 12 ≤ L ^ (1 - c) := hM₃ n (by omega)
  have hL_pos : 0 < L := by linarith
  have hL_split : L ^ c * L ^ (1 - c) = L := by
    rw [← Real.rpow_add hL_pos]
    norm_num
  have hL1c_pos : 0 < L ^ (1 - c) := Real.rpow_pos_of_pos hL_pos _
  have h32_split : (3 : ℝ) / L ^ (1 - c) = 2 / L ^ (1 - c) + 1 / L ^ (1 - c) := by ring
  have hfour_div_le : 4 / L ≤ 1 / L ^ (1 - c) := by
    rw [div_le_div_iff₀ hL_pos hL1c_pos, one_mul]
    nlinarith [hL_split]
  have htwo_div_le : 2 / L ≤ 1 / L ^ (1 - c) := by
    have h24 : 2 / L ≤ 4 / L := div_le_div_of_nonneg_right (by norm_num) hL_pos.le
    exact h24.trans hfour_div_le
  set targetExp : ℝ := (4 : ℝ) / 3 - 3 / L ^ (1 - c)
  set target : ℝ := (1 / 32 : ℝ) * (n : ℝ) ^ targetExp
  by_cases hsum_ge : target ≤ ((A + A).card : ℝ)
  · exact hsum_ge.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hsum_lt : ((A + A).card : ℝ) < (n : ℝ) ^ ((4 : ℝ) / 3 - 2 / L) := by
      have h1 : ((A + A).card : ℝ) < (n : ℝ) ^ targetExp := by
        have hpos_pow : 0 < (n : ℝ) ^ targetExp := Real.rpow_pos_of_pos hn_pos _
        dsimp [target] at hsum_ge
        linarith
      have h2L1c_pos : 0 ≤ 2 / L ^ (1 - c) := by positivity
      have hexp_le : targetExp ≤ (4 : ℝ) / 3 - 2 / L := by
        dsimp [targetExp]
        linarith
      have h2 : (n : ℝ) ^ targetExp ≤ (n : ℝ) ^ ((4 : ℝ) / 3 - 2 / L) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
      exact h1.trans_le h2
    set θ : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3 - 2 / L)
    set T_bound : ℝ := (n : ℝ) ^ ((4 : ℝ) / 3 - 2 / L)
    have hθ_pos : 0 < θ := by positivity
    have hθT : θ * T_bound ≤ ((n : ℝ) ^ 2) / 2 := by
      have hmul : θ * T_bound = (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 4 / L) := by
        dsimp [θ, T_bound]
        rw [mul_assoc, ← Real.rpow_add hn_pos]
        ring_nf
      rw [hmul]
      have h4L_pos : 0 < 4 / L := by positivity
      have hpow_le : (n : ℝ) ^ ((2 : ℝ) - 4 / L) ≤ (n : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      linarith
    set U : Finset ℕ := heavySums A θ
    have hm_gt : (n : ℝ) / 2 < (U.card : ℝ) :=
      card_heavySums_gt_half hA_ne hθ_pos.le hsum_lt.le hθT
    set R : ℝ := (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3 - 2 / L)
    set K : ℝ := (n : ℝ) ^ ((2 : ℝ) / L ^ (1 - c))
    have hR_pos : 0 < R := by positivity
    have hK_ge1 : 1 ≤ K := Real.one_le_rpow hn_ge1 (by positivity)
    have hCk_card : ∀ k ∈ U, R ≤ ((prodFiber A k).card : ℝ) := by
      intro k hk
      have hθ_lt : θ < ((sumFiber A k).card : ℝ) := (mem_heavySums.mp hk).2
      have h2 : ((sumFiber A k).card : ℝ) ≤ 2 * ((prodFiber A k).card : ℝ) := by
        exact_mod_cast card_sumFiber_le_two_mul_card_prodFiber A k
      dsimp [R, θ] at hθ_lt ⊢
      linarith
    have hCk_inter : ∀ k ∈ U, ∀ j ∈ U, k ≠ j →
        ((prodFiber A k ∩ prodFiber A j).card : ℝ) ≤ K := by
      intro k hk j hj hkj
      exact hN₀ A hn_gt_N₀ hA k (mem_heavySums.mp hk).1 j (mem_heavySums.mp hj).1 hkj
    have hK_lt_R : K < R := by
      have hexpK : (2 : ℝ) / L ^ (1 - c) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ hL1c_pos (by norm_num)]
        linarith
      have hexpR : (1 / 2 : ℝ) ≤ (2 : ℝ) / 3 - 2 / L := by
        have h2L : 2 / L ≤ 1 / 6 := by
          rw [div_le_div_iff₀ hL_pos (by norm_num)]
          linarith
        linarith
      have hK_le : K ≤ (n : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hexpK
      have hR_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ R :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexpR) (by norm_num)
      have h4_lt : (4 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by
        have h64 : (4 : ℝ) = ((4 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h64]
        refine Real.rpow_lt_rpow (by norm_num) ?_ (by norm_num)
        have h64n : ((4 : ℝ) ^ (3 : ℕ)) < (n : ℝ) := by
          norm_num
          exact_mod_cast (show 64 < n by omega)
        exact h64n
      have hpow_split : (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      have h16_pos : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      calc
        K ≤ (n : ℝ) ^ (1 / 6 : ℝ) := hK_le
        _ = (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * 4) := by ring
        _ < (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h4_lt h16_pos) (by norm_num)
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← hpow_split]
        _ ≤ R := hR_ge
    let E : Finset (Finset ℕ) := U.image (prodFiber A)
    have hinj : Set.InjOn (prodFiber A) (U : Set ℕ) := by
      intro k hk j hj heq
      by_contra hne
      have h1 : R ≤ ((prodFiber A k).card : ℝ) := hCk_card k hk
      have h2 : ((prodFiber A k ∩ prodFiber A j).card : ℝ) ≤ K := hCk_inter k hk j hj hne
      rw [heq, Finset.inter_self] at h2
      rw [heq] at h1
      linarith
    have hE_card : E.card = U.card := Finset.card_image_of_injOn hinj
    have hm1_pos : 0 < (E.card : ℝ) - 1 := by
      rw [hE_card]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    have hE_ne : E.Nonempty := Finset.card_pos.mp (by
      have : (0 : ℝ) < (E.card : ℝ) := by linarith
      exact_mod_cast this)
    have hR_le_mK : R ≤ ((E.card : ℝ) - 1) * K := by
      have hR_le_n : R ≤ (n : ℝ) / 4 := by
        have hexp1 : (2 : ℝ) / 3 - 2 / L ≤ 1 := by
          have h2L : 0 < 2 / L := by positivity
          linarith
        have hpow1 : (n : ℝ) ^ ((2 : ℝ) / 3 - 2 / L) ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ ((2 : ℝ) / 3 - 2 / L) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp1
            _ = (n : ℝ) := Real.rpow_one _
        dsimp [R]
        linarith
      have hEm1_ge : (n : ℝ) / 4 ≤ (E.card : ℝ) - 1 := by
        rw [hE_card]
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
        linarith
      have h1 : ((E.card : ℝ) - 1) * 1 ≤ ((E.card : ℝ) - 1) * K :=
        mul_le_mul_of_nonneg_left hK_ge1 hm1_pos.le
      linarith
    have hden_pos : 0 < R + ((E.card : ℝ) - 1) * K := by linarith
    have hhyp : (E.card : ℝ) * R ^ 2 / (R + ((E.card : ℝ) - 1) * K) ≤ ((A * A).card : ℝ) := by
      refine card_vertexSet_ge_of_pair_inter_le (A * A) E hE_ne ?_ hR_pos.le (by positivity)
        hden_pos ?_ ?_
      · intro e he
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
        exact prodFiber_subset_mul_self A k
      · intro e he
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
        exact hCk_card k hk
      · intro e he e' he' hee'
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he'
        have hkj : k ≠ j := fun h ↦ hee' (congrArg (prodFiber A) h)
        exact hCk_inter k hk j hj hkj
    have hratio : R ^ 2 / (2 * K) ≤ (E.card : ℝ) * R ^ 2 / (R + ((E.card : ℝ) - 1) * K) := by
      have hK_pos : 0 < K := by positivity
      have h2K_pos : 0 < 2 * K := by positivity
      rw [div_le_div_iff₀ h2K_pos hden_pos]
      have hEm1_lt : (E.card : ℝ) - 1 ≤ (E.card : ℝ) := by linarith
      have hsum_le : R + ((E.card : ℝ) - 1) * K ≤ 2 * (E.card : ℝ) * K := by nlinarith
      have hRsq_nonneg : 0 ≤ R ^ 2 := sq_nonneg R
      calc
        R ^ 2 * (R + ((E.card : ℝ) - 1) * K)
            ≤ R ^ 2 * (2 * (E.card : ℝ) * K) := mul_le_mul_of_nonneg_left hsum_le hRsq_nonneg
        _ = (E.card : ℝ) * R ^ 2 * (2 * K) := by ring
    have hcalc : target ≤ R ^ 2 / (2 * K) := by
      have hRsq : R ^ 2 = (1 / 16 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3 - 4 / L) := by
        dsimp [R]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
        ring_nf
      have hdiv_eq : R ^ 2 / (2 * K) =
          (1 / 32 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3 - 4 / L - 2 / L ^ (1 - c)) := by
        rw [hRsq]
        dsimp [K]
        have h1 : (1 / 16 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3 - 4 / L) /
              (2 * (n : ℝ) ^ ((2 : ℝ) / L ^ (1 - c))) =
            (1 / 32 : ℝ) * ((n : ℝ) ^ ((4 : ℝ) / 3 - 4 / L) /
              (n : ℝ) ^ ((2 : ℝ) / L ^ (1 - c))) := by ring
        rw [h1, ← Real.rpow_sub hn_pos]
      rw [hdiv_eq]
      dsimp [target, targetExp]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h4L_bound : 4 / L ≤ 1 / L ^ (1 - c) := hfour_div_le
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    exact hcalc.trans (hratio.trans hhyp)

/-- **Statement 4.1 (integer explicit-constant form)**: for every `0 < c < 1`, there exists
`n₀ : ℕ` such that for every finite set of integers `A : Finset ℤ` with `n₀ < A.card` and
`A ⊆ [1, |A| ^ ((log log |A|) ^ c)]`,
`(1 / 32) * |A| ^ (4 / 3 - 3 / (log log |A|) ^ (1 - c)) ≤ max(|A + A|, |A * A|)`. -/
theorem conditional_sum_product_int {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ < A.card →
      (∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ (A.card : ℝ) ^ ((Real.log (Real.log (A.card : ℝ))) ^ c)) →
      (1 / 32 : ℝ) *
          (A.card : ℝ) ^ ((4 : ℝ) / 3 - 3 / (Real.log (Real.log (A.card : ℝ))) ^ (1 - c)) ≤
        max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := conditional_sum_product_nat hc0 hc1
  refine ⟨n₀, fun A hn hA ↦ ?_⟩
  let B : Finset ℕ := A.image Int.toNat
  have hinj : Set.InjOn Int.toNat (A : Set ℤ) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := by have := (hA a ha).1; omega
    have hb0 : 0 ≤ b := by have := (hA b hb).1; omega
    have h1 : ((a.toNat : ℕ) : ℤ) = ((b.toNat : ℕ) : ℤ) := by exact_mod_cast hab
    rwa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] at h1
  have hB_card : B.card = A.card := Finset.card_image_of_injOn hinj
  have hB_add : (B + B).card = (A + A).card := by
    have himg : (A + A).image Int.toNat = B + B := by
      ext x
      simp only [B, Finset.mem_image, Finset.mem_add]
      constructor
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        have ha0 : 0 ≤ a := by have := (hA a ha).1; omega
        have hb0 : 0 ≤ b := by have := (hA b hb).1; omega
        exact ⟨a.toNat, ⟨a, ha, rfl⟩, b.toNat, ⟨b, hb, rfl⟩, (Int.toNat_add ha0 hb0).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        have ha0 : 0 ≤ a := by have := (hA a ha).1; omega
        have hb0 : 0 ≤ b := by have := (hA b hb).1; omega
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Int.toNat_add ha0 hb0⟩
    rw [← himg]
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hy
    have hx0 : 0 ≤ a₁ + b₁ := by have := (hA a₁ ha₁).1; have := (hA b₁ hb₁).1; omega
    have hy0 : 0 ≤ a₂ + b₂ := by have := (hA a₂ ha₂).1; have := (hA b₂ hb₂).1; omega
    have h1 : (((a₁ + b₁).toNat : ℕ) : ℤ) = (((a₂ + b₂).toNat : ℕ) : ℤ) := by exact_mod_cast hxy
    rwa [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at h1
  have hB_mul : (B * B).card = (A * A).card := by
    have himg : (A * A).image Int.toNat = B * B := by
      ext x
      simp only [B, Finset.mem_image, Finset.mem_mul]
      constructor
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        have ha0 : 0 ≤ a := by have := (hA a ha).1; omega
        have hb0 : 0 ≤ b := by have := (hA b hb).1; omega
        exact ⟨a.toNat, ⟨a, ha, rfl⟩, b.toNat, ⟨b, hb, rfl⟩, (Int.toNat_mul ha0 hb0).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        have ha0 : 0 ≤ a := by have := (hA a ha).1; omega
        have hb0 : 0 ≤ b := by have := (hA b hb).1; omega
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, Int.toNat_mul ha0 hb0⟩
    rw [← himg]
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Finset.mem_mul.mp hy
    have hx0 : 0 ≤ a₁ * b₁ := mul_nonneg (by have := (hA a₁ ha₁).1; omega)
      (by have := (hA b₁ hb₁).1; omega)
    have hy0 : 0 ≤ a₂ * b₂ := mul_nonneg (by have := (hA a₂ ha₂).1; omega)
      (by have := (hA b₂ hb₂).1; omega)
    have h1 : (((a₁ * b₁).toNat : ℕ) : ℤ) = (((a₂ * b₂).toNat : ℕ) : ℤ) := by exact_mod_cast hxy
    rwa [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at h1
  have hB_prop : ∀ x ∈ B,
      1 ≤ x ∧ (x : ℝ) ≤ (B.card : ℝ) ^ ((Real.log (Real.log (B.card : ℝ))) ^ c) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha1, ha_ub⟩ := hA a ha
    have ha0 : 0 ≤ a := by omega
    have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
      exact_mod_cast this
    rw [hB_card, hcast]
    exact ⟨by omega, ha_ub⟩
  have hres := hn₀ B (hB_card ▸ hn) hB_prop
  rwa [hB_card, hB_add, hB_mul] at hres

/-- **Statement 4.1 (Vinogradov `≫` existential-constant form)**: for every `0 < c < 1`, there
exist `C > 0` and `n₀ : ℕ` such that for every finite set of integers `A : Finset ℤ` with
`n₀ < A.card` and `A ⊆ [1, |A| ^ ((log log |A|) ^ c)]`,
`C * |A| ^ (4 / 3 - 3 / (log log |A|) ^ (1 - c)) ≤ max(|A + A|, |A * A|)`. -/
theorem exists_const_conditional_sum_product_int {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ < A.card →
      (∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ (A.card : ℝ) ^ ((Real.log (Real.log (A.card : ℝ))) ^ c)) →
      C * (A.card : ℝ) ^ ((4 : ℝ) / 3 - 3 / (Real.log (Real.log (A.card : ℝ))) ^ (1 - c)) ≤
        max ((A + A).card : ℝ) ((A * A).card : ℝ) :=
  ⟨1 / 32, by norm_num, conditional_sum_product_int hc0 hc1⟩

end ConditionalSumProduct

end Papers.arxiv_2503_24201
