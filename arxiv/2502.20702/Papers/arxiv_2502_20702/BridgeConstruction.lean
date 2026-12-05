module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I.D. Shkredov, "On common energies and
   sumsets II", arXiv:2502.20702, https://arxiv.org/abs/2502.20702, DOI:
   https://doi.org/10.1016/j.disc.2026.115296. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CommonEnergy
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import PaperLib.Combinatorics.Additive.EnergySubadditivity

/-!
# Shkredov's Bridge-Set Construction

Formalization of Shkredov's bridge-set construction on `(Fin (bridgeDim r k d₁) → ZMod p)` from
`main.tex` (Section 4), giving a set with large doubling constant
and bounded disjoint additive common energy ratio `disjointAddCommonEnergyRatio`.

## Main declarations

* `Papers.arxiv_2502_20702.bridgeDim`, `Papers.arxiv_2502_20702.bridgeDim_def`: ambient
  dimension `d₁ + (k - 1) * r`.
* `Papers.arxiv_2502_20702.bridgeLayer`, `Papers.arxiv_2502_20702.bridgeLayer_def`,
  `Papers.arxiv_2502_20702.mem_bridgeLayer`,
  `Papers.arxiv_2502_20702.bridgeSet`, `Papers.arxiv_2502_20702.bridgeSet_def`,
  `Papers.arxiv_2502_20702.mem_bridgeSet`: the `k` disjoint bridge
  layers `A_0, ..., A_{k-1}` and their union `bridgeSet p r k d₁`.
* `Papers.arxiv_2502_20702.bridgeLayer_pairwiseDisjoint`,
  `Papers.arxiv_2502_20702.card_bridgeLayer`, `Papers.arxiv_2502_20702.card_bridgeSet`,
  `Papers.arxiv_2502_20702.card_bridgeLayer_bounds`,
  `Papers.arxiv_2502_20702.card_bridgeSet_bounds`: pairwise disjointness and
  exact/two-sided cardinality bounds `k / 2 * p ^ d₁ ≤ #A ≤ k * p ^ d₁`.
* `Papers.arxiv_2502_20702.card_add_bridgeSet_ge`,
  `Papers.arxiv_2502_20702.addConst_bridgeSet_ge`,
  `Papers.arxiv_2502_20702.addConst_bridgeSet_ge_card_div`: sumset and doubling lower bounds.
* `Papers.arxiv_2502_20702.addEnergy_bridgeLayer_self_le`,
  `Papers.arxiv_2502_20702.addEnergy_bridgeLayer_succ_le`: uniform
  layer energy upper bounds.
* `Papers.arxiv_2502_20702.disjointAddCommonEnergyRatio_bridgeSet_le`,
  `Papers.arxiv_2502_20702.bridgeSet_constr_bounds`,
  `Papers.arxiv_2502_20702.bridgeSet_witness_zmod3`: bound `disjointAddCommonEnergyRatio A ≤ 512
  * (p ^ r - 1) ^ 4`,
  packaged construction bounds, and a concrete non-vacuous witness over `ZMod 3`.

## Source correspondence

* `main.tex`:
  - `\label{sec:counterexm}`, `\label{t:constr}`:
    `Papers.arxiv_2502_20702.bridgeDim`, `Papers.arxiv_2502_20702.bridgeLayer`,
    `Papers.arxiv_2502_20702.bridgeSet`,
    `Papers.arxiv_2502_20702.bridgeSet_constr_bounds`,
    `Papers.arxiv_2502_20702.bridgeSet_witness_zmod3`.
  - `\label{tmp:19.02_1}`: `Papers.arxiv_2502_20702.card_add_bridgeSet_ge`,
    `Papers.arxiv_2502_20702.addConst_bridgeSet_ge`,
    `Papers.arxiv_2502_20702.addConst_bridgeSet_ge_card_div`.
  - `\label{tmp:19.02_2}`, `\label{f:E_second}`:
    `Papers.arxiv_2502_20702.disjointAddCommonEnergyRatio_bridgeSet_le`.
  - `\label{f:E_Aj_Aj+}`: `Papers.arxiv_2502_20702.addEnergy_bridgeLayer_succ_le`.
  - `\label{f:E_Aj_Aj}`: `Papers.arxiv_2502_20702.addEnergy_bridgeLayer_self_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Papers.arxiv_2502_20702

open Finset

section BridgeDefs

/-- Ambient dimension `d₁ + (k - 1) * r` of Shkredov's `k`-layer bridge set with initial
subspace dimension `d₁` and `k - 1` block subspaces of dimension `r`. -/
def bridgeDim (r k d₁ : ℕ) : ℕ := d₁ + (k - 1) * r

/-- Definitional unfolding of `Papers.arxiv_2502_20702.bridgeDim`. -/
lemma bridgeDim_def (r k d₁ : ℕ) : bridgeDim r k d₁ = d₁ + (k - 1) * r := rfl

/-- The `j`-th layer `A_j` (`0 ≤ j < k`) of Shkredov's bridge set in
`Fin (bridgeDim r k d₁) → ZMod p`: the first `d₁ - j * r` coordinates are free, coordinates in
`[d₁ - j * r, d₁)` vanish, the first `j` blocks of length `r` are nonzero, and the remaining
`k - 1 - j` blocks vanish. -/
def bridgeLayer (p r k d₁ : ℕ) [NeZero p] (j : Fin k) :
    Finset (Fin (bridgeDim r k d₁) → ZMod p) :=
  univ.filter fun x ↦
    (∀ u : Fin d₁, d₁ - j.1 * r ≤ u.1 →
      x ⟨u.1, by rw [bridgeDim_def]; exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ = 0) ∧
    (∀ i : Fin (k - 1), i.1 < j.1 →
      ∃ offset : Fin r, x ⟨d₁ + i.1 * r + offset.1, by
        rw [bridgeDim_def, add_assoc]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
          ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁⟩ ≠ 0) ∧
    (∀ i : Fin (k - 1), j.1 ≤ i.1 → ∀ offset : Fin r, x ⟨d₁ + i.1 * r + offset.1, by
        rw [bridgeDim_def, add_assoc]
        exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
          ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁⟩ = 0)

/-- Definitional unfolding of `Papers.arxiv_2502_20702.bridgeLayer`. -/
lemma bridgeLayer_def (p r k d₁ : ℕ) [NeZero p] (j : Fin k) :
    bridgeLayer p r k d₁ j =
      univ.filter fun x ↦
        (∀ u : Fin d₁, d₁ - j.1 * r ≤ u.1 →
          x ⟨u.1, by
            rw [bridgeDim_def]
            exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ = 0) ∧
        (∀ i : Fin (k - 1), i.1 < j.1 →
          ∃ offset : Fin r, x ⟨d₁ + i.1 * r + offset.1, by
            rw [bridgeDim_def, add_assoc]
            exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
              ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁⟩ ≠ 0) ∧
        (∀ i : Fin (k - 1), j.1 ≤ i.1 → ∀ offset : Fin r, x ⟨d₁ + i.1 * r + offset.1, by
            rw [bridgeDim_def, add_assoc]
            exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
              ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁⟩ = 0) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2502_20702.bridgeLayer`. -/
@[simp]
lemma mem_bridgeLayer {p r k d₁ : ℕ} [NeZero p] {j : Fin k}
    {x : Fin (bridgeDim r k d₁) → ZMod p} :
    x ∈ bridgeLayer p r k d₁ j ↔
      (∀ u : Fin d₁, d₁ - j.1 * r ≤ u.1 →
        x ⟨u.1, by
          rw [bridgeDim_def]
          exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ = 0) ∧
      (∀ i : Fin (k - 1), i.1 < j.1 →
        ∃ offset : Fin r, x ⟨d₁ + i.1 * r + offset.1, by
          rw [bridgeDim_def, add_assoc]
          exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
            ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁⟩ ≠ 0) ∧
      (∀ i : Fin (k - 1), j.1 ≤ i.1 → ∀ offset : Fin r, x ⟨d₁ + i.1 * r + offset.1, by
          rw [bridgeDim_def, add_assoc]
          exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
            ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁⟩ = 0) := by
  rw [bridgeLayer_def, mem_filter]
  simp only [mem_univ, true_and]

/-- Shkredov's bridge set: the disjoint union of the `k` layers `bridgeLayer p r k d₁ j`. -/
def bridgeSet (p r k d₁ : ℕ) [NeZero p] : Finset (Fin (bridgeDim r k d₁) → ZMod p) :=
  univ.biUnion (bridgeLayer p r k d₁)

/-- Definitional unfolding of `Papers.arxiv_2502_20702.bridgeSet`. -/
lemma bridgeSet_def (p r k d₁ : ℕ) [NeZero p] :
    bridgeSet p r k d₁ = univ.biUnion (bridgeLayer p r k d₁) := rfl

/-- Membership characterization for `Papers.arxiv_2502_20702.bridgeSet`. -/
@[simp]
lemma mem_bridgeSet {p r k d₁ : ℕ} [NeZero p] {x : Fin (bridgeDim r k d₁) → ZMod p} :
    x ∈ bridgeSet p r k d₁ ↔ ∃ j : Fin k, x ∈ bridgeLayer p r k d₁ j := by
  rw [bridgeSet_def, mem_biUnion]
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, mem_univ j, hj⟩⟩

/-- Distinct layers `bridgeLayer p r k d₁ j₁` and `bridgeLayer p r k d₁ j₂` are pairwise
disjoint. -/
theorem bridgeLayer_pairwiseDisjoint (p r k d₁ : ℕ) [NeZero p] :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (bridgeLayer p r k d₁) := by
  have aux : ∀ {a b : Fin k}, a.1 < b.1 →
      Disjoint (bridgeLayer p r k d₁ a) (bridgeLayer p r k d₁ b) := by
    intro a b hlt
    rw [disjoint_left]
    intro x hxa hxb
    have hk1 : a.1 < k - 1 := by omega
    obtain ⟨offset, hne0⟩ := (mem_bridgeLayer.1 hxb).2.1 ⟨a.1, hk1⟩ hlt
    exact hne0 ((mem_bridgeLayer.1 hxa).2.2 ⟨a.1, hk1⟩ le_rfl offset)
  intro j₁ _ j₂ _ hne
  change Disjoint (bridgeLayer p r k d₁ j₁) (bridgeLayer p r k d₁ j₂)
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact aux hlt
  · exact (hne (Fin.ext heq)).elim
  · exact (aux hgt).symm

end BridgeDefs

section CoordinateDecomposition

private lemma one_sub_div_mul_pow {n : ℝ} (hn : n ≠ 0) (m : ℕ) :
    (1 - 1 / n) ^ m * n ^ m = (n - 1) ^ m := by
  rw [← mul_pow]; congr 1; field_simp

private lemma bridgeBlockIdx_lt {r k d₁ : ℕ} (i : Fin (k - 1)) (offset : Fin r) :
    d₁ + i.1 * r + offset.1 < bridgeDim r k d₁ := by
  rw [bridgeDim_def, add_assoc]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
    ((Nat.succ_mul i.1 r).symm ▸ Nat.mul_le_mul_right r i.isLt)) d₁

private def bridgeEquiv (p r k d₁ : ℕ) :
    (Fin (bridgeDim r k d₁) → ZMod p) ≃+
      (Fin d₁ → ZMod p) × (Fin (k - 1) → Fin r → ZMod p) where
  toFun x :=
    (fun u ↦ x ⟨u.1, by rw [bridgeDim_def]; exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩,
      fun i offset ↦ x ⟨d₁ + i.1 * r + offset.1, bridgeBlockIdx_lt i offset⟩)
  invFun p_vec t :=
    if ht : t.1 < d₁ then p_vec.1 ⟨t.1, ht⟩
    else
      have hq : t.1 - d₁ < (k - 1) * r := by have htlt : t.1 < d₁ + (k - 1) * r := t.isLt; omega
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hq
      p_vec.2 ⟨(t.1 - d₁) / r, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        ⟨(t.1 - d₁) % r, Nat.mod_lt _ hr⟩
  left_inv x := by
    ext t; by_cases ht : t.1 < d₁
    · simp only [ht, ↓reduceDIte]
    · simp only [ht, ↓reduceDIte]; congr 1; ext; dsimp
      have hmod := Nat.div_add_mod (t.1 - d₁) r; rw [mul_comm] at hmod; omega
  right_inv p_vec := by
    rcases p_vec with ⟨l, h⟩
    refine Prod.ext (funext fun u ↦ by simp [u.isLt]) (funext₂ fun i offset ↦ ?_)
    have hge : ¬ (d₁ + i.1 * r + offset.1 < d₁) := by omega
    simp only [hge, ↓reduceDIte]
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) offset.isLt
    have hq : d₁ + i.1 * r + offset.1 - d₁ = offset.1 + r * i.1 := by ring_nf; omega
    have hdiv : (d₁ + i.1 * r + offset.1 - d₁) / r = i.1 := by
      rw [hq, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt offset.isLt, zero_add]
    have hmod : (d₁ + i.1 * r + offset.1 - d₁) % r = offset.1 := by
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt offset.isLt]
    congr 1; exacts [Fin.ext hdiv, Fin.ext hmod]
  map_add' _ _ := rfl

private def bridgeLinPart (p r d₁ j : ℕ) [NeZero p] : Finset (Fin d₁ → ZMod p) :=
  univ.filter fun l ↦ ∀ u : Fin d₁, d₁ - j * r ≤ u.1 → l u = 0

private def bridgeBlockPart (p r k j : ℕ) [NeZero p] :
    Finset (Fin (k - 1) → Fin r → ZMod p) :=
  univ.filter fun h ↦ (∀ i : Fin (k - 1), i.1 < j → h i ≠ 0) ∧
    (∀ i : Fin (k - 1), j ≤ i.1 → h i = 0)

private lemma mem_bridgeLinPart {p r d₁ j : ℕ} [NeZero p] {l : Fin d₁ → ZMod p} :
    l ∈ bridgeLinPart p r d₁ j ↔ ∀ u : Fin d₁, d₁ - j * r ≤ u.1 → l u = 0 := by
  simp [bridgeLinPart]

private lemma mem_bridgeBlockPart {p r k j : ℕ} [NeZero p] {h : Fin (k - 1) → Fin r → ZMod p} :
    h ∈ bridgeBlockPart p r k j ↔
      (∀ i : Fin (k - 1), i.1 < j → h i ≠ 0) ∧ (∀ i : Fin (k - 1), j ≤ i.1 → h i = 0) := by
  simp [bridgeBlockPart]

private lemma image_bridgeEquiv_bridgeLayer (p r k d₁ : ℕ) [NeZero p] (j : Fin k) :
    (bridgeLayer p r k d₁ j).image (bridgeEquiv p r k d₁) =
      bridgeLinPart p r d₁ j.1 ×ˢ bridgeBlockPart p r k j.1 := by
  ext ⟨l, h⟩
  simp only [mem_image, mem_bridgeLayer, mem_product, mem_bridgeLinPart, mem_bridgeBlockPart]
  have h1 (u : Fin d₁) : (bridgeEquiv p r k d₁).symm (l, h)
      ⟨u.1, by rw [bridgeDim_def]; exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩ = l u :=
    congr_fun (congr_arg Prod.fst ((bridgeEquiv p r k d₁).apply_symm_apply (l, h))) u
  have h2 (i : Fin (k - 1)) (offset : Fin r) :
      (bridgeEquiv p r k d₁).symm (l, h) ⟨d₁ + i.1 * r + offset.1, bridgeBlockIdx_lt i offset⟩ =
        h i offset :=
    congr_fun (congr_fun (congr_arg Prod.snd
      ((bridgeEquiv p r k d₁).apply_symm_apply (l, h))) i) offset
  constructor
  · rintro ⟨x, ⟨hl, hnz, hz⟩, hx⟩
    have hx' : x = (bridgeEquiv p r k d₁).symm (l, h) := (bridgeEquiv p r k d₁).eq_symm_apply.2 hx
    subst hx'
    refine ⟨fun u hu ↦ by rw [← h1 u]; exact hl u hu, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨offset, hoff⟩ := hnz i hi
      exact Function.ne_iff.2 ⟨offset, by rw [← h2 i offset]; exact hoff⟩
    · ext offset; rw [← h2 i offset]; exact hz i hi offset
  · rintro ⟨hl, hnz, hz⟩
    refine ⟨(bridgeEquiv p r k d₁).symm (l, h), ⟨fun u hu ↦ by rw [h1 u]; exact hl u hu,
      fun i hi ↦ ?_, fun i hi offset ↦ by rw [h2 i offset, hz i hi]; rfl⟩,
      (bridgeEquiv p r k d₁).apply_symm_apply (l, h)⟩
    obtain ⟨offset, hoff⟩ := Function.ne_iff.1 (hnz i hi)
    exact ⟨offset, by rw [h2 i offset]; exact hoff⟩

private lemma card_bridgeLinPart (p r d₁ j : ℕ) [NeZero p] :
    #(bridgeLinPart p r d₁ j) = p ^ (d₁ - j * r) := by
  let m := d₁ - j * r
  let f : (Fin m → ZMod p) → (Fin d₁ → ZMod p) :=
    fun v u ↦ if hu : u.1 < m then v ⟨u.1, hu⟩ else 0
  have hf_inj : Function.Injective f := fun v₁ v₂ h ↦ by
    ext t; simpa [f, t.isLt] using congr_fun h ⟨t.1, lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩
  have himg : (univ : Finset (Fin m → ZMod p)).image f = bridgeLinPart p r d₁ j := by
    ext l; simp only [mem_image, mem_univ, true_and, mem_bridgeLinPart]
    constructor
    · rintro ⟨v, rfl⟩ u hu; have hnot : ¬ u.1 < m := not_lt.2 hu; simp [f, hnot]
    · intro hl
      refine ⟨fun t ↦ l ⟨t.1, lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩, ?_⟩
      ext u; by_cases hu : u.1 < m
      · simp [f, hu]
      · simp [f, hu, (hl u (not_lt.1 hu)).symm]
  rw [← himg, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

private lemma card_bridgeBlockPart (p r k j : ℕ) [NeZero p] (hj : j ≤ k - 1) :
    #(bridgeBlockPart p r k j) = (p ^ r - 1) ^ j := by
  let Hstar := {v : Fin r → ZMod p // v ≠ 0}
  let g : (Fin j → Hstar) → (Fin (k - 1) → Fin r → ZMod p) :=
    fun w i ↦ if hi : i.1 < j then (w ⟨i.1, hi⟩).1 else 0
  have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ by
    ext t offset
    simpa [g, t.isLt] using congr_fun (congr_fun h ⟨t.1, lt_of_lt_of_le t.isLt hj⟩) offset
  have himg : (univ : Finset (Fin j → Hstar)).image g = bridgeBlockPart p r k j := by
    ext h; simp only [mem_image, mem_univ, true_and, mem_bridgeBlockPart]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨fun i hi ↦ by simpa [g, hi] using (w ⟨i.1, hi⟩).2, fun i hi ↦ by simp [g, not_lt.2 hi]⟩
    · rintro ⟨hnz, hz⟩
      refine ⟨fun t ↦ ⟨h ⟨t.1, lt_of_lt_of_le t.isLt hj⟩, hnz _ t.isLt⟩, ?_⟩
      ext i offset; by_cases hi : i.1 < j
      · simp [g, hi]
      · simp only [g, hi, ↓reduceDIte, Pi.zero_apply]
        exact (congr_fun (hz i (not_lt.1 hi)) offset).symm
  have hHstar : Fintype.card Hstar = p ^ r - 1 := by
    have hc := Fintype.card_subtype_compl (fun v : Fin r → ZMod p ↦ v = 0)
    have hzero : Fintype.card {v : Fin r → ZMod p // v = 0} = 1 := Fintype.card_unique
    have hfun : Fintype.card (Fin r → ZMod p) = p ^ r := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    change Fintype.card Hstar = Fintype.card (Fin r → ZMod p) -
      Fintype.card {v : Fin r → ZMod p // v = 0} at hc
    omega
  rw [← himg, card_image_of_injective _ hg_inj, card_univ, Fintype.card_fun,
    Fintype.card_fin, hHstar]

private lemma zero_mem_bridgeLinPart (p r d₁ j : ℕ) [NeZero p] :
    (0 : Fin d₁ → ZMod p) ∈ bridgeLinPart p r d₁ j := mem_bridgeLinPart.2 fun _ _ ↦ rfl

private lemma add_mem_bridgeLinPart {p r d₁ j : ℕ} [NeZero p] {l₁ l₂ : Fin d₁ → ZMod p}
    (h₁ : l₁ ∈ bridgeLinPart p r d₁ j) (h₂ : l₂ ∈ bridgeLinPart p r d₁ j) :
    l₁ + l₂ ∈ bridgeLinPart p r d₁ j :=
  mem_bridgeLinPart.2 fun u hu ↦ by simp [mem_bridgeLinPart.1 h₁ u hu, mem_bridgeLinPart.1 h₂ u hu]

private lemma sub_mem_bridgeLinPart {p r d₁ j : ℕ} [NeZero p] {l₁ l₂ : Fin d₁ → ZMod p}
    (h₁ : l₁ ∈ bridgeLinPart p r d₁ j) (h₂ : l₂ ∈ bridgeLinPart p r d₁ j) :
    l₁ - l₂ ∈ bridgeLinPart p r d₁ j :=
  mem_bridgeLinPart.2 fun u hu ↦ by simp [mem_bridgeLinPart.1 h₁ u hu, mem_bridgeLinPart.1 h₂ u hu]

private lemma bridgeLinPart_anti {p r d₁ j₁ j₂ : ℕ} [NeZero p] (hj : j₁ ≤ j₂) :
    bridgeLinPart p r d₁ j₂ ⊆ bridgeLinPart p r d₁ j₁ := fun _ hl ↦
  mem_bridgeLinPart.2 fun u hu ↦ mem_bridgeLinPart.1 hl u
    (le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right r hj) d₁) hu)

private lemma one_sub_div_pow_ge_half {m : ℕ} {n : ℝ} (hn : 1 ≤ n) (hmn : 2 * (m : ℝ) ≤ n) :
    (1 / 2 : ℝ) ≤ (1 - 1 / n) ^ m := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hneg : -2 ≤ -(1 / n) :=
    le_trans (by norm_num : (-2 : ℝ) ≤ -1) (neg_le_neg (div_le_one_of_le₀ hn hn_pos.le))
  have hhalf : (1 / 2 : ℝ) ≤ 1 + (m : ℝ) * (-(1 / n)) := by
    have hm_div : (m : ℝ) / n ≤ 1 / 2 := (div_le_iff₀ hn_pos).2 (by linarith)
    linarith [show 1 + (m : ℝ) * (-(1 / n)) = 1 - (m : ℝ) / n by ring]
  exact hhalf.trans (by simpa [sub_eq_add_neg] using one_add_mul_le_pow hneg m)

private lemma mul_r_le_of_lt {r k d₁ j : ℕ} (hdk : r * (k - 1) ≤ d₁) (hj : j < k) :
    j * r ≤ d₁ :=
  le_trans (Nat.mul_le_mul_right r (Nat.le_pred_of_lt hj)) (mul_comm (k - 1) r ▸ hdk)

end CoordinateDecomposition

section CardinalityAndDoubling

/-- Exact cardinality of the `j`-th bridge layer:
`#(bridgeLayer p r k d₁ j) = p ^ (d₁ - j.1 * r) * (p ^ r - 1) ^ j.1`. -/
theorem card_bridgeLayer (p r k d₁ : ℕ) [NeZero p] (j : Fin k) :
    #(bridgeLayer p r k d₁ j) = p ^ (d₁ - j.1 * r) * (p ^ r - 1) ^ j.1 := by
  rw [← card_image_of_injective (bridgeLayer p r k d₁ j) (bridgeEquiv p r k d₁).injective,
    image_bridgeEquiv_bridgeLayer, card_product, card_bridgeLinPart,
    card_bridgeBlockPart p r k j.1 (Nat.le_pred_of_lt j.isLt)]

/-- Exact cardinality of Shkredov's bridge set:
`#(bridgeSet p r k d₁) = ∑ j : Fin k, p ^ (d₁ - j.1 * r) * (p ^ r - 1) ^ j.1`. -/
theorem card_bridgeSet (p r k d₁ : ℕ) [NeZero p] :
    #(bridgeSet p r k d₁) = ∑ j : Fin k, p ^ (d₁ - j.1 * r) * (p ^ r - 1) ^ j.1 := by
  rw [bridgeSet_def, card_biUnion (by simpa using bridgeLayer_pairwiseDisjoint p r k d₁)]
  exact sum_congr rfl fun j _ ↦ card_bridgeLayer p r k d₁ j

private lemma card_bridgeLayer_le_pow {p r k d₁ : ℕ} [NeZero p] (hdk : r * (k - 1) ≤ d₁)
    (j : Fin k) : #(bridgeLayer p r k d₁ j) ≤ p ^ d₁ := by
  have hjr := mul_r_le_of_lt hdk j.isLt
  rw [card_bridgeLayer]
  calc p ^ (d₁ - j.1 * r) * (p ^ r - 1) ^ j.1
      ≤ p ^ (d₁ - j.1 * r) * (p ^ r) ^ j.1 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = p ^ d₁ := by rw [← pow_mul, mul_comm r j.1, ← pow_add, Nat.sub_add_cancel hjr]

private lemma card_bridgeSet_le_mul_pow {p r k d₁ : ℕ} [NeZero p] (hdk : r * (k - 1) ≤ d₁) :
    #(bridgeSet p r k d₁) ≤ k * p ^ d₁ := by
  rw [bridgeSet_def, card_biUnion (by simpa using bridgeLayer_pairwiseDisjoint p r k d₁)]
  calc ∑ j : Fin k, #(bridgeLayer p r k d₁ j)
      ≤ ∑ _ : Fin k, p ^ d₁ := sum_le_sum fun j _ ↦ card_bridgeLayer_le_pow hdk j
    _ = k * p ^ d₁ := by simp

/-- Two-sided cardinality bounds on each layer `bridgeLayer p r k d₁ j`:
`(1 / 2) * p ^ d₁ ≤ #(bridgeLayer p r k d₁ j) ≤ p ^ d₁`. -/
theorem card_bridgeLayer_bounds {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k) (hdk : r * (k - 1) ≤ d₁)
    (h2k : 2 * k ≤ p ^ r - 1) (j : Fin k) :
    (1 / 2 : ℝ) * (p : ℝ) ^ d₁ ≤ (#(bridgeLayer p r k d₁ j) : ℝ) ∧
      (#(bridgeLayer p r k d₁ j) : ℝ) ≤ (p : ℝ) ^ d₁ := by
  refine ⟨?_, by exact_mod_cast card_bridgeLayer_le_pow hdk j⟩
  have hjr := mul_r_le_of_lt hdk j.isLt
  let M : ℕ := p ^ r - 1
  have hMp1 : (M : ℝ) + 1 = (p : ℝ) ^ r := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p ^ r)
  have hpow_split : (p : ℝ) ^ (d₁ - j.1 * r) * ((M : ℝ) + 1) ^ j.1 = (p : ℝ) ^ d₁ := by
    rw [hMp1, ← pow_mul, mul_comm r j.1, ← pow_add, Nat.sub_add_cancel hjr]
  have hbern := one_sub_div_pow_ge_half
    (by exact_mod_cast (by omega : 1 ≤ M + 1) : (1 : ℝ) ≤ M + 1)
    (by exact_mod_cast (by omega : 2 * j.1 ≤ M + 1))
  have hfrac : (1 - 1 / ((M : ℝ) + 1)) ^ j.1 * ((M : ℝ) + 1) ^ j.1 = (M : ℝ) ^ j.1 := by
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    simpa [add_sub_cancel_right] using one_sub_div_mul_pow hMpos.ne' j.1
  rw [card_bridgeLayer, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc (1 / 2 : ℝ) * (p : ℝ) ^ d₁
      = (p : ℝ) ^ (d₁ - j.1 * r) * ((1 / 2 : ℝ) * ((M : ℝ) + 1) ^ j.1) := by
        rw [← hpow_split]; ring
    _ ≤ (p : ℝ) ^ (d₁ - j.1 * r) * ((1 - 1 / ((M : ℝ) + 1)) ^ j.1 * ((M : ℝ) + 1) ^ j.1) := by
        gcongr
    _ = (p : ℝ) ^ (d₁ - j.1 * r) * (M : ℝ) ^ j.1 := by rw [hfrac]

/-- Two-sided cardinality bounds on Shkredov's bridge set:
`(k / 2) * p ^ d₁ ≤ #(bridgeSet p r k d₁) ≤ k * p ^ d₁`. -/
theorem card_bridgeSet_bounds {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k) (hdk : r * (k - 1) ≤ d₁)
    (h2k : 2 * k ≤ p ^ r - 1) :
    ((k : ℝ) / 2) * (p : ℝ) ^ d₁ ≤ (#(bridgeSet p r k d₁) : ℝ) ∧
      (#(bridgeSet p r k d₁) : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ d₁ := by
  refine ⟨?_, by exact_mod_cast card_bridgeSet_le_mul_pow hdk⟩
  rw [bridgeSet_def, card_biUnion (by simpa using bridgeLayer_pairwiseDisjoint p r k d₁),
    Nat.cast_sum]
  calc ((k : ℝ) / 2) * (p : ℝ) ^ d₁
      = ∑ _ : Fin k, (1 / 2 : ℝ) * (p : ℝ) ^ d₁ := by simp [div_eq_mul_inv]; ring
    _ ≤ ∑ j : Fin k, (#(bridgeLayer p r k d₁ j) : ℝ) :=
        sum_le_sum fun j _ ↦ (card_bridgeLayer_bounds hk hdk h2k j).1

/-- Sumset cardinality lower bound:
`p ^ d₁ * (p ^ r - 1) ^ (k - 1) ≤ #(bridgeSet p r k d₁ + bridgeSet p r k d₁)`. -/
theorem card_add_bridgeSet_ge {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k) :
    p ^ d₁ * (p ^ r - 1) ^ (k - 1) ≤ #(bridgeSet p r k d₁ + bridgeSet p r k d₁) := by
  have hk0 : 0 < k := by omega
  have hkm1 : k - 1 < k := by omega
  let e := bridgeEquiv p r k d₁
  have hsub : (univ : Finset (Fin d₁ → ZMod p)) ×ˢ bridgeBlockPart p r k (k - 1) ⊆
      (bridgeSet p r k d₁ + bridgeSet p r k d₁).image e := by
    rintro ⟨l, h⟩ hlh
    obtain ⟨_, hh⟩ := mem_product.1 hlh
    have hx₀ : e.symm (l, 0) ∈ bridgeSet p r k d₁ := by
      refine mem_bridgeSet.2 ⟨⟨0, hk0⟩, ?_⟩
      have himg : (l, 0) ∈ (bridgeLayer p r k d₁ ⟨0, hk0⟩).image e := by
        rw [image_bridgeEquiv_bridgeLayer]
        exact mem_product.2 ⟨by simp [mem_bridgeLinPart],
          mem_bridgeBlockPart.2 ⟨fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ ↦ rfl⟩⟩
      obtain ⟨_, _, hy⟩ := mem_image.1 himg
      rwa [← e.eq_symm_apply.2 hy]
    have hx_last : e.symm (0, h) ∈ bridgeSet p r k d₁ := by
      refine mem_bridgeSet.2 ⟨⟨k - 1, hkm1⟩, ?_⟩
      have himg : (0, h) ∈ (bridgeLayer p r k d₁ ⟨k - 1, hkm1⟩).image e := by
        rw [image_bridgeEquiv_bridgeLayer]
        exact mem_product.2 ⟨zero_mem_bridgeLinPart p r d₁ (k - 1), hh⟩
      obtain ⟨_, _, hy⟩ := mem_image.1 himg
      rwa [← e.eq_symm_apply.2 hy]
    refine mem_image.2 ⟨e.symm (l, 0) + e.symm (0, h), add_mem_add hx₀ hx_last, ?_⟩
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]; ext <;> simp
  calc p ^ d₁ * (p ^ r - 1) ^ (k - 1)
      = #((univ : Finset (Fin d₁ → ZMod p)) ×ˢ bridgeBlockPart p r k (k - 1)) := by
        rw [card_product, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          card_bridgeBlockPart p r k (k - 1) le_rfl]
    _ ≤ #((bridgeSet p r k d₁ + bridgeSet p r k d₁).image e) := card_le_card hsub
    _ = #(bridgeSet p r k d₁ + bridgeSet p r k d₁) := card_image_of_injective _ e.injective

/-- Doubling constant lower bound:
`((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1) / k ≤ (σ[bridgeSet p r k d₁] : ℝ)`. -/
theorem addConst_bridgeSet_ge {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k)
    (hdk : r * (k - 1) ≤ d₁) :
    ((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1) / (k : ℝ) ≤ (σ[bridgeSet p r k d₁] : ℝ) := by
  have hk0 : 0 < k := by omega
  have hAne : (bridgeSet p r k d₁).Nonempty := ⟨0, mem_bridgeSet.2 ⟨⟨0, hk0⟩,
    mem_bridgeLayer.2 ⟨fun _ _ ↦ rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ _ ↦ rfl⟩⟩⟩
  have hApos : (0 : ℝ) < (#(bridgeSet p r k d₁) : ℝ) := by exact_mod_cast hAne.card_pos
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hA_le : (#(bridgeSet p r k d₁) : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ d₁ := by
    exact_mod_cast card_bridgeSet_le_mul_pow hdk
  have hadd_ge : (p : ℝ) ^ d₁ * ((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1) ≤
      (#(bridgeSet p r k d₁ + bridgeSet p r k d₁) : ℝ) := by
    exact_mod_cast card_add_bridgeSet_ge (p := p) (r := r) (d₁ := d₁) hk
  rw [cast_addConst, div_le_div_iff₀ hkpos hApos]
  calc ((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1) * (#(bridgeSet p r k d₁) : ℝ)
      ≤ ((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1) * ((k : ℝ) * (p : ℝ) ^ d₁) := by gcongr
    _ = ((p : ℝ) ^ d₁ * ((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1)) * (k : ℝ) := by ring
    _ ≤ (#(bridgeSet p r k d₁ + bridgeSet p r k d₁) : ℝ) * (k : ℝ) := by gcongr

/-- Doubling constant lower bound in terms of `#(bridgeSet p r k d₁)` when
`d₁ = r * (k - 1)`: `#(bridgeSet p r k d₁) / (2 * k ^ 2) ≤ (σ[bridgeSet p r k d₁] : ℝ)`. -/
theorem addConst_bridgeSet_ge_card_div {p r k d₁ : ℕ} [NeZero p]
    (hk : 2 ≤ k) (h2k : 2 * k ≤ p ^ r - 1) (hd : d₁ = r * (k - 1)) :
    (#(bridgeSet p r k d₁) : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (σ[bridgeSet p r k d₁] : ℝ) := by
  let M : ℕ := p ^ r - 1
  have hMp1 : (M : ℝ) + 1 = (p : ℝ) ^ r := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p ^ r)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hbern := one_sub_div_pow_ge_half
    (by exact_mod_cast (by omega : 1 ≤ M + 1) : (1 : ℝ) ≤ M + 1)
    (by exact_mod_cast (by omega : 2 * (k - 1) ≤ M + 1))
  have hfrac :
      (1 - 1 / ((M : ℝ) + 1)) ^ (k - 1) * ((M : ℝ) + 1) ^ (k - 1) = (M : ℝ) ^ (k - 1) := by
    simpa [add_sub_cancel_right] using one_sub_div_mul_pow hMpos.ne' (k - 1)
  have hp_bound : (p : ℝ) ^ d₁ ≤ 2 * (M : ℝ) ^ (k - 1) := by
    calc (p : ℝ) ^ d₁ = ((M : ℝ) + 1) ^ (k - 1) := by rw [hd, pow_mul, hMp1]
      _ = 2 * ((1 / 2 : ℝ) * ((M : ℝ) + 1) ^ (k - 1)) := by ring
      _ ≤ 2 * ((1 - 1 / ((M : ℝ) + 1)) ^ (k - 1) * ((M : ℝ) + 1) ^ (k - 1)) := by gcongr
      _ = 2 * (M : ℝ) ^ (k - 1) := by rw [hfrac]
  have hA_le : (#(bridgeSet p r k d₁) : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ d₁ := by
    exact_mod_cast card_bridgeSet_le_mul_pow hd.ge
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  calc (#(bridgeSet p r k d₁) : ℝ) / (2 * (k : ℝ) ^ 2)
      ≤ ((k : ℝ) * (p : ℝ) ^ d₁) / (2 * (k : ℝ) ^ 2) := by gcongr
    _ ≤ ((k : ℝ) * (2 * (M : ℝ) ^ (k - 1))) / (2 * (k : ℝ) ^ 2) := by gcongr
    _ = (M : ℝ) ^ (k - 1) / (k : ℝ) := by field_simp
    _ ≤ (σ[bridgeSet p r k d₁] : ℝ) := addConst_bridgeSet_ge hk hd.ge

end CardinalityAndDoubling

section LayerEnergyBounds

private lemma addEnergyFour_image_addEquiv {G H : Type*} [Add G] [Add H] [DecidableEq G]
    [DecidableEq H] (e : G ≃+ H) (A B C D : Finset G) :
    addEnergyFour (A.image e) (B.image e) (C.image e) (D.image e) = addEnergyFour A B C D := by
  rw [addEnergyFour_def, addEnergyFour_def]
  refine (card_equiv ((e.toEquiv.prodCongr e.toEquiv).prodCongr
    (e.toEquiv.prodCongr e.toEquiv)) ?_).symm
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [mem_filter, mem_product, Equiv.prodCongr_apply, Prod.map_apply, mem_image]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩
    refine ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩, ?_⟩
    change e a + e b = e c + e d; rw [← map_add, ← map_add, h]
  · rintro ⟨⟨⟨⟨a', ha', hae⟩, ⟨b', hb', hbe⟩⟩, ⟨c', hc', hce⟩, ⟨d', hd', hde⟩⟩, h⟩
    have ha := e.injective hae; have hb := e.injective hbe
    have hc := e.injective hce; have hd := e.injective hde
    subst ha; subst hb; subst hc; subst hd
    refine ⟨⟨⟨ha', hb'⟩, hc', hd'⟩, e.injective ?_⟩
    change e.toEquiv a' + e.toEquiv b' = e.toEquiv c' + e.toEquiv d' at h
    rw [map_add, map_add]; exact h

private lemma addEnergyFour_prod {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (A₁ B₁ C₁ D₁ : Finset G) (A₂ B₂ C₂ D₂ : Finset H) :
    addEnergyFour (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) (D₁ ×ˢ D₂) =
      addEnergyFour A₁ B₁ C₁ D₁ * addEnergyFour A₂ B₂ C₂ D₂ := by
  rw [addEnergyFour_def, addEnergyFour_def, addEnergyFour_def, ← card_product]
  let equiv : ((G × H) × (G × H)) × ((G × H) × (G × H)) ≃
      ((G × G) × (G × G)) × ((H × H) × (H × H)) :=
    { toFun := fun q ↦ (((q.1.1.1, q.1.2.1), (q.2.1.1, q.2.2.1)),
        ((q.1.1.2, q.1.2.2), (q.2.1.2, q.2.2.2)))
      invFun := fun q ↦ (((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)),
        ((q.1.2.1, q.2.2.1), (q.1.2.2, q.2.2.2)))
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl }
  refine card_equiv equiv ?_
  rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩⟩
  simp only [mem_filter, mem_product, equiv, Equiv.coe_fn_mk, Prod.mk_add_mk, Prod.mk.injEq]; tauto

private lemma addEnergy_prod {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (A₁ B₁ : Finset G) (A₂ B₂ : Finset H) :
    E[A₁ ×ˢ A₂, B₁ ×ˢ B₂] = E[A₁, B₁] * E[A₂, B₂] := by
  rw [← addEnergyFour_self_pair, ← addEnergyFour_self_pair, ← addEnergyFour_self_pair,
    addEnergyFour_prod]

private lemma addEnergy_bridgeBlockPart_succ_le (p r k : ℕ) [NeZero p] {j : ℕ} (hj : j + 1 < k) :
    E[bridgeBlockPart p r k j, bridgeBlockPart p r k (j + 1)] ≤ (p ^ r - 1) ^ (3 * j + 1) := by
  rw [← addEnergyFour_self_pair, addEnergyFour_def]
  let Hstar : Finset (Fin r → ZMod p) := univ.filter (· ≠ 0)
  let B₁ : Finset (Fin j → Fin r → ZMod p) := Fintype.piFinset fun _ ↦ Hstar
  let B₂ : Finset (Fin (j + 1) → Fin r → ZMod p) := Fintype.piFinset fun _ ↦ Hstar
  let f : ((Fin (k - 1) → Fin r → ZMod p) × (Fin (k - 1) → Fin r → ZMod p)) ×
      ((Fin (k - 1) → Fin r → ZMod p) × (Fin (k - 1) → Fin r → ZMod p)) →
      (Fin j → Fin r → ZMod p) × (Fin j → Fin r → ZMod p) × (Fin (j + 1) → Fin r → ZMod p) :=
    fun q ↦ (fun t ↦ q.1.1 ⟨t.1, by omega⟩, fun t ↦ q.2.1 ⟨t.1, by omega⟩,
      fun t ↦ q.1.2 ⟨t.1, by omega⟩)
  have hle : #{q ∈ (bridgeBlockPart p r k j ×ˢ bridgeBlockPart p r k (j + 1)) ×ˢ
      (bridgeBlockPart p r k j ×ˢ bridgeBlockPart p r k (j + 1)) |
      q.1.1 + q.1.2 = q.2.1 + q.2.2} ≤ #(B₁ ×ˢ B₁ ×ˢ B₂) := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq
      simp only [mem_coe, mem_filter, mem_product, mem_bridgeBlockPart] at hq
      rcases hq with ⟨⟨⟨⟨hx₁nz, _⟩, ⟨hy₁nz, _⟩⟩, ⟨⟨hx₂nz, _⟩, _⟩⟩, _⟩
      refine mem_product.2
        ⟨Fintype.mem_piFinset.2 fun t ↦ mem_filter.2 ⟨mem_univ _, hx₁nz _ t.isLt⟩,
          mem_product.2 ⟨Fintype.mem_piFinset.2 fun t ↦ mem_filter.2 ⟨mem_univ _, hx₂nz _ t.isLt⟩,
            Fintype.mem_piFinset.2 fun t ↦ mem_filter.2 ⟨mem_univ _, hy₁nz _ t.isLt⟩⟩⟩
    · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hq' hf
      simp only [mem_coe, mem_filter, mem_product, mem_bridgeBlockPart] at hq hq'
      rcases Prod.mk.inj hf with ⟨hx₁eq, hxy⟩; rcases Prod.mk.inj hxy with ⟨hx₂eq, hy₁eq⟩
      have hx₁ : x₁ = x₁' := by
        ext i offset; by_cases hi : i.1 < j
        · exact congr_fun (congr_fun hx₁eq ⟨i.1, hi⟩) offset
        · simp [hq.1.1.1.2 i (not_lt.1 hi), hq'.1.1.1.2 i (not_lt.1 hi)]
      have hx₂ : x₂ = x₂' := by
        ext i offset; by_cases hi : i.1 < j
        · exact congr_fun (congr_fun hx₂eq ⟨i.1, hi⟩) offset
        · simp [hq.1.2.1.2 i (not_lt.1 hi), hq'.1.2.1.2 i (not_lt.1 hi)]
      have hy₁ : y₁ = y₁' := by
        ext i offset; by_cases hi : i.1 < j + 1
        · exact congr_fun (congr_fun hy₁eq ⟨i.1, hi⟩) offset
        · simp [hq.1.1.2.2 i (not_lt.1 hi), hq'.1.1.2.2 i (not_lt.1 hi)]
      have hy₂ : y₂ = y₂' := add_left_cancel (by rw [← hq.2, hx₁, hy₁, hq'.2, hx₂])
      simp [hx₁, hx₂, hy₁, hy₂]
  have hHstar : #Hstar = p ^ r - 1 := by
    have hsub : Hstar = (univ : Finset (Fin r → ZMod p)) \ {0} := by ext v; simp [Hstar]
    rw [hsub, card_sdiff_of_subset (singleton_subset_iff.2 (mem_univ 0)), card_univ, card_singleton,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hB : #(B₁ ×ˢ B₁ ×ˢ B₂) = (p ^ r - 1) ^ (3 * j + 1) := by
    rw [card_product, card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      prod_const, prod_const, card_fin, card_fin, hHstar]
    calc (p ^ r - 1) ^ j * ((p ^ r - 1) ^ j * (p ^ r - 1) ^ (j + 1))
        = (p ^ r - 1) ^ (j + (j + (j + 1))) := by simp only [pow_add]
      _ = (p ^ r - 1) ^ (3 * j + 1) := by ring_nf
  exact hle.trans_eq hB

/-- Uniform upper bound on the self-energy of each layer:
`E[bridgeLayer p r k d₁ j] ≤ p ^ (3 * d₁)`. -/
theorem addEnergy_bridgeLayer_self_le {p r k d₁ : ℕ} [NeZero p] (hdk : r * (k - 1) ≤ d₁)
    (j : Fin k) : E[bridgeLayer p r k d₁ j] ≤ p ^ (3 * d₁) := by
  calc E[bridgeLayer p r k d₁ j] ≤ #(bridgeLayer p r k d₁ j) ^ 3 := addEnergy_self_le_card_cube _
    _ ≤ (p ^ d₁) ^ 3 := Nat.pow_le_pow_left (card_bridgeLayer_le_pow hdk j) 3
    _ = p ^ (3 * d₁) := by rw [← pow_mul, mul_comm d₁ 3]

/-- Uniform upper bound on the cross-energy of adjacent layers:
`E[bridgeLayer p r k d₁ j, bridgeLayer p r k d₁ (j + 1)] * (p ^ r - 1) ≤ p ^ (3 * d₁)`. -/
theorem addEnergy_bridgeLayer_succ_le {p r k d₁ : ℕ} [NeZero p] (hdk : r * (k - 1) ≤ d₁)
    {j : ℕ} (hj : j + 1 < k) :
    E[bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj⟩, bridgeLayer p r k d₁ ⟨j + 1, hj⟩] *
      (p ^ r - 1) ≤ p ^ (3 * d₁) := by
  let e := bridgeEquiv p r k d₁
  have hj_le := mul_r_le_of_lt hdk (Nat.lt_of_succ_lt hj)
  have hj1_le := mul_r_le_of_lt hdk hj
  have hEeq :
      E[bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj⟩, bridgeLayer p r k d₁ ⟨j + 1, hj⟩] =
        E[bridgeLinPart p r d₁ j, bridgeLinPart p r d₁ (j + 1)] *
          E[bridgeBlockPart p r k j, bridgeBlockPart p r k (j + 1)] := by
    rw [← addEnergyFour_self_pair,
      ← addEnergyFour_image_addEquiv e (bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj⟩)
        (bridgeLayer p r k d₁ ⟨j + 1, hj⟩) (bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj⟩)
        (bridgeLayer p r k d₁ ⟨j + 1, hj⟩),
      addEnergyFour_self_pair, image_bridgeEquiv_bridgeLayer, image_bridgeEquiv_bridgeLayer,
      addEnergy_prod]
  have hL : E[bridgeLinPart p r d₁ j, bridgeLinPart p r d₁ (j + 1)] ≤
      p ^ (d₁ - j * r) * (p ^ (d₁ - (j + 1) * r)) ^ 2 := by
    simpa [card_bridgeLinPart] using
      addEnergy_le_card_mul_sq (bridgeLinPart p r d₁ j) (bridgeLinPart p r d₁ (j + 1))
  have hB := addEnergy_bridgeBlockPart_succ_le p r k hj
  have hexp : d₁ - j * r + (d₁ - (j + 1) * r) * 2 + r * (3 * j + 2) = 3 * d₁ := by
    have h1 : (j + 1) * r = j * r + r := by ring
    have h2 : r * (3 * j + 2) = j * r + 2 * (j * r + r) := by ring
    omega
  calc E[bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj⟩, bridgeLayer p r k d₁ ⟨j + 1, hj⟩] *
        (p ^ r - 1)
      = E[bridgeLinPart p r d₁ j, bridgeLinPart p r d₁ (j + 1)] *
          (E[bridgeBlockPart p r k j, bridgeBlockPart p r k (j + 1)] * (p ^ r - 1)) := by
          rw [hEeq, mul_assoc]
    _ ≤ (p ^ (d₁ - j * r) * (p ^ (d₁ - (j + 1) * r)) ^ 2) *
          ((p ^ r - 1) ^ (3 * j + 1) * (p ^ r - 1)) := by gcongr
    _ = p ^ (d₁ - j * r + (d₁ - (j + 1) * r) * 2) * (p ^ r - 1) ^ (3 * j + 2) := by
          rw [← pow_succ, ← pow_mul, ← pow_add]
    _ ≤ p ^ (d₁ - j * r + (d₁ - (j + 1) * r) * 2) * (p ^ r) ^ (3 * j + 2) := by
          gcongr; exact Nat.sub_le _ _
    _ = p ^ (3 * d₁) := by rw [← pow_mul, ← pow_add, hexp]

end LayerEnergyBounds

section DisjointCommonEnergyBound

private lemma addEnergyFour_bridgeLayer_subset_ge {p r k d₁ : ℕ} [NeZero p] {j j' : Fin k}
    (hjj' : j.1 ≤ j'.1) {S' T' : Finset (Fin (bridgeDim r k d₁) → ZMod p)}
    (hS' : S' ⊆ bridgeLayer p r k d₁ j) (hT' : T' ⊆ bridgeLayer p r k d₁ j') :
    (#S' : ℝ) * (#T' : ℝ) * ((p : ℝ) ^ (d₁ - j'.1 * r) * ((p ^ r - 2 : ℕ) : ℝ) ^ j.1) ≤
      (addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j') : ℝ) := by
  classical
  let e := bridgeEquiv p r k d₁
  let S₁ := S'.image e; let T₁ := T'.image e
  let L₁ := bridgeLinPart p r d₁ j.1; let Λ₁ := bridgeBlockPart p r k j.1
  let L₂ := bridgeLinPart p r d₁ j'.1; let Λ₂ := bridgeBlockPart p r k j'.1
  have himg_eq :
      addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j') =
        addEnergyFour S₁ T₁ (L₁ ×ˢ Λ₁) (L₂ ×ˢ Λ₂) := by
    rw [← addEnergyFour_image_addEquiv e S' T' (bridgeLayer p r k d₁ j)
        (bridgeLayer p r k d₁ j'),
      image_bridgeEquiv_bridgeLayer, image_bridgeEquiv_bridgeLayer]
  have hS₁ : S₁ ⊆ L₁ ×ˢ Λ₁ := image_bridgeEquiv_bridgeLayer p r k d₁ j ▸ image_subset_image hS'
  have hT₁ : T₁ ⊆ L₂ ×ˢ Λ₂ := image_bridgeEquiv_bridgeLayer p r k d₁ j' ▸ image_subset_image hT'
  have hLsub : L₂ ⊆ L₁ := bridgeLinPart_anti hjj'
  let goodBlock : (Fin (k - 1) → Fin r → ZMod p) → (Fin (k - 1) → Fin r → ZMod p) →
      Finset (Fin (k - 1) → Fin r → ZMod p) := fun v₁ w₁ ↦
    Λ₁.filter fun v₂ ↦ ∀ i : Fin (k - 1), i.1 < j.1 → v₂ i ≠ v₁ i + w₁ i
  have hgood_card (v₁ w₁ : Fin (k - 1) → Fin r → ZMod p) :
      (p ^ r - 2) ^ j.1 ≤ #(goodBlock v₁ w₁) := by
    have hj_pred : j.1 ≤ k - 1 := Nat.le_pred_of_lt j.isLt
    let Good : Fin j.1 → Finset (Fin r → ZMod p) := fun t ↦ (univ : Finset (Fin r → ZMod p)) \
      {0, v₁ ⟨t.1, lt_of_lt_of_le t.isLt hj_pred⟩ + w₁ ⟨t.1, lt_of_lt_of_le t.isLt hj_pred⟩}
    let g : (Fin j.1 → Fin r → ZMod p) → (Fin (k - 1) → Fin r → ZMod p) := fun w i ↦
      if hi : i.1 < j.1 then w ⟨i.1, hi⟩ else 0
    have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ by
      ext t offset
      have hw := congr_fun (congr_fun h ⟨t.1, lt_of_lt_of_le t.isLt hj_pred⟩) offset
      simpa [g, t.isLt] using hw
    have hg_sub : (Fintype.piFinset Good).image g ⊆ goodBlock v₁ w₁ := by
      rintro _ hw; obtain ⟨w, hwmem, rfl⟩ := mem_image.1 hw; rw [Fintype.mem_piFinset] at hwmem
      refine mem_filter.2 ⟨mem_bridgeBlockPart.2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
      · have hw' := mem_sdiff.1 (hwmem ⟨i.1, hi⟩)
        simp only [mem_insert, mem_singleton, not_or] at hw'
        simpa [g, hi] using hw'.2.1
      · simp [g, not_lt.2 hi]
      · have hw' := mem_sdiff.1 (hwmem ⟨i.1, hi⟩)
        simp only [mem_insert, mem_singleton, not_or] at hw'
        simpa [g, hi] using hw'.2.2
    have hGood_ge : ∀ t : Fin j.1, p ^ r - 2 ≤ #(Good t) := fun t ↦ by
      let idx : Fin (k - 1) := ⟨t.1, lt_of_lt_of_le t.isLt hj_pred⟩
      let bad : Fin r → ZMod p := v₁ idx + w₁ idx
      have hpair : #({0, bad} : Finset (Fin r → ZMod p)) ≤ 2 := (card_insert_le _ _).trans (by simp)
      have huniv : #(univ : Finset (Fin r → ZMod p)) = p ^ r := by
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hsdiff : #(Good t) = p ^ r - #({0, bad} : Finset (Fin r → ZMod p)) := by
        dsimp [Good, bad, idx]; rw [card_sdiff_of_subset (subset_univ _), huniv]
      omega
    calc (p ^ r - 2) ^ j.1 = ∏ _ : Fin j.1, (p ^ r - 2) := by rw [prod_const, card_fin]
      _ ≤ ∏ t : Fin j.1, #(Good t) := by gcongr with t _; exact hGood_ge t
      _ = #(Fintype.piFinset Good) := (Fintype.card_piFinset Good).symm
      _ = #((Fintype.piFinset Good).image g) := (card_image_of_injective _ hg_inj).symm
      _ ≤ #(goodBlock v₁ w₁) := card_le_card hg_sub
  let P := (Fin d₁ → ZMod p) × (Fin (k - 1) → Fin r → ZMod p)
  let F : (P × P) × (Fin d₁ → ZMod p) → Finset ((P × P) × (P × P)) :=
    fun u ↦ (goodBlock u.1.1.2 u.1.2.2).image fun v₂ ↦
      (u.1, ((u.1.1.1 + u.1.2.1 - u.2, v₂), (u.2, u.1.1.2 + u.1.2.2 - v₂)))
  have hF_disj : ((((S₁ ×ˢ T₁) ×ˢ L₂) : Finset _) : Set _).PairwiseDisjoint F := by
    intro u₁ _ u₂ _ hne; rw [Function.onFun, disjoint_left]; intro q hq₁ hq₂
    obtain ⟨v₁, _, rfl⟩ := mem_image.1 hq₁; obtain ⟨v₂, _, hqeq⟩ := mem_image.1 hq₂
    rcases Prod.mk.inj hqeq with ⟨h1, h2⟩
    exact hne (Prod.ext h1.symm (congr_arg Prod.fst (Prod.mk.inj h2).2).symm)
  have hF_card : ∀ u, #(F u) = #(goodBlock u.1.1.2 u.1.2.2) := fun u ↦
    card_image_of_injective _ fun _ _ h ↦ congr_arg Prod.snd (Prod.mk.inj (Prod.mk.inj h).2).1
  have hF_sub : ((S₁ ×ˢ T₁) ×ˢ L₂).biUnion F ⊆
      {q ∈ (S₁ ×ˢ T₁) ×ˢ ((L₁ ×ˢ Λ₁) ×ˢ (L₂ ×ˢ Λ₂)) | q.1.1 + q.1.2 = q.2.1 + q.2.2} := by
    intro q hq
    obtain ⟨⟨⟨⟨l₁, v₁⟩, ⟨m₁, w₁⟩⟩, m₂⟩, hu, hqF⟩ := mem_biUnion.1 hq
    obtain ⟨v₂, hv₂, rfl⟩ := mem_image.1 hqF; simp only [mem_product] at hu
    rcases hu with ⟨⟨hs, ht⟩, hm₂⟩
    have hs' := mem_product.1 (hS₁ hs); have ht' := mem_product.1 (hT₁ ht)
    have hv₂' := mem_filter.1 hv₂
    have hl₂_mem : l₁ + m₁ - m₂ ∈ L₁ :=
      sub_mem_bridgeLinPart (add_mem_bridgeLinPart hs'.1 (hLsub ht'.1)) (hLsub hm₂)
    have hw₂_mem : v₁ + w₁ - v₂ ∈ Λ₂ := by
      refine mem_bridgeBlockPart.2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hij : i.1 < j.1
        · simp only [Pi.sub_apply, Pi.add_apply, sub_ne_zero]; exact (hv₂'.2 i hij).symm
        · have hv₁z := (mem_bridgeBlockPart.1 hs'.2).2 i (not_lt.1 hij)
          have hv₂z := (mem_bridgeBlockPart.1 hv₂'.1).2 i (not_lt.1 hij)
          have hw₁nz := (mem_bridgeBlockPart.1 ht'.2).1 i hi
          dsimp only at hv₁z hw₁nz
          change v₁ i + w₁ i - v₂ i ≠ 0
          rw [hv₁z, hv₂z, zero_add, sub_zero]
          exact hw₁nz
      · have hji : j.1 ≤ i.1 := le_trans hjj' hi
        have hv₁z := (mem_bridgeBlockPart.1 hs'.2).2 i hji
        have hv₂z := (mem_bridgeBlockPart.1 hv₂'.1).2 i hji
        have hw₁z := (mem_bridgeBlockPart.1 ht'.2).2 i hi
        dsimp only at hv₁z hw₁z
        change v₁ i + w₁ i - v₂ i = 0
        rw [hv₁z, hv₂z, hw₁z, add_zero, sub_zero]
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨hs, ht⟩,
      mem_product.2 ⟨mem_product.2 ⟨hl₂_mem, hv₂'.1⟩, mem_product.2 ⟨hm₂, hw₂_mem⟩⟩⟩,
      Prod.ext (sub_add_cancel _ _).symm (add_sub_cancel _ _).symm⟩
  have hnat : #S' * #T' * p ^ (d₁ - j'.1 * r) * (p ^ r - 2) ^ j.1 ≤
      addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j') := by
    rw [himg_eq, addEnergyFour_def]
    calc #S' * #T' * p ^ (d₁ - j'.1 * r) * (p ^ r - 2) ^ j.1
        = #S₁ * #T₁ * #L₂ * (p ^ r - 2) ^ j.1 := by
          rw [card_image_of_injective _ e.injective, card_image_of_injective _ e.injective,
            card_bridgeLinPart]
      _ = ∑ _ ∈ (S₁ ×ˢ T₁) ×ˢ L₂, (p ^ r - 2) ^ j.1 := by
          rw [sum_const, card_product, card_product, smul_eq_mul]
      _ ≤ ∑ u ∈ (S₁ ×ˢ T₁) ×ˢ L₂, #(F u) := sum_le_sum fun u _ ↦ by
          rw [hF_card]; exact hgood_card u.1.1.2 u.1.2.2
      _ = #(((S₁ ×ˢ T₁) ×ˢ L₂).biUnion F) := (card_biUnion hF_disj).symm
      _ ≤ #{q ∈ (S₁ ×ˢ T₁) ×ˢ ((L₁ ×ˢ Λ₁) ×ˢ (L₂ ×ˢ Λ₂)) | q.1.1 + q.1.2 = q.2.1 + q.2.2} :=
          card_le_card hF_sub
  have hreal : (#S' : ℝ) * (#T' : ℝ) * (p : ℝ) ^ (d₁ - j'.1 * r) * ((p ^ r - 2 : ℕ) : ℝ) ^ j.1 ≤
      (addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j') : ℝ) := by
    exact_mod_cast hnat
  rwa [← mul_assoc]

private lemma sub_two_div_pow_ge_one_eighth {j M : ℕ} (hM : 4 ≤ M) (hj : 2 * j ≤ M) :
    (1 / 8 : ℝ) ≤ (((M - 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) ^ j := by
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let x : ℝ := 1 / ((M : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 / 5 := by
    dsimp [x]; rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 5 ≤ M + 1))
  have hcube : (1 - x) ^ 3 ≤ 1 - 2 * x := by
    have hdiff : (1 - 2 * x) - (1 - x) ^ 3 = x * (1 - 3 * x + x ^ 2) := by ring
    have hquad : 0 ≤ 1 - 3 * x + x ^ 2 := by nlinarith
    nlinarith
  have hfrac : (((M - 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) = 1 - 2 * x := by
    rw [Nat.cast_sub hM1, Nat.cast_one]; dsimp [x]; field_simp; ring
  have hbern : (1 / 2 : ℝ) ≤ (1 - x) ^ j :=
    one_sub_div_pow_ge_half (by exact_mod_cast (by omega : 1 ≤ M + 1))
      (by exact_mod_cast (by omega : 2 * j ≤ M + 1))
  calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
    _ ≤ ((1 - x) ^ j) ^ 3 := pow_le_pow_left₀ (by norm_num) hbern 3
    _ = ((1 - x) ^ 3) ^ j := by rw [← pow_mul, mul_comm j 3, pow_mul]
    _ ≤ (1 - 2 * x) ^ j := pow_le_pow_left₀ (pow_nonneg (by linarith) 3) hcube j
    _ = (((M - 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) ^ j := by rw [hfrac]

private lemma card_inter_add_card_inter_layer {p r k d₁ : ℕ} [NeZero p]
    {S T : Finset (Fin (bridgeDim r k d₁) → ZMod p)} (hST : Disjoint S T)
    (hU : S ∪ T = bridgeSet p r k d₁) (j : Fin k) :
    #(S ∩ bridgeLayer p r k d₁ j) + #(T ∩ bridgeLayer p r k d₁ j) =
      #(bridgeLayer p r k d₁ j) := by
  have hdisj : Disjoint (S ∩ bridgeLayer p r k d₁ j) (T ∩ bridgeLayer p r k d₁ j) :=
    hST.mono inter_subset_left inter_subset_left
  have hunion : S ∩ bridgeLayer p r k d₁ j ∪ T ∩ bridgeLayer p r k d₁ j =
      bridgeLayer p r k d₁ j := by
    rw [← union_inter_distrib_right, hU, inter_eq_right]
    exact fun _ hx ↦ mem_bridgeSet.2 ⟨j, hx⟩
  rw [← card_union_of_disjoint hdisj, hunion]

private lemma bridgeLayer_half_card_ge {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k)
    (hdk : r * (k - 1) ≤ d₁) (h2k : 2 * k ≤ p ^ r - 1) {j : Fin k}
    {X : Finset (Fin (bridgeDim r k d₁) → ZMod p)}
    (hX : #(bridgeLayer p r k d₁ j) ≤ 2 * #X) : (p : ℝ) ^ d₁ / 4 ≤ (#X : ℝ) := by
  have h1 : (#(bridgeLayer p r k d₁ j) : ℝ) ≤ 2 * (#X : ℝ) := by exact_mod_cast hX
  linarith [(card_bridgeLayer_bounds hk hdk h2k j).1]

private lemma disjointAddCommonEnergyRatio_bridgeSet_caseAll {p r k d₁ : ℕ} [NeZero p]
    (hk : 2 ≤ k) (hdk : r * (k - 1) ≤ d₁) (h2k : 2 * k ≤ p ^ r - 1)
    {S T : Finset (Fin (bridgeDim r k d₁) → ZMod p)} (hU : S ∪ T = bridgeSet p r k d₁)
    (hAll : ∀ j : Fin k, #(bridgeLayer p r k d₁ j) ≤ 2 * #(S ∩ bridgeLayer p r k d₁ j)) :
    (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤
      512 * ((p ^ r - 1 : ℕ) : ℝ) ^ 4 * (#(bridgeSet p r k d₁) : ℝ) * (E[S, T] : ℝ) := by
  let M : ℕ := p ^ r - 1; let A := bridgeSet p r k d₁
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hM4 : 4 ≤ M := by omega
  have hpr_sub2 : p ^ r - 2 = M - 1 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hA_bounds := card_bridgeSet_bounds hk hdk h2k
  have hT_sum : #T ≤ ∑ j : Fin k, #(T ∩ bridgeLayer p r k d₁ j) := by
    have hT_eq : T = (univ : Finset (Fin k)).biUnion (fun j ↦ T ∩ bridgeLayer p r k d₁ j) := by
      ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun hxT ↦ let ⟨j, hj⟩ := mem_bridgeSet.1 (hU ▸ mem_union_right S hxT); ⟨j, hxT, hj⟩,
        fun ⟨_, hxT, _⟩ ↦ hxT⟩
    calc #T = #((univ : Finset (Fin k)).biUnion (fun j ↦ T ∩ bridgeLayer p r k d₁ j)) := by
          rw [← hT_eq]
      _ ≤ ∑ j : Fin k, #(T ∩ bridgeLayer p r k d₁ j) := card_biUnion_le
  have hT_pig : ∃ j : Fin k, #T ≤ k * #(T ∩ bridgeLayer p r k d₁ j) := by
    by_contra! hlt
    have hsum_lt : ∑ j : Fin k, k * #(T ∩ bridgeLayer p r k d₁ j) < ∑ _ : Fin k, #T :=
      sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun j _ ↦ hlt j
    have hmul_le : k * #T ≤ ∑ j : Fin k, k * #(T ∩ bridgeLayer p r k d₁ j) := by
      rw [← mul_sum]; exact Nat.mul_le_mul_left k hT_sum
    have hsum_eq : ∑ _ : Fin k, #T = k * #T := by simp
    omega
  obtain ⟨j, hjT⟩ := hT_pig
  let S' := S ∩ bridgeLayer p r k d₁ j; let T' := T ∩ bridgeLayer p r k d₁ j
  have hS'_ge := bridgeLayer_half_card_ge hk hdk h2k (hAll j)
  have hT'_ge : (#T : ℝ) / (k : ℝ) ≤ (#T' : ℝ) :=
    (div_le_iff₀ hkpos).2 (by exact_mod_cast (by simpa [T', mul_comm] using hjT : #T ≤ #T' * k))
  have hfiber_ge : (p : ℝ) ^ d₁ / 4 ≤ (p : ℝ) ^ (d₁ - j.1 * r) * ((p ^ r - 2 : ℕ) : ℝ) ^ j.1 := by
    have hbern := one_sub_div_pow_ge_half (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ M)
      (by exact_mod_cast (by omega : 2 * j.1 ≤ M))
    have hMpow : ((M - 1 : ℕ) : ℝ) ^ j.1 = (1 - 1 / (M : ℝ)) ^ j.1 * (M : ℝ) ^ j.1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      exact (one_sub_div_mul_pow hMpos.ne' j.1).symm
    have hlayer := (card_bridgeLayer_bounds hk hdk h2k j).1
    rw [card_bridgeLayer, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hlayer; rw [hpr_sub2]
    calc (p : ℝ) ^ d₁ / 4 = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ d₁) := by ring
      _ ≤ (1 - 1 / (M : ℝ)) ^ j.1 * ((p : ℝ) ^ (d₁ - j.1 * r) * (M : ℝ) ^ j.1) := by gcongr
      _ = (p : ℝ) ^ (d₁ - j.1 * r) * ((1 - 1 / (M : ℝ)) ^ j.1 * (M : ℝ) ^ j.1) := by ring
      _ = (p : ℝ) ^ (d₁ - j.1 * r) * ((M - 1 : ℕ) : ℝ) ^ j.1 := by rw [← hMpow]
  have hE4 : (p : ℝ) ^ (2 * d₁) * (#T : ℝ) / (16 * (k : ℝ)) ≤
      (addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j) : ℝ) := by
    have h4 := addEnergyFour_bridgeLayer_subset_ge (p := p) (r := r) (k := k) (d₁ := d₁)
      (j := j) (j' := j) le_rfl (S' := S') (T' := T') inter_subset_right inter_subset_right
    calc (p : ℝ) ^ (2 * d₁) * (#T : ℝ) / (16 * (k : ℝ))
        = ((p : ℝ) ^ d₁ / 4) * ((#T : ℝ) / (k : ℝ)) * ((p : ℝ) ^ d₁ / 4) := by
          rw [two_mul, pow_add]; ring
      _ ≤ (#S' : ℝ) * (#T' : ℝ) *
            ((p : ℝ) ^ (d₁ - j.1 * r) * ((p ^ r - 2 : ℕ) : ℝ) ^ j.1) := by gcongr
      _ ≤ (addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j) : ℝ) := h4
  have hE_lower : (p : ℝ) ^ d₁ * (#T : ℝ) ^ 2 / (256 * (k : ℝ) ^ 2) ≤ (E[S, T] : ℝ) := by
    have hcs : (addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j) : ℝ) ^ 2 ≤
        (E[S', T'] : ℝ) * (E[bridgeLayer p r k d₁ j] : ℝ) := by
      exact_mod_cast addEnergyFour_sq_le S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j)
    have hES : (E[S', T'] : ℝ) ≤ (E[S, T] : ℝ) := by
      exact_mod_cast addEnergy_mono (inter_subset_left (s₂ := bridgeLayer p r k d₁ j))
        (inter_subset_left (s₂ := bridgeLayer p r k d₁ j))
    have hEA : (E[bridgeLayer p r k d₁ j] : ℝ) ≤ (p : ℝ) ^ (3 * d₁) := by
      exact_mod_cast addEnergy_bridgeLayer_self_le hdk j
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (p : ℝ) ^ (3 * d₁))
    calc ((p : ℝ) ^ d₁ * (#T : ℝ) ^ 2 / (256 * (k : ℝ) ^ 2)) * (p : ℝ) ^ (3 * d₁)
        = ((p : ℝ) ^ (2 * d₁) * (#T : ℝ) / (16 * (k : ℝ))) ^ 2 := by
          rw [show 2 * d₁ = d₁ + d₁ by ring, show 3 * d₁ = d₁ + d₁ + d₁ by ring,
            pow_add, pow_add]; ring
      _ ≤ (addEnergyFour S' T' (bridgeLayer p r k d₁ j) (bridgeLayer p r k d₁ j) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by positivity) (by positivity)) hE4 2
      _ ≤ (E[S, T] : ℝ) * (p : ℝ) ^ (3 * d₁) := hcs.trans (by gcongr)
  have hS_le : (#S : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ d₁ :=
    (by exact_mod_cast card_le_card (hU ▸ subset_union_left) : (#S : ℝ) ≤ (#A : ℝ)).trans
      hA_bounds.2
  have hk_le_M : 512 * (k : ℝ) ^ 3 ≤ 512 * (M : ℝ) ^ 4 := by
    have hkM : (k : ℝ) ≤ (M : ℝ) / 2 := by
      linarith [show (2 : ℝ) * (k : ℝ) ≤ (M : ℝ) by exact_mod_cast h2k]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    calc 512 * (k : ℝ) ^ 3 ≤ 512 * ((M : ℝ) / 2) ^ 3 := by gcongr
      _ = 64 * (M : ℝ) ^ 3 := by ring
      _ ≤ 512 * (M : ℝ) ^ 3 * 1 := by nlinarith [pow_nonneg hMpos.le 3]
      _ ≤ 512 * (M : ℝ) ^ 3 * (M : ℝ) := by gcongr
      _ = 512 * (M : ℝ) ^ 4 := by ring
  calc (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2
      ≤ ((k : ℝ) * (p : ℝ) ^ d₁) ^ 2 * (#T : ℝ) ^ 2 := by gcongr
    _ = 512 * (k : ℝ) ^ 3 * (((k : ℝ) / 2) * (p : ℝ) ^ d₁) *
          ((p : ℝ) ^ d₁ * (#T : ℝ) ^ 2 / (256 * (k : ℝ) ^ 2)) := by field_simp; ring
    _ ≤ 512 * (k : ℝ) ^ 3 * (#A : ℝ) * (E[S, T] : ℝ) := by gcongr; exact hA_bounds.1
    _ ≤ 512 * (M : ℝ) ^ 4 * (#A : ℝ) * (E[S, T] : ℝ) := by gcongr

private lemma disjointAddCommonEnergyRatio_bridgeSet_caseStep {p r k d₁ : ℕ} [NeZero p]
    (hk : 2 ≤ k) (hdk : r * (k - 1) ≤ d₁) (h2k : 2 * k ≤ p ^ r - 1)
    {S T : Finset (Fin (bridgeDim r k d₁) → ZMod p)} (hST : Disjoint S T)
    (hU : S ∪ T = bridgeSet p r k d₁) {j : ℕ} (hj_lt : j + 1 < k)
    (hjS : #(bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj_lt⟩) ≤
      2 * #(S ∩ bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj_lt⟩))
    (hj1T : #(bridgeLayer p r k d₁ ⟨j + 1, hj_lt⟩) ≤
      2 * #(T ∩ bridgeLayer p r k d₁ ⟨j + 1, hj_lt⟩)) :
    (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤
      512 * ((p ^ r - 1 : ℕ) : ℝ) ^ 4 * (#(bridgeSet p r k d₁) : ℝ) * (E[S, T] : ℝ) := by
  let M : ℕ := p ^ r - 1; let A := bridgeSet p r k d₁
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have hM4 : 4 ≤ M := by omega
  have hMp1 : (M : ℝ) + 1 = (p : ℝ) ^ r := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p ^ r)
  have hpr_sub2 : p ^ r - 2 = M - 1 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMp1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hA_bounds := card_bridgeSet_bounds hk hdk h2k
  let jf : Fin k := ⟨j, Nat.lt_of_succ_lt hj_lt⟩; let j1f : Fin k := ⟨j + 1, hj_lt⟩
  let S' := S ∩ bridgeLayer p r k d₁ jf; let T' := T ∩ bridgeLayer p r k d₁ j1f
  have hS'_ge := bridgeLayer_half_card_ge hk hdk h2k hjS
  have hT'_ge := bridgeLayer_half_card_ge hk hdk h2k hj1T
  have hfiber_ge : (p : ℝ) ^ d₁ / (8 * ((M : ℝ) + 1)) ≤
      (p : ℝ) ^ (d₁ - j1f.1 * r) * ((p ^ r - 2 : ℕ) : ℝ) ^ jf.1 := by
    have hj1r := mul_r_le_of_lt hdk hj_lt
    have hpow_split : (p : ℝ) ^ (d₁ - (j + 1) * r) * ((M : ℝ) + 1) ^ (j + 1) = (p : ℝ) ^ d₁ := by
      rw [hMp1, ← pow_mul, mul_comm r (j + 1), ← pow_add, Nat.sub_add_cancel hj1r]
    have h8 := sub_two_div_pow_ge_one_eighth (j := j) hM4 (by omega)
    have hpow_M : (p : ℝ) ^ (d₁ - (j + 1) * r) * ((M - 1 : ℕ) : ℝ) ^ j =
        ((p : ℝ) ^ d₁ / ((M : ℝ) + 1)) * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) ^ j := by
      rw [← hpow_split, pow_succ, div_pow]; field_simp
    rw [show j1f.1 = j + 1 by rfl, show jf.1 = j by rfl, hpr_sub2, hpow_M]
    calc (p : ℝ) ^ d₁ / (8 * ((M : ℝ) + 1))
        = ((p : ℝ) ^ d₁ / ((M : ℝ) + 1)) * (1 / 8 : ℝ) := by field_simp
      _ ≤ ((p : ℝ) ^ d₁ / ((M : ℝ) + 1)) * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) + 1)) ^ j := by gcongr
  have hE4 : (p : ℝ) ^ (3 * d₁) / (128 * ((M : ℝ) + 1)) ≤
      (addEnergyFour S' T' (bridgeLayer p r k d₁ jf) (bridgeLayer p r k d₁ j1f) : ℝ) := by
    have h4 := addEnergyFour_bridgeLayer_subset_ge (p := p) (r := r) (k := k) (d₁ := d₁)
      (j := jf) (j' := j1f) (by simp [jf, j1f]) (S' := S') (T' := T')
      inter_subset_right inter_subset_right
    calc (p : ℝ) ^ (3 * d₁) / (128 * ((M : ℝ) + 1))
        = ((p : ℝ) ^ d₁ / 4) * ((p : ℝ) ^ d₁ / 4) * ((p : ℝ) ^ d₁ / (8 * ((M : ℝ) + 1))) := by
          rw [show 3 * d₁ = d₁ + d₁ + d₁ by ring, pow_add, pow_add]; field_simp; ring
      _ ≤ (#S' : ℝ) * (#T' : ℝ) *
            ((p : ℝ) ^ (d₁ - j1f.1 * r) * ((p ^ r - 2 : ℕ) : ℝ) ^ jf.1) := by gcongr
      _ ≤ (addEnergyFour S' T' (bridgeLayer p r k d₁ jf) (bridgeLayer p r k d₁ j1f) : ℝ) := h4
  have hE_lower : (M : ℝ) * (p : ℝ) ^ (3 * d₁) / (16384 * ((M : ℝ) + 1) ^ 2) ≤ (E[S, T] : ℝ) := by
    have hcs : (addEnergyFour S' T' (bridgeLayer p r k d₁ jf) (bridgeLayer p r k d₁ j1f) : ℝ) ^ 2 ≤
        (E[S', T'] : ℝ) * (E[bridgeLayer p r k d₁ jf, bridgeLayer p r k d₁ j1f] : ℝ) := by
      exact_mod_cast addEnergyFour_sq_le S' T' (bridgeLayer p r k d₁ jf) (bridgeLayer p r k d₁ j1f)
    have hES : (E[S', T'] : ℝ) ≤ (E[S, T] : ℝ) := by
      exact_mod_cast addEnergy_mono (inter_subset_left (s₂ := bridgeLayer p r k d₁ jf))
        (inter_subset_left (s₂ := bridgeLayer p r k d₁ j1f))
    have hE_succ : (E[bridgeLayer p r k d₁ jf, bridgeLayer p r k d₁ j1f] : ℝ) * (M : ℝ) ≤
        (p : ℝ) ^ (3 * d₁) := by exact_mod_cast addEnergy_bridgeLayer_succ_le hdk hj_lt
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (p : ℝ) ^ (3 * d₁))
    calc ((M : ℝ) * (p : ℝ) ^ (3 * d₁) / (16384 * ((M : ℝ) + 1) ^ 2)) * (p : ℝ) ^ (3 * d₁)
        = (M : ℝ) * (((p : ℝ) ^ (3 * d₁) / (128 * ((M : ℝ) + 1))) ^ 2) := by field_simp; ring
      _ ≤ (M : ℝ) * ((addEnergyFour S' T' (bridgeLayer p r k d₁ jf)
            (bridgeLayer p r k d₁ j1f) : ℝ) ^ 2) := by gcongr
      _ ≤ (M : ℝ) *
            ((E[S, T] : ℝ) * (E[bridgeLayer p r k d₁ jf, bridgeLayer p r k d₁ j1f] : ℝ)) := by
          gcongr; exact hcs.trans (by gcongr)
      _ = (E[S, T] : ℝ) *
            ((E[bridgeLayer p r k d₁ jf, bridgeLayer p r k d₁ j1f] : ℝ) * (M : ℝ)) := by ring
      _ ≤ (E[S, T] : ℝ) * (p : ℝ) ^ (3 * d₁) := by gcongr
  have hST_sum : (#S : ℝ) + (#T : ℝ) = (#A : ℝ) := by
    exact_mod_cast (card_union_of_disjoint hST).symm.trans (congr_arg card hU)
  have hST_sq : (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤ (#A : ℝ) ^ 4 / 16 := by
    have h1 : 4 * ((#S : ℝ) * (#T : ℝ)) ≤ (#A : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((#S : ℝ) - (#T : ℝ))]
    have h2 : (#S : ℝ) * (#T : ℝ) ≤ (#A : ℝ) ^ 2 / 4 := by linarith
    calc (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 = ((#S : ℝ) * (#T : ℝ)) ^ 2 := by ring
      _ ≤ ((#A : ℝ) ^ 2 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = (#A : ℝ) ^ 4 / 16 := by ring
  have hconst : 1024 * (k : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 2 ≤ 512 * (M : ℝ) ^ 5 := by
    have hkM : (k : ℝ) ≤ (M : ℝ) / 2 := by
      linarith [show (2 : ℝ) * (k : ℝ) ≤ (M : ℝ) by exact_mod_cast h2k]
    have hMp1_le : (M : ℝ) + 1 ≤ (5 / 4 : ℝ) * (M : ℝ) := by
      linarith [show (4 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM4]
    calc 1024 * (k : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 2
        ≤ 1024 * ((M : ℝ) / 2) ^ 3 * ((5 / 4 : ℝ) * (M : ℝ)) ^ 2 := by gcongr
      _ = 200 * (M : ℝ) ^ 5 := by ring
      _ ≤ 512 * (M : ℝ) ^ 5 := by gcongr; norm_num
  have h_alg : ((k : ℝ) * (p : ℝ) ^ d₁) ^ 3 / 16 =
      (1024 * (k : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 2 / (M : ℝ)) *
        ((M : ℝ) * (p : ℝ) ^ (3 * d₁) / (16384 * ((M : ℝ) + 1) ^ 2)) := by
    have hp3 : (p : ℝ) ^ (3 * d₁) = ((p : ℝ) ^ d₁) ^ 3 := by rw [← pow_mul, mul_comm d₁ 3]
    rw [hp3]; field_simp; ring
  have hM_div : 512 * (M : ℝ) ^ 5 / (M : ℝ) = 512 * (M : ℝ) ^ 4 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, ← mul_assoc, mul_div_assoc, div_self hMpos.ne',
      mul_one]
  calc (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤ (#A : ℝ) ^ 4 / 16 := hST_sq
    _ = (#A : ℝ) * ((#A : ℝ) ^ 3 / 16) := by ring
    _ ≤ (#A : ℝ) * (((k : ℝ) * (p : ℝ) ^ d₁) ^ 3 / 16) := by gcongr; exact hA_bounds.2
    _ = (1024 * (k : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 2 / (M : ℝ)) * (#A : ℝ) *
          ((M : ℝ) * (p : ℝ) ^ (3 * d₁) / (16384 * ((M : ℝ) + 1) ^ 2)) := by rw [h_alg]; ring
    _ ≤ (512 * (M : ℝ) ^ 5 / (M : ℝ)) * (#A : ℝ) * (E[S, T] : ℝ) := by gcongr
    _ = 512 * (M : ℝ) ^ 4 * (#A : ℝ) * (E[S, T] : ℝ) := by rw [hM_div]

private lemma disjointAddCommonEnergyRatio_bridgeSet_core {p r k d₁ : ℕ} [NeZero p]
    (hk : 2 ≤ k) (hdk : r * (k - 1) ≤ d₁) (h2k : 2 * k ≤ p ^ r - 1)
    {S T : Finset (Fin (bridgeDim r k d₁) → ZMod p)} (hST : Disjoint S T)
    (hU : S ∪ T = bridgeSet p r k d₁)
    (hS0 : #(bridgeLayer p r k d₁ ⟨0, by omega⟩) ≤
      2 * #(S ∩ bridgeLayer p r k d₁ ⟨0, by omega⟩)) :
    (#S : ℝ) ^ 2 * (#T : ℝ) ^ 2 ≤
      512 * ((p ^ r - 1 : ℕ) : ℝ) ^ 4 * (#(bridgeSet p r k d₁) : ℝ) * (E[S, T] : ℝ) := by
  classical
  by_cases hAll : ∀ j : Fin k, #(bridgeLayer p r k d₁ j) ≤ 2 * #(S ∩ bridgeLayer p r k d₁ j)
  · exact disjointAddCommonEnergyRatio_bridgeSet_caseAll hk hdk h2k hU hAll
  · push Not at hAll
    let P : ℕ → Prop := fun m ↦ ∃ hm : m < k,
      2 * #(S ∩ bridgeLayer p r k d₁ ⟨m, hm⟩) < #(bridgeLayer p r k d₁ ⟨m, hm⟩)
    have hex : ∃ m, P m := let ⟨mf, hmf⟩ := hAll; ⟨mf.1, mf.isLt, hmf⟩
    let m := Nat.find hex
    obtain ⟨hm_lt, hm_card⟩ := Nat.find_spec hex
    have hm_ne0 : m ≠ 0 := by
      intro hm0; have h0 : P 0 := hm0 ▸ ⟨hm_lt, hm_card⟩; obtain ⟨_, hcard0⟩ := h0; omega
    let j := m - 1
    have hj1 : j + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne0)
    have hj_lt : j + 1 < k := hj1 ▸ hm_lt
    have hj_not : ¬ P j := Nat.find_min hex (by omega)
    have hjS : #(bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj_lt⟩) ≤
        2 * #(S ∩ bridgeLayer p r k d₁ ⟨j, Nat.lt_of_succ_lt hj_lt⟩) := by
      by_contra! hlt; exact hj_not ⟨Nat.lt_of_succ_lt hj_lt, hlt⟩
    have hj1T : #(bridgeLayer p r k d₁ ⟨j + 1, hj_lt⟩) ≤
        2 * #(T ∩ bridgeLayer p r k d₁ ⟨j + 1, hj_lt⟩) := by
      have hsum := card_inter_add_card_inter_layer hST hU ⟨j + 1, hj_lt⟩
      have hm_card' : 2 * #(S ∩ bridgeLayer p r k d₁ ⟨j + 1, hj_lt⟩) <
          #(bridgeLayer p r k d₁ ⟨j + 1, hj_lt⟩) := by simpa [hj1] using hm_card
      omega
    exact disjointAddCommonEnergyRatio_bridgeSet_caseStep hk hdk h2k hST hU hj_lt hjS hj1T

/-- Uniform upper bound on the disjoint additive common energy ratio of Shkredov's bridge set:
`disjointAddCommonEnergyRatio (bridgeSet p r k d₁) ≤ 512 * (p ^ r - 1) ^ 4`. -/
theorem disjointAddCommonEnergyRatio_bridgeSet_le {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k)
    (hdk : r * (k - 1) ≤ d₁) (h2k : 2 * k ≤ p ^ r - 1) :
    disjointAddCommonEnergyRatio (bridgeSet p r k d₁) ≤ 512 * ((p ^ r - 1 : ℕ) : ℝ) ^ 4 := by
  rw [disjointAddCommonEnergyRatio_le_iff]
  intro S T hST hU
  by_cases hSne : S.Nonempty
  · by_cases hTne : T.Nonempty
    · have hAne : (bridgeSet p r k d₁).Nonempty := hSne.mono (hU ▸ subset_union_left)
      have hApos : (0 : ℝ) < (#(bridgeSet p r k d₁) : ℝ) := by exact_mod_cast hAne.card_pos
      have hEpos : (0 : ℝ) < (E[S, T] : ℝ) := by exact_mod_cast addEnergy_pos hSne hTne
      rw [div_le_iff₀ (mul_pos hApos hEpos)]
      let j₀ : Fin k := ⟨0, by omega⟩
      have hsum := card_inter_add_card_inter_layer hST hU j₀
      rcases le_total (#(bridgeLayer p r k d₁ j₀)) (2 * #(S ∩ bridgeLayer p r k d₁ j₀)) with
        hS0 | hS0
      · rw [← mul_assoc]; exact disjointAddCommonEnergyRatio_bridgeSet_core hk hdk h2k hST hU hS0
      · have hT0 : #(bridgeLayer p r k d₁ j₀) ≤ 2 * #(T ∩ bridgeLayer p r k d₁ j₀) := by omega
        have hcore := disjointAddCommonEnergyRatio_bridgeSet_core hk hdk h2k hST.symm
          (union_comm S T ▸ hU) hT0
        rw [addEnergy_comm T S, mul_comm ((#T : ℝ) ^ 2), mul_assoc] at hcore; exact hcore
    · rw [not_nonempty_iff_eq_empty.1 hTne, card_empty, Nat.cast_zero, zero_pow two_ne_zero,
        mul_zero, zero_div]; positivity
  · rw [not_nonempty_iff_eq_empty.1 hSne, card_empty, Nat.cast_zero, zero_pow two_ne_zero,
      zero_mul, zero_div]; positivity

/-- Combined bounds for Shkredov's bridge-set construction:
cardinality bounds, disjoint additive common energy ratio bound `≤ 512 * (p ^ r - 1) ^ 4`, and
doubling constant lower bounds (both general and when `d₁ = r * (k - 1)`). -/
theorem bridgeSet_constr_bounds {p r k d₁ : ℕ} [NeZero p] (hk : 2 ≤ k) (hdk : r * (k - 1) ≤ d₁)
    (h2k : 2 * k ≤ p ^ r - 1) :
    ((k : ℝ) / 2) * (p : ℝ) ^ d₁ ≤ (#(bridgeSet p r k d₁) : ℝ) ∧
      (#(bridgeSet p r k d₁) : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ d₁ ∧
      disjointAddCommonEnergyRatio (bridgeSet p r k d₁) ≤ 512 * ((p ^ r - 1 : ℕ) : ℝ) ^ 4 ∧
      ((p ^ r - 1 : ℕ) : ℝ) ^ (k - 1) / (k : ℝ) ≤ (σ[bridgeSet p r k d₁] : ℝ) ∧
      (d₁ = r * (k - 1) →
        (#(bridgeSet p r k d₁) : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (σ[bridgeSet p r k d₁] : ℝ)) :=
  ⟨(card_bridgeSet_bounds hk hdk h2k).1,
   (card_bridgeSet_bounds hk hdk h2k).2,
   disjointAddCommonEnergyRatio_bridgeSet_le hk hdk h2k,
   addConst_bridgeSet_ge hk hdk,
   fun hd ↦ addConst_bridgeSet_ge_card_div hk h2k hd⟩

/-- Concrete non-vacuous witness over `ZMod 3` (`p = 3`, `r = 2`, `k = 3`, `d₁ = 4`, so `M = 8`
and `bridgeDim 2 3 4 = 8`): `#(bridgeSet 3 2 3 4) = 217`, `disjointAddCommonEnergyRatio A ≤
512 * 8 ^ 4`, and `(64 / 3 : ℝ) ≤ (σ[A] : ℝ)`. -/
theorem bridgeSet_witness_zmod3 :
    let A := bridgeSet 3 2 3 4
    A.Nonempty ∧ #A = 217 ∧
      (3 / 2 : ℝ) * 81 ≤ (#A : ℝ) ∧ (#A : ℝ) ≤ 3 * 81 ∧
      disjointAddCommonEnergyRatio A ≤ 512 * (8 : ℝ) ^ 4 ∧
      (64 : ℝ) / 3 ≤ (σ[A] : ℝ) ∧ (#A : ℝ) / 18 ≤ (σ[A] : ℝ) := by
  intro A
  have hbounds := bridgeSet_constr_bounds (p := 3) (r := 2) (k := 3) (d₁ := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hcard : #(bridgeSet 3 2 3 4) = 217 := by rw [card_bridgeSet, Fin.sum_univ_three]; norm_num
  have hne : A.Nonempty := card_pos.1 (by change 0 < #(bridgeSet 3 2 3 4); rw [hcard]; norm_num)
  refine ⟨hne, hcard, ?_, ?_, ?_, ?_, ?_⟩
  · calc (3 / 2 : ℝ) * 81 = ((3 : ℕ) : ℝ) / 2 * ((3 : ℕ) : ℝ) ^ 4 := by norm_num
      _ ≤ (#(bridgeSet 3 2 3 4) : ℝ) := hbounds.1
  · calc (#(bridgeSet 3 2 3 4) : ℝ) ≤ ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 4 := hbounds.2.1
      _ = 3 * 81 := by norm_num
  · calc disjointAddCommonEnergyRatio (bridgeSet 3 2 3 4)
        ≤ 512 * ((3 ^ 2 - 1 : ℕ) : ℝ) ^ 4 := hbounds.2.2.1
      _ = 512 * (8 : ℝ) ^ 4 := by norm_num
  · calc (64 : ℝ) / 3 = ((3 ^ 2 - 1 : ℕ) : ℝ) ^ (3 - 1) / ((3 : ℕ) : ℝ) := by norm_num
      _ ≤ (σ[bridgeSet 3 2 3 4] : ℝ) := hbounds.2.2.2.1
  · have h18 : (18 : ℝ) = 2 * ((3 : ℕ) : ℝ) ^ 2 := by norm_num
    rw [h18]; exact hbounds.2.2.2.2 rfl

end DisjointCommonEnergyBound

end Papers.arxiv_2502_20702
