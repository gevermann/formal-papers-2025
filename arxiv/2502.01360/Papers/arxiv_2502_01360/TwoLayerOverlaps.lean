module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, "A Quotient Homology Theory
   of Representation in Neural Networks", arXiv:2502.01360 (v4),
   https://arxiv.org/abs/2502.01360. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Div
public import Papers.arxiv_2502_01360.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Layer Overlap Bounds and Sawtooth Construction (Section C.1)

Formalization of Proposition C.3 (`\label{Overlap two layers}`) in Section C.1 of
`arXiv:2502.01360v4` (`main.tex:689-707`), built on `Defs.lean`
under standard Lean axioms:

- **Proposition C.3 (`\label{Overlap two layers}`, `main.tex:689-707`)**:
  - `overlappingRegionPairs`: finite set of unordered pairs of distinct codeword regions whose
    images intersect.
  - `twoLayer_overlappingRegionPairs_le`: general sharp upper bound `N(N - 1) / 2 + M(M - 1) / 2`
    for any `(1, N, 1)` ReLU network, splitting nonempty regions into positive (`J₂ 0 = true`) and
    nonpositive (`J₂ 0 = false`) regions.
  - `sawtoothWidth`, `sawtoothParams`, `sawtooth_eval`: explicit `(1, 2k + 1, 1)` sawtooth
    construction matching `main.tex:695-705`.
  - `sawtooth_region_and_overlap_count`: exact region counts `N = 2k + 1`, `M = k + 1 = ⌈N / 2⌉`,
    `N + M` total nonempty regions, exact overlap count `N(N - 1) / 2 + M(M - 1) / 2`, and the
    lower bound `N(N - 1) / 2 + M(M - 2) / 2 ≤ #overlaps`.
  - `overlap_two_layers_literal_counterexample`: counterexample refuting the literal
    `N(N - 1) / 2 + M(M - 2) / 2` upper-bound formula at `k = 1` (`4 > 3`) and `k = 4`
    (`46 > 43.5`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_01360

open Matrix Set
open TauCeti.Neuromanifold
open scoped BigOperators

/-! ### 2. Two-Layer Overlap Bounds and Sawtooth Construction (`main.tex:689-707`) -/

section TwoLayerOverlaps

/-- Finite set of unordered pairs `{a, b}` of distinct region indices whose images under `f`
intersect (`main.tex:691, 705`). -/
def overlappingRegionPairs {X Y ι : Type*} [Fintype ι]
    (f : X → Y) (G : ι → Set X) : Finset (Finset ι) :=
  let _ := Classical.propDecidable
  (Finset.univ.powersetCard 2).filter fun p ↦
    ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ (f '' G a ∩ f '' G b).Nonempty

@[simp] theorem mem_overlappingRegionPairs_iff {X Y ι : Type*} [Fintype ι]
    {f : X → Y} {G : ι → Set X} {p : Finset ι} :
    p ∈ overlappingRegionPairs f G ↔
      p.card = 2 ∧ ∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ (f '' G a ∩ f '' G b).Nonempty := by
  classical
  simp [overlappingRegionPairs, Finset.mem_powersetCard]

theorem pair_mem_overlappingRegionPairs_iff {X Y ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : X → Y} {G : ι → Set X} {a b : ι} (hab : a ≠ b) :
    {a, b} ∈ overlappingRegionPairs f G ↔ (f '' G a ∩ f '' G b).Nonempty := by
  rw [mem_overlappingRegionPairs_iff]
  constructor
  · rintro ⟨_, x, hx, y, hy, hxy, hinter⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hinter
    · rwa [Set.inter_comm]
    · exact absurd rfl hxy
  · intro hinter
    refine ⟨Finset.card_pair hab, a, Finset.mem_insert_self a _, b,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab, hinter⟩

/-- Restricting the index set `ι` to a finset `s` containing every nonempty region preserves the
cardinality of `overlappingRegionPairs`. -/
theorem card_overlappingRegionPairs_subtype_eq {X Y ι : Type*} [Fintype ι]
    (f : X → Y) (G : ι → Set X) (s : Finset ι)
    (hs : ∀ i, (G i).Nonempty → i ∈ s) :
    (overlappingRegionPairs f (fun i : s ↦ G i.1)).card = (overlappingRegionPairs f G).card := by
  classical
  let emb : Finset s ↪ Finset ι :=
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩⟩
  refine Finset.card_bij (fun p _ ↦ emb p) ?_ (fun _ _ _ _ h ↦ emb.injective h) ?_
  · intro p hp
    rw [mem_overlappingRegionPairs_iff] at hp ⊢
    rcases hp with ⟨hcard, a, ha, b, hb, hab, hinter⟩
    refine ⟨by simpa [emb] using hcard, a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      b.1, Finset.mem_map.mpr ⟨b, hb, rfl⟩, fun h ↦ hab (Subtype.ext h), hinter⟩
  · intro q hq
    rw [mem_overlappingRegionPairs_iff] at hq
    rcases hq with ⟨hcard, a, ha, b, hb, hab, y, ⟨xa, hxa, hfxa⟩, ⟨xb, hxb, hfxb⟩⟩
    have ha_s : a ∈ s := hs a ⟨xa, hxa⟩
    have hb_s : b ∈ s := hs b ⟨xb, hxb⟩
    have hq_sub : q ⊆ s := by
      intro x hx
      obtain ⟨x₁, x₂, hne, heq⟩ := Finset.card_eq_two.mp hcard
      subst heq
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hx
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rcases hx with rfl | rfl <;> assumption
      · rcases hx with rfl | rfl <;> assumption
      · exact absurd rfl hab
    let fsub : {x // x ∈ q} ↪ {x // x ∈ s} :=
      ⟨fun x ↦ ⟨x.1, hq_sub x.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : {x // x ∈ s} ↦ z.1) h)⟩
    refine ⟨q.attach.map fsub, ?_, ?_⟩
    · rw [mem_overlappingRegionPairs_iff]
      refine ⟨by simpa [Finset.card_attach] using hcard,
        ⟨a, ha_s⟩, Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩,
        ⟨b, hb_s⟩, Finset.mem_map.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩,
        fun h ↦ hab (congrArg Subtype.val h), ⟨y, ⟨xa, hxa, hfxa⟩, ⟨xb, hxb, hfxb⟩⟩⟩
    · ext x
      simp only [emb, fsub, Finset.mem_map, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      constructor
      · rintro ⟨z, _, ⟨w, hw, hEq⟩, rfl⟩
        have hwz : w = z := congrArg Subtype.val hEq
        exact hwz ▸ hw
      · intro hx
        exact ⟨x, hq_sub hx, ⟨x, hx, rfl⟩, rfl⟩

/-- Finite set of region indices `i : ι` whose associated region `G i` is nonempty. -/
def nonemptyRegionIndices {X ι : Type*} [Fintype ι] (G : ι → Set X) : Finset ι :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i ↦ (G i).Nonempty

@[simp] theorem mem_nonemptyRegionIndices_iff {X ι : Type*} [Fintype ι]
    {G : ι → Set X} {i : ι} :
    i ∈ nonemptyRegionIndices G ↔ (G i).Nonempty := by
  classical
  simp [nonemptyRegionIndices]

/-- General sharp upper bound for `Proposition \ref{Overlap two layers}` (`main.tex:689-707`):
for any `(1, N, 1)` ReLU network, the nonempty global codeword regions split cleanly into positive
(`J₂ 0 = true`) and nonpositive (`J₂ 0 = false`) regions, and the number of overlapping region
pairs is at most `posRegions.card * (posRegions.card - 1) / 2 +
zeroRegions.card * (zeroRegions.card - 1) / 2`. -/
theorem twoLayer_overlappingRegionPairs_le (N : ℕ)
    (θ : (reluSpec (fun i : Fin 3 ↦ if i.val = 1 then N else 1)).Parameters) :
    let width : Fin 3 → ℕ := fun i ↦ if i.val = 1 then N else 1
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := (reluSpec width).realize θ
    let G : ((j : Fin 2) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set (Fin 1 → ℝ) :=
      fun J ↦ globalCodewordSet (reluSpec width) θ 2 le_rfl Set.univ J
    let nonemptyRegions := nonemptyRegionIndices G
    let posRegions := nonemptyRegions.filter fun J ↦ J (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ = true
    let zeroRegions := nonemptyRegions.filter fun J ↦ J (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ = false
    posRegions.card + zeroRegions.card = nonemptyRegions.card ∧
    (overlappingRegionPairs f G).card ≤
      posRegions.card * (posRegions.card - 1) / 2 +
        zeroRegions.card * (zeroRegions.card - 1) / 2 := by
  intro width f G nonemptyRegions posRegions zeroRegions
  have hdisj : Disjoint posRegions zeroRegions := by
    rw [Finset.disjoint_left]
    intro J hp hz
    simp only [posRegions, zeroRegions, Finset.mem_filter] at hp hz
    rw [hp.2] at hz
    exact Bool.noConfusion hz.2
  have hunion : posRegions ∪ zeroRegions = nonemptyRegions := by
    ext J
    simp only [posRegions, zeroRegions, Finset.mem_union, Finset.mem_filter]
    cases hJ : J (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ <;> simp
  have hsum : posRegions.card + zeroRegions.card = nonemptyRegions.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcode_sign : ∀ {J} {x : Fin 1 → ℝ}, x ∈ G J →
      codewordSign (f x 0) = J (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ := by
    intro J x hx
    dsimp only [G] at hx
    rw [mem_globalCodewordSet_iff] at hx
    have h1 := congrFun (congrFun hx.2 (1 : Fin 2)) ⟨0, Nat.zero_lt_one⟩
    rw [globalCodeword_apply, localCodeword_apply] at h1
    change codewordSign ((reluSpec width).evalPrefix θ x (Fin.last 2) ⟨0, Nat.zero_lt_one⟩) =
        J (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ at h1
    rw [← MLPSpec.realize_def] at h1
    exact h1
  have hsub : overlappingRegionPairs f G ⊆
      posRegions.powersetCard 2 ∪ zeroRegions.powersetCard 2 := by
    intro p hp
    rw [mem_overlappingRegionPairs_iff] at hp
    rcases hp with ⟨hcard, a, ha, b, hb, hab, y, ⟨xa, hxa, hfxa⟩, ⟨xb, hxb, hfxb⟩⟩
    have hsign_a : codewordSign (y 0) = a (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ := by
      rw [← hfxa]
      exact hcode_sign hxa
    have hsign_b : codewordSign (y 0) = b (1 : Fin 2) ⟨0, Nat.zero_lt_one⟩ := by
      rw [← hfxb]
      exact hcode_sign hxb
    have hp_pair : p = {a, b} := by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · rw [Finset.pair_comm]
      · exact absurd rfl hab
    have ha_ne : a ∈ nonemptyRegions := mem_nonemptyRegionIndices_iff.mpr ⟨xa, hxa⟩
    have hb_ne : b ∈ nonemptyRegions := mem_nonemptyRegionIndices_iff.mpr ⟨xb, hxb⟩
    rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard, hp_pair]
    cases hbit : codewordSign (y 0) with
    | true =>
      left
      refine ⟨?_, Finset.card_pair hab⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha_ne, hsign_a.symm.trans hbit⟩
      · exact Finset.mem_filter.mpr ⟨hb_ne, hsign_b.symm.trans hbit⟩
    | false =>
      right
      refine ⟨?_, Finset.card_pair hab⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha_ne, hsign_a.symm.trans hbit⟩
      · exact Finset.mem_filter.mpr ⟨hb_ne, hsign_b.symm.trans hbit⟩
  have hle : (overlappingRegionPairs f G).card ≤
      posRegions.card * (posRegions.card - 1) / 2 +
        zeroRegions.card * (zeroRegions.card - 1) / 2 := by
    calc
      (overlappingRegionPairs f G).card
          ≤ (posRegions.powersetCard 2 ∪ zeroRegions.powersetCard 2).card :=
            Finset.card_le_card hsub
      _ ≤ (posRegions.powersetCard 2).card + (zeroRegions.powersetCard 2).card :=
            Finset.card_union_le _ _
      _ = Nat.choose posRegions.card 2 + Nat.choose zeroRegions.card 2 := by
            rw [Finset.card_powersetCard, Finset.card_powersetCard]
      _ = posRegions.card * (posRegions.card - 1) / 2 +
            zeroRegions.card * (zeroRegions.card - 1) / 2 := by
            rw [Nat.choose_two_right, Nat.choose_two_right]
  exact ⟨hsum, hle⟩

/-- Layer widths `[1, 2k + 1, 1]` for the explicit two-layer sawtooth construction
(`main.tex:695-705`), written for canonical `Fin` instances. -/
abbrev sawtoothWidth (k : ℕ) : Fin 3 → ℕ :=
  fun i ↦ if i.val = 1 then 2 * k + 1 else 1

/-- Parameters implementing the `(1, 2k + 1, 1)` sawtooth function (`main.tex:695-705`):
neuron `0` has `w = 1, b = 0`; neuron `n` (`1 ≤ n ≤ 2k`) has `w = 2, b = -2n`;
output weights `W₂ 0 n = (-1)^n`, `b₂ = ![0]`. -/
def sawtoothParams (k : ℕ) : (reluSpec (sawtoothWidth k)).Parameters
  | ⟨0, _⟩ =>
    (Matrix.of fun r _ ↦ if r.val = 0 then (1 : ℝ) else 2,
      fun r ↦ -(2 * (r.val : ℝ)))
  | ⟨1, _⟩ =>
    (Matrix.of fun _ n ↦ (-1 : ℝ) ^ n.val, fun _ ↦ 0)

private def sawtoothSum (k : ℕ) (t : ℝ) : ℝ :=
  max 0 t + ∑ n ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ n * max 0 (2 * t - 2 * n)

private theorem sawtoothSum_zero (t : ℝ) : sawtoothSum 0 t = max 0 t := by
  simp [sawtoothSum]

private theorem sawtoothSum_succ (k : ℕ) (t : ℝ) :
    sawtoothSum (k + 1) t =
      sawtoothSum k t - max 0 (2 * t - 2 * (2 * k + 1 : ℕ)) +
        max 0 (2 * t - 2 * (2 * k + 2 : ℕ)) := by
  unfold sawtoothSum
  have hsplit : Finset.Icc 1 (2 * (k + 1)) =
      insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hne1 : (2 * k + 2) ∉ insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hne2 : (2 * k + 1) ∉ Finset.Icc 1 (2 * k) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hne1, Finset.sum_insert hne2]
  have hp1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]; norm_num
  have hp2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    rw [pow_add, pow_mul]; norm_num
  rw [hp1, hp2]
  push_cast
  ring

private theorem sawtoothSum_piecewise (k : ℕ) (t : ℝ) :
    (t ≤ 0 → sawtoothSum k t = 0) ∧
    (2 * (k : ℝ) ≤ t → sawtoothSum k t = t - 2 * k) ∧
    (∀ m < k, 2 * (m : ℝ) ≤ t → t ≤ 2 * (m : ℝ) + 1 → sawtoothSum k t = t - 2 * m) ∧
    (∀ m < k, 2 * (m : ℝ) + 1 ≤ t → t ≤ 2 * (m : ℝ) + 2 →
      sawtoothSum k t = (2 * (m : ℝ) + 2) - t) := by
  induction k with
  | zero =>
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun m hm ↦ by omega, fun m hm ↦ by omega⟩
    · rw [sawtoothSum_zero, max_eq_left ht]
    · rw [sawtoothSum_zero, Nat.cast_zero, mul_zero, sub_zero]
      exact max_eq_right (by simpa using ht)
  | succ k ih =>
    rcases ih with ⟨ih0, ih_ge, ih_up, ih_dn⟩
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun m hm ht1 ht2 ↦ ?_, fun m hm ht1 ht2 ↦ ?_⟩
    · rw [sawtoothSum_succ, ih0 ht]
      have h1 : 2 * t - 2 * ((2 * k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      have h2 : 2 * t - 2 * ((2 * k + 2 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      rw [max_eq_left h1, max_eq_left h2]
      ring
    · have hk2 : 2 * (k : ℝ) ≤ t := by push_cast at ht; linarith
      rw [sawtoothSum_succ, ih_ge hk2]
      have h1 : 0 ≤ 2 * t - 2 * ((2 * k + 1 : ℕ) : ℝ) := by push_cast at ht ⊢; linarith
      have h2 : 0 ≤ 2 * t - 2 * ((2 * k + 2 : ℕ) : ℝ) := by push_cast at ht ⊢; linarith
      rw [max_eq_right h1, max_eq_right h2]
      push_cast
      ring
    · have ht_le : t ≤ 2 * (k : ℝ) + 1 := by
        have hmk : (m : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ hm
        linarith
      have h1 : 2 * t - 2 * ((2 * k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      have h2 : 2 * t - 2 * ((2 * k + 2 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      rw [sawtoothSum_succ, max_eq_left h1, max_eq_left h2, sub_zero, add_zero]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact ih_up m hlt ht1 ht2
      · exact ih_ge ht1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · have ht_le : t ≤ 2 * (k : ℝ) := by
          have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
          linarith
        have h1 : 2 * t - 2 * ((2 * k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
        have h2 : 2 * t - 2 * ((2 * k + 2 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
        rw [sawtoothSum_succ, max_eq_left h1, max_eq_left h2, sub_zero, add_zero]
        exact ih_dn m hlt ht1 ht2
      · have hk2 : 2 * (m : ℝ) ≤ t := by linarith
        have h1 : 0 ≤ 2 * t - 2 * ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : 2 * t - 2 * ((2 * m + 2 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
        rw [sawtoothSum_succ, ih_ge hk2, max_eq_right h1, max_eq_left h2]
        push_cast
        ring

private theorem real_partition_nat (N : ℕ) (t : ℝ) :
    t ≤ 0 ∨ (N : ℝ) < t ∨ ∃ n < N, (n : ℝ) < t ∧ t ≤ (n : ℝ) + 1 := by
  induction N with
  | zero =>
    rcases le_or_gt t 0 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa using h))
  | succ N ih =>
    rcases ih with h | h | ⟨n, hn, h1, h2⟩
    · exact Or.inl h
    · rcases le_or_gt t ((N : ℝ) + 1) with hle | hgt
      · exact Or.inr (Or.inr ⟨N, Nat.lt_succ_self N, h, hle⟩)
      · exact Or.inr (Or.inl (by push_cast; exact hgt))
    · exact Or.inr (Or.inr ⟨n, Nat.lt_succ_of_lt hn, h1, h2⟩)

private theorem sawtoothSum_eq_half (k : ℕ) (t : Fin (2 * k + 1)) :
    sawtoothSum k ((t.val : ℝ) + 1 / 2) = 1 / 2 := by
  rcases Nat.even_or_odd' t.val with ⟨m, hm | hm⟩
  · have hmk : m ≤ k := by omega
    rcases lt_or_eq_of_le hmk with hlt | rfl
    · have h := (sawtoothSum_piecewise k ((t.val : ℝ) + 1 / 2)).2.2.1 m hlt
        (by rw [hm]; push_cast; linarith) (by rw [hm]; push_cast; linarith)
      rw [h, hm]; push_cast; ring
    · have h := (sawtoothSum_piecewise m ((t.val : ℝ) + 1 / 2)).2.1
        (by rw [hm]; push_cast; linarith)
      rw [h, hm]; push_cast; ring
  · have hmk : m < k := by omega
    have h := (sawtoothSum_piecewise k ((t.val : ℝ) + 1 / 2)).2.2.2 m hmk
      (by rw [hm]; push_cast; linarith) (by rw [hm]; push_cast; linarith)
    rw [h, hm]; push_cast; ring

private theorem sawtoothSum_eq_zero_at_even (k : ℕ) (s : Fin (k + 1)) :
    sawtoothSum k (2 * (s.val : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
  · exact (sawtoothSum_piecewise k (2 * (s.val : ℝ))).1 (by rw [hs0]; norm_num)
  · have h1 : s.val - 1 < k := by omega
    have hs1 : ((s.val - 1 : ℕ) : ℝ) + 1 = (s.val : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hspos
    have h := (sawtoothSum_piecewise k (2 * (s.val : ℝ))).2.2.2 (s.val - 1) h1
      (by nlinarith) (by nlinarith)
    rw [h]
    linarith

private theorem sawtooth_evalPrefix_one (k : ℕ) (x : Fin 1 → ℝ) (r : Fin (2 * k + 1)) :
    (reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x 1 r =
      if r.val = 0 then max 0 (x 0) else max 0 (2 * x 0 - 2 * (r.val : ℝ)) := by
  have hact0 : (reluSpec (sawtoothWidth k)).layerActivation 0 = fun t ↦ max 0 t :=
    reluSpec_layerActivation_of_lt (sawtoothWidth k) 0 (by decide)
  change (reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x (0 : Fin 2).succ r = _
  rw [MLPSpec.evalPrefix_succ, hact0]
  simp only [Fin.castSucc_zero, MLPSpec.evalPrefix_zero]
  simp only [sawtoothParams, Matrix.mulVec, dotProduct, Matrix.of_apply]
  change max 0
      ((∑ j : Fin 1, (if r.val = 0 then (1 : ℝ) else 2) * x j) + -(2 * (r.val : ℝ))) = _
  rw [Fin.sum_univ_one]
  split_ifs with hr
  · simp [hr]
  · ring_nf

/-- Explicit formula for the `(1, 2k + 1, 1)` sawtooth realization (`main.tex:697`). -/
theorem sawtooth_eval (k : ℕ) (x : Fin 1 → ℝ) :
    (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x 0 =
      max 0 (x 0) + ∑ n ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ n * max 0 (2 * x 0 - 2 * n) := by
  rw [MLPSpec.realize_succ]
  change ((sawtoothParams k 1).1 *ᵥ
    (reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x 1 +
      (sawtoothParams k 1).2) 0 = _
  simp only [sawtoothParams, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, add_zero]
  change (∑ i : Fin (2 * k + 1),
      (-1 : ℝ) ^ i.val * (reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x 1 i) = _
  rw [Fin.sum_univ_succ]
  have h0 : (-1 : ℝ) ^ (0 : Fin (2 * k + 1)).val *
      (reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x 1 0 = max 0 (x 0) := by
    rw [sawtooth_evalPrefix_one]
    simp
  rw [h0]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a _ b _ h ↦ Fin.ext (by omega))
    (fun n hn ↦ ?_)
    (fun j _ ↦ ?_)
  · simp only [Finset.mem_Icc] at hn
    exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · rw [sawtooth_evalPrefix_one]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one]

private def sawtoothCode (k : ℕ) (c : Fin (2 * k + 2)) (b : Bool) :
    (j : Fin 2) → Fin (sawtoothWidth k ⟨j.val + 1, by omega⟩) → Bool
  | ⟨0, _⟩ => fun r ↦ decide (r.val < c.val)
  | ⟨1, _⟩ => fun _ ↦ b

private theorem sawtoothCode_inj {k : ℕ} {c₁ c₂ : Fin (2 * k + 2)} {b₁ b₂ : Bool}
    (h : sawtoothCode k c₁ b₁ = sawtoothCode k c₂ b₂) : c₁ = c₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := congrFun (congrFun h ⟨1, by decide⟩) 0
  have hc : c₁ = c₂ := by
    ext
    have h0 := fun r : Fin (2 * k + 1) ↦ congrFun (congrFun h 0) r
    change ∀ r : Fin (2 * k + 1), decide (r.val < c₁.val) = decide (r.val < c₂.val) at h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h0 ⟨c₁.val, by omega⟩
      simp [hlt] at this
    · have := h0 ⟨c₂.val, by omega⟩
      simp [hlt] at this
  exact ⟨hc, hb⟩

private theorem sawtooth_globalCodeword_apply_zero (k : ℕ) (x : Fin 1 → ℝ) (r : Fin (2 * k + 1)) :
    globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x 0 r =
      decide ((r.val : ℝ) < x 0) := by
  rw [globalCodeword_apply, localCodeword_apply]
  change codewordSign ((reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x 1 r) = _
  rw [sawtooth_evalPrefix_one]
  split_ifs with hr
  · simp [hr, codewordSign_def]
  · rw [codewordSign_max_zero, codewordSign_def]
    congr 1
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem sawtooth_globalCodeword_classify (k : ℕ) (x : Fin 1 → ℝ) :
    ((∃ s : Fin (k + 1),
        globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x =
          sawtoothCode k ⟨2 * s.val, by omega⟩ false) ∧
      (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x = ![0]) ∨
    (∃ t : Fin (2 * k + 1),
      globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x =
        sawtoothCode k ⟨t.val + 1, by omega⟩ true) := by
  have hreal_eq : ∀ y : Fin 1 → ℝ, (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) y 0 =
      sawtoothSum k (y 0) := fun y ↦ sawtooth_eval k y
  have hcode_eq : ∀ {c : Fin (2 * k + 2)} {b : Bool},
      (∀ r : Fin (2 * k + 1), decide ((r.val : ℝ) < x 0) = decide (r.val < c.val)) →
      codewordSign (sawtoothSum k (x 0)) = b →
      globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x =
        sawtoothCode k c b := by
    intro c b h0 h1
    funext j
    fin_cases j
    · funext r
      change globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x 0 r = _
      rw [sawtooth_globalCodeword_apply_zero]
      exact h0 r
    · funext i
      fin_cases i
      dsimp only
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign
          ((reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x (Fin.last 2) 0) = b
      rw [← MLPSpec.realize_def, hreal_eq]
      exact h1
  rcases real_partition_nat (2 * k) (x 0) with hle0 | hgt2k | ⟨n, hn, hn1, hn2⟩
  · left
    refine ⟨⟨0, by
      apply hcode_eq
      · intro r
        have : ¬ ((r.val : ℝ) < x 0) := by
          have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg r.val
          linarith
        simp [this]
      · rw [(sawtoothSum_piecewise k (x 0)).1 hle0]
        simp⟩, ?_⟩
    ext i
    fin_cases i
    change (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x 0 = ![0] 0
    rw [hreal_eq, (sawtoothSum_piecewise k (x 0)).1 hle0]
    simp
  · right
    push_cast at hgt2k
    refine ⟨⟨2 * k, by omega⟩, hcode_eq (fun r ↦ ?_) ?_⟩
    · have hrl : (r.val : ℝ) < x 0 := by
        have hrk : (r.val : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
        linarith
      have hrn : r.val < 2 * k + 1 := r.isLt
      simp [hrl, hrn]
    · rw [(sawtoothSum_piecewise k (x 0)).2.1 hgt2k.le, codewordSign_eq_true]
      linarith
  · have h0_bits : ∀ r : Fin (2 * k + 1),
        decide ((r.val : ℝ) < x 0) = decide (r.val < n + 1) := by
      intro r
      by_cases hrn : r.val < n + 1
      · have h1 : (r.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hrn
        have h2 : (r.val : ℝ) < x 0 := lt_of_le_of_lt h1 hn1
        simp [hrn, h2]
      · have h1 : (n : ℝ) + 1 ≤ r.val := by exact_mod_cast Nat.le_of_not_lt hrn
        have h2 : ¬ ((r.val : ℝ) < x 0) := by linarith
        simp [hrn, h2]
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · have hmk : m < k := by omega
      have hs : sawtoothSum k (x 0) = x 0 - 2 * m :=
        (sawtoothSum_piecewise k (x 0)).2.2.1 m hmk
          (by rw [hm] at hn1; push_cast at hn1; linarith)
          (by rw [hm] at hn2; push_cast at hn2; linarith)
      right
      refine ⟨⟨n, by omega⟩, hcode_eq h0_bits ?_⟩
      rw [hs, codewordSign_eq_true]
      rw [hm] at hn1; push_cast at hn1; linarith
    · have hmk : m < k := by omega
      have hs : sawtoothSum k (x 0) = (2 * (m : ℝ) + 2) - x 0 :=
        (sawtoothSum_piecewise k (x 0)).2.2.2 m hmk
          (by rw [hm] at hn1; push_cast at hn1; linarith)
          (by rw [hm] at hn2; push_cast at hn2; linarith)
      rcases lt_or_eq_of_le hn2 with hlt | heq
      · right
        refine ⟨⟨n, by omega⟩, hcode_eq h0_bits ?_⟩
        rw [hs, codewordSign_eq_true]
        rw [hm] at hlt; push_cast at hlt; linarith
      · left
        have hn_eq : n + 1 = 2 * (m + 1) := by omega
        refine ⟨⟨⟨m + 1, by omega⟩, hcode_eq (fun r ↦ ?_) ?_⟩, ?_⟩
        · rw [h0_bits r, hn_eq]
        · rw [hs, codewordSign_eq_false]
          rw [hm] at heq; push_cast at heq; linarith
        · ext i
          fin_cases i
          change (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x 0 = ![0] 0
          rw [hreal_eq, hs]
          rw [hm] at heq; push_cast at heq; simp; linarith

private theorem sawtooth_witness_pos (k : ℕ) (t : Fin (2 * k + 1)) :
    let x : Fin 1 → ℝ := ![(t.val : ℝ) + 1 / 2]
    globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x =
      sawtoothCode k ⟨t.val + 1, by omega⟩ true ∧
    (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x = ![1 / 2] := by
  intro x
  constructor
  · funext j
    fin_cases j
    · funext r
      change globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x 0 r = _
      rw [sawtooth_globalCodeword_apply_zero]
      dsimp only [sawtoothCode]
      change decide ((r.val : ℝ) < (t.val : ℝ) + 1 / 2) = decide (r.val < t.val + 1)
      by_cases hrt : r.val < t.val + 1
      · have hr : (r.val : ℝ) ≤ t.val := by exact_mod_cast Nat.le_of_lt_succ hrt
        have hlt : (r.val : ℝ) < (t.val : ℝ) + 1 / 2 := by linarith
        rw [decide_eq_true hlt, decide_eq_true hrt]
      · have hr : (t.val : ℝ) + 1 ≤ r.val := by exact_mod_cast Nat.le_of_not_lt hrt
        have hnlt : ¬ ((r.val : ℝ) < (t.val : ℝ) + 1 / 2) := by linarith
        rw [decide_eq_false hnlt, decide_eq_false hrt]
    · funext i
      fin_cases i
      dsimp only
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign
          ((reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x (Fin.last 2) 0) = true
      rw [← MLPSpec.realize_def, sawtooth_eval]
      change codewordSign (sawtoothSum k ((t.val : ℝ) + 1 / 2)) = true
      rw [sawtoothSum_eq_half k t]
      simp
  · ext i
    fin_cases i
    change (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x 0 = ![1 / 2] 0
    rw [sawtooth_eval]
    change sawtoothSum k ((t.val : ℝ) + 1 / 2) = 1 / 2
    exact sawtoothSum_eq_half k t

private theorem sawtooth_witness_zero (k : ℕ) (s : Fin (k + 1)) :
    let x : Fin 1 → ℝ := ![2 * (s.val : ℝ)]
    globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x =
      sawtoothCode k ⟨2 * s.val, by omega⟩ false ∧
    (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x = ![0] := by
  intro x
  constructor
  · funext j
    fin_cases j
    · funext r
      change globalCodeword (reluSpec (sawtoothWidth k)) (sawtoothParams k) 2 le_rfl x 0 r = _
      rw [sawtooth_globalCodeword_apply_zero]
      dsimp only [sawtoothCode]
      change decide ((r.val : ℝ) < 2 * (s.val : ℝ)) = decide (r.val < 2 * s.val)
      have hiff : (r.val : ℝ) < 2 * (s.val : ℝ) ↔ r.val < 2 * s.val := by
        norm_cast
      simp [hiff]
    · funext i
      fin_cases i
      dsimp only
      rw [globalCodeword_apply, localCodeword_apply]
      change codewordSign
          ((reluSpec (sawtoothWidth k)).evalPrefix (sawtoothParams k) x (Fin.last 2) 0) = false
      rw [← MLPSpec.realize_def, sawtooth_eval]
      change codewordSign (sawtoothSum k (2 * (s.val : ℝ))) = false
      rw [sawtoothSum_eq_zero_at_even k s]
      simp
  · ext i
    fin_cases i
    change (reluSpec (sawtoothWidth k)).realize (sawtoothParams k) x 0 = ![0] 0
    rw [sawtooth_eval]
    change sawtoothSum k (2 * (s.val : ℝ)) = 0
    exact sawtoothSum_eq_zero_at_even k s

/-- Exact region and overlap pair counts for the explicit `(1, 2k + 1, 1)` sawtooth family
(`Proposition \ref{Overlap two layers}`, `main.tex:689-707`), including the lower bound
`N(N - 1) / 2 + M(M - 2) / 2 ≤ #overlaps` (`main.tex:314`). -/
theorem sawtooth_region_and_overlap_count (k : ℕ) :
    let N := 2 * k + 1
    let M := k + 1
    let width : Fin 3 → ℕ := sawtoothWidth k
    let θ := sawtoothParams k
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := (reluSpec width).realize θ
    let G : ((j : Fin 2) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set (Fin 1 → ℝ) :=
      fun J ↦ globalCodewordSet (reluSpec width) θ 2 le_rfl Set.univ J
    let nonemptyRegions := nonemptyRegionIndices G
    let posRegions := nonemptyRegions.filter fun J ↦ J (1 : Fin 2) 0 = true
    let zeroRegions := nonemptyRegions.filter fun J ↦ J (1 : Fin 2) 0 = false
    let G_nonempty : nonemptyRegions → Set (Fin 1 → ℝ) := fun J ↦ G J.1
    M = N ⌈/⌉ 2 ∧
    posRegions.card = N ∧
    zeroRegions.card = M ∧
    nonemptyRegions.card = N + M ∧
    nonemptyRegions.card = N + N ⌈/⌉ 2 ∧
    (overlappingRegionPairs f G).card = N * (N - 1) / 2 + M * (M - 1) / 2 ∧
    (overlappingRegionPairs f G_nonempty).card = N * (N - 1) / 2 + M * (M - 1) / 2 ∧
    (N * (N - 1) : ℝ) / 2 + (M * (M - 2) : ℝ) / 2 ≤
      ((overlappingRegionPairs f G_nonempty).card : ℝ) := by
  intro N M width θ f G nonemptyRegions posRegions zeroRegions G_nonempty
  have hceil : M = N ⌈/⌉ 2 := by
    dsimp only [M, N]
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hpos_eq : posRegions =
      Finset.univ.image fun t : Fin (2 * k + 1) ↦ sawtoothCode k ⟨t.val + 1, by omega⟩ true := by
    ext J
    simp only [posRegions, nonemptyRegions, Finset.mem_filter, mem_nonemptyRegionIndices_iff,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx⟩, hJ1⟩
      dsimp only [G] at hx
      rw [mem_globalCodewordSet_iff] at hx
      rcases sawtooth_globalCodeword_classify k x with ⟨⟨s, hs⟩, _⟩ | ⟨t, ht⟩
      · exfalso
        have hfalse : J (1 : Fin 2) 0 = false := by
          rw [← hx.2, hs]; rfl
        rw [hJ1] at hfalse
        exact Bool.noConfusion hfalse
      · exact ⟨t, (hx.2.symm.trans ht).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨⟨![(t.val : ℝ) + 1 / 2], ?_⟩, rfl⟩
      dsimp only [G]
      rw [mem_globalCodewordSet_iff]
      exact ⟨Set.mem_univ _, (sawtooth_witness_pos k t).1⟩
  have hzero_eq : zeroRegions =
      Finset.univ.image fun s : Fin (k + 1) ↦ sawtoothCode k ⟨2 * s.val, by omega⟩ false := by
    ext J
    simp only [zeroRegions, nonemptyRegions, Finset.mem_filter, mem_nonemptyRegionIndices_iff,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx⟩, hJ1⟩
      dsimp only [G] at hx
      rw [mem_globalCodewordSet_iff] at hx
      rcases sawtooth_globalCodeword_classify k x with ⟨⟨s, hs⟩, _⟩ | ⟨t, ht⟩
      · exact ⟨s, (hx.2.symm.trans hs).symm⟩
      · exfalso
        have htrue : J (1 : Fin 2) 0 = true := by
          rw [← hx.2, ht]; rfl
        rw [hJ1] at htrue
        exact Bool.noConfusion htrue
    · rintro ⟨s, rfl⟩
      refine ⟨⟨![2 * (s.val : ℝ)], ?_⟩, rfl⟩
      dsimp only [G]
      rw [mem_globalCodewordSet_iff]
      exact ⟨Set.mem_univ _, (sawtooth_witness_zero k s).1⟩
  have hpos_card : posRegions.card = N := by
    rw [hpos_eq, Finset.card_image_of_injective]
    · simp [N]
    · intro a b h
      have hc := (sawtoothCode_inj h).1
      ext
      have := congrArg Fin.val hc
      simpa using this
  have hzero_card : zeroRegions.card = M := by
    rw [hzero_eq, Finset.card_image_of_injective]
    · simp [M]
    · intro a b h
      have hc := (sawtoothCode_inj h).1
      ext
      have := congrArg Fin.val hc
      simpa using this
  have hupper := twoLayer_overlappingRegionPairs_le (2 * k + 1) θ
  have htotal : nonemptyRegions.card = N + M := by
    rw [← hupper.1]
    change posRegions.card + zeroRegions.card = N + M
    rw [hpos_card, hzero_card]
  have hov_eq : overlappingRegionPairs f G =
      posRegions.powersetCard 2 ∪ zeroRegions.powersetCard 2 := by
    ext p
    constructor
    · intro hp
      rw [mem_overlappingRegionPairs_iff] at hp
      rcases hp with ⟨hcard, a, ha, b, hb, hab, y, ⟨xa, hxa, hfxa⟩, ⟨xb, hxb, hfxb⟩⟩
      have hp_pair : p = {a, b} := by
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · rw [Finset.pair_comm]
        · exact absurd rfl hab
      have hsign : ∀ {J} {x : Fin 1 → ℝ}, x ∈ G J →
          codewordSign (f x 0) = J (1 : Fin 2) 0 := by
        intro J x hx
        dsimp only [G] at hx
        rw [mem_globalCodewordSet_iff] at hx
        have h1 := congrFun (congrFun hx.2 (1 : Fin 2)) 0
        rw [globalCodeword_apply, localCodeword_apply] at h1
        change codewordSign ((reluSpec width).evalPrefix θ x (Fin.last 2) 0) =
            J (1 : Fin 2) 0 at h1
        rw [← MLPSpec.realize_def] at h1
        exact h1
      have ha_ne : a ∈ nonemptyRegions := mem_nonemptyRegionIndices_iff.mpr ⟨xa, hxa⟩
      have hb_ne : b ∈ nonemptyRegions := mem_nonemptyRegionIndices_iff.mpr ⟨xb, hxb⟩
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard, hp_pair]
      cases hbit : codewordSign (y 0) with
      | true =>
        left
        refine ⟨?_, Finset.card_pair hab⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha_ne, (hsign hxa).symm.trans (by rw [hfxa, hbit])⟩
        · exact Finset.mem_filter.mpr ⟨hb_ne, (hsign hxb).symm.trans (by rw [hfxb, hbit])⟩
      | false =>
        right
        refine ⟨?_, Finset.card_pair hab⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha_ne, (hsign hxa).symm.trans (by rw [hfxa, hbit])⟩
        · exact Finset.mem_filter.mpr ⟨hb_ne, (hsign hxb).symm.trans (by rw [hfxb, hbit])⟩
    · intro hp
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      rcases hp with ⟨hp_sub, hcard⟩ | ⟨hp_sub, hcard⟩
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        have ha := hp_sub (Finset.mem_insert_self a _)
        have hb := hp_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        rw [hpos_eq, Finset.mem_image] at ha hb
        rcases ha with ⟨ta, _, rfl⟩
        rcases hb with ⟨tb, _, rfl⟩
        rw [pair_mem_overlappingRegionPairs_iff hab]
        refine ⟨![1 / 2],
          ⟨![(ta.val : ℝ) + 1 / 2], ?_, ?_⟩,
          ⟨![(tb.val : ℝ) + 1 / 2], ?_, ?_⟩⟩
        · dsimp only [G]
          rw [mem_globalCodewordSet_iff]
          exact ⟨Set.mem_univ _, (sawtooth_witness_pos k ta).1⟩
        · exact (sawtooth_witness_pos k ta).2
        · dsimp only [G]
          rw [mem_globalCodewordSet_iff]
          exact ⟨Set.mem_univ _, (sawtooth_witness_pos k tb).1⟩
        · exact (sawtooth_witness_pos k tb).2
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        have ha := hp_sub (Finset.mem_insert_self a _)
        have hb := hp_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        rw [hzero_eq, Finset.mem_image] at ha hb
        rcases ha with ⟨sa, _, rfl⟩
        rcases hb with ⟨sb, _, rfl⟩
        rw [pair_mem_overlappingRegionPairs_iff hab]
        refine ⟨![0],
          ⟨![2 * (sa.val : ℝ)], ?_, ?_⟩,
          ⟨![2 * (sb.val : ℝ)], ?_, ?_⟩⟩
        · dsimp only [G]
          rw [mem_globalCodewordSet_iff]
          exact ⟨Set.mem_univ _, (sawtooth_witness_zero k sa).1⟩
        · exact (sawtooth_witness_zero k sa).2
        · dsimp only [G]
          rw [mem_globalCodewordSet_iff]
          exact ⟨Set.mem_univ _, (sawtooth_witness_zero k sb).1⟩
        · exact (sawtooth_witness_zero k sb).2
  have hpow_disj : Disjoint (posRegions.powersetCard 2) (zeroRegions.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro p hp hz
    rw [Finset.mem_powersetCard] at hp hz
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hp.2
    have ha1 := Finset.mem_filter.mp (hp.1 (Finset.mem_insert_self a _)) |>.2
    have ha2 := Finset.mem_filter.mp (hz.1 (Finset.mem_insert_self a _)) |>.2
    rw [ha1] at ha2
    exact Bool.noConfusion ha2
  have hov_card : (overlappingRegionPairs f G).card = N * (N - 1) / 2 + M * (M - 1) / 2 := by
    rw [hov_eq, Finset.card_union_of_disjoint hpow_disj, Finset.card_powersetCard,
      Finset.card_powersetCard, hpos_card, hzero_card, Nat.choose_two_right, Nat.choose_two_right]
  have hov_sub_card :
      (overlappingRegionPairs f G_nonempty).card = N * (N - 1) / 2 + M * (M - 1) / 2 := by
    rw [card_overlappingRegionPairs_subtype_eq f G nonemptyRegions
      (fun J hJ ↦ mem_nonemptyRegionIndices_iff.mpr hJ), hov_card]
  have hreal_lb : (N * (N - 1) : ℝ) / 2 + (M * (M - 2) : ℝ) / 2 ≤
      ((overlappingRegionPairs f G_nonempty).card : ℝ) := by
    rw [hov_sub_card]
    have hN_cast : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N * (N - 1) : ℝ) / 2 := by
      have hdvd : 2 ∣ N * (N - 1) := by
        dsimp only [N]
        simp only [Nat.add_sub_cancel]
        exact dvd_mul_of_dvd_right ⟨k, rfl⟩ _
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    have hM_cast : ((M * (M - 1) / 2 : ℕ) : ℝ) = (M * (M - 1) : ℝ) / 2 := by
      have hdvd : 2 ∣ M * (M - 1) := by
        rcases Nat.even_or_odd' M with ⟨q, hq | hq⟩
        · exact dvd_mul_of_dvd_left ⟨q, hq⟩ _
        · have hsub : M - 1 = 2 * q := by omega
          exact dvd_mul_of_dvd_right ⟨q, hsub⟩ _
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    rw [Nat.cast_add (N * (N - 1) / 2), hN_cast, hM_cast]
    have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    linarith
  exact ⟨hceil, hpos_card, hzero_card, htotal, hceil ▸ htotal, hov_card, hov_sub_card, hreal_lb⟩

/-- Counterexample refuting the literal `N(N - 1) / 2 + M(M - 2) / 2` upper-bound formula
in `Proposition \ref{Overlap two layers}` (`main.tex:691`) at `k = 1` (`N = 3`, `M = 2`,
`N + M = 5` nonempty regions, `4 > 3` overlapping pairs) and at `k = 4` (Figure 3, `N = 9`,
`M = 5`, `46 > 43.5` overlapping pairs). -/
theorem overlap_two_layers_literal_counterexample :
    (let N := 3
     let M := 2
     let width : Fin 3 → ℕ := sawtoothWidth 1
     let θ := sawtoothParams 1
     let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := (reluSpec width).realize θ
     let G : ((j : Fin 2) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set (Fin 1 → ℝ) :=
       fun J ↦ globalCodewordSet (reluSpec width) θ 2 le_rfl Set.univ J
     let nonemptyRegions := nonemptyRegionIndices G
     let G_nonempty : nonemptyRegions → Set (Fin 1 → ℝ) := fun J ↦ G J.1
     nonemptyRegions.card = N + M ∧
     (overlappingRegionPairs f G_nonempty).card = 4 ∧
     (N * (N - 1) : ℝ) / 2 + (M * (M - 2) : ℝ) / 2 = 3 ∧
     (N * (N - 1) : ℝ) / 2 + (M * (M - 2) : ℝ) / 2 <
       ((overlappingRegionPairs f G_nonempty).card : ℝ)) ∧
    (let N := 9
     let M := 5
     let width : Fin 3 → ℕ := sawtoothWidth 4
     let θ := sawtoothParams 4
     let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := (reluSpec width).realize θ
     let G : ((j : Fin 2) → Fin (width ⟨j.val + 1, by omega⟩) → Bool) → Set (Fin 1 → ℝ) :=
       fun J ↦ globalCodewordSet (reluSpec width) θ 2 le_rfl Set.univ J
     let nonemptyRegions := nonemptyRegionIndices G
     let G_nonempty : nonemptyRegions → Set (Fin 1 → ℝ) := fun J ↦ G J.1
     nonemptyRegions.card = N + M ∧
     (overlappingRegionPairs f G_nonempty).card = 46 ∧
     (N * (N - 1) : ℝ) / 2 + (M * (M - 2) : ℝ) / 2 <
       ((overlappingRegionPairs f G_nonempty).card : ℝ)) := by
  constructor
  · obtain ⟨_, _, _, htot, _, _, hov, _⟩ := sawtooth_region_and_overlap_count 1
    dsimp only at htot hov ⊢
    refine ⟨by simpa using htot, by simpa using hov, by norm_num, ?_⟩
    rw [hov]
    norm_num
  · obtain ⟨_, _, _, htot, _, _, hov, _⟩ := sawtooth_region_and_overlap_count 4
    dsimp only at htot hov ⊢
    refine ⟨by simpa using htot, by simpa using hov, ?_⟩
    rw [hov]
    norm_num

end TwoLayerOverlaps

end Papers.arxiv_2502_01360
