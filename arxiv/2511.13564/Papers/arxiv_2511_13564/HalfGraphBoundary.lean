module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_13564.HalfGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Perturbation-Quotient Lower Bound for Half-Graphs

Formalizes the exponential lower bound on the strict perturbation quotient
$\partial^{++}_{\mathrm{strict}}(\mathbf{h}_k)$ of the half-graph degree sequence
$\mathbf{h}_k = (1, \ldots, k, k, k + 1, \ldots, 2k - 1)$ for $3 \le k$ from Section 3.1 of
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, *Any fully graphic region of degree
sequences can be sampled rapidly* (`arXiv:2511.13564v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.two_pow_le_partialPPStrict_halfGraphSeq`,
  `Papers.arxiv_2511_13564.two_pow_le_partialPP_halfGraphSeq`: exponential lower bounds
  $2^k \le \partial^{++}_{\mathrm{strict}}(\mathbf{h}_k) \le \partial^{++}(\mathbf{h}_k)$ for
  $3 \le k$.
* `Papers.arxiv_2511_13564.two_rpow_odd_le_partialPPStrict_halfGraphSeq`,
  `Papers.arxiv_2511_13564.two_rpow_odd_le_partialPP_halfGraphSeq`: sharpened exponential lower
  bounds $2^{(2k + 1) / 2} \le \partial^{++}_{\mathrm{strict}}(\mathbf{h}_k) \le
  \partial^{++}(\mathbf{h}_k)$ for $3 \le k$.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, Section 3.1,
lines 1285–1288):
* Half-graph perturbation-quotient boundary estimate:
  `two_pow_le_partialPPStrict_halfGraphSeq`, `two_rpow_odd_le_partialPPStrict_halfGraphSeq`,
  `two_rpow_odd_le_partialPP_halfGraphSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Exponential perturbation-quotient lower bound for half-graphs -/

section ExponentialHalfGraph

private def embMid (k : ℕ) (i : Fin (2 * k)) : Fin (2 * (k + 1)) := ⟨i.1 + 1, by omega⟩

@[simp]
private lemma embMid_val (k : ℕ) (i : Fin (2 * k)) : (embMid k i).1 = i.1 + 1 := rfl

private lemma embMid_injective (k : ℕ) : Function.Injective (embMid k) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private noncomputable def strictPerturbSum (k : ℕ) : ℕ :=
  ∑ p : Fin (2 * k), ∑ q ∈ Finset.univ.filter (p < ·),
    #(realizations (perturbSeq (halfGraphSeq k) p q))

private lemma partialPPStrict_halfGraphSeq_eq (k : ℕ) :
    partialPPStrict (halfGraphSeq k) = (strictPerturbSum k : ℝ) := by
  rw [partialPPStrict_def, card_realizations_halfGraphSeq, Nat.cast_one]
  simp [strictPerturbSum]

private def fin6Graph (es : List (Fin 6 × Fin 6)) : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.1 = 5 ∨ v.1 = 5 ∨ (u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelFin6Graph (es : List (Fin 6 × Fin 6)) :
    DecidableRel (fin6Graph es).Adj := fun _ _ ↦ by dsimp [fin6Graph]; infer_instance

private lemma fin6Graph_mem_realizations (es : List (Fin 6 × Fin 6)) (p q : Fin 6)
    (h : ∀ v : Fin 6, #(Finset.univ.filter ((fin6Graph es).Adj v)) =
      halfGraphSeq 3 v + (if v = p then 1 else 0) + (if v = q then 1 else 0)) :
    fin6Graph es ∈ realizations (perturbSeq (halfGraphSeq 3) p q) := by
  rw [mem_realizations_iff_degree]
  intro v
  rw [← card_neighborFinset_eq_degree, perturbSeq_apply, ← h v]
  congr 1; ext w; simp [mem_neighborFinset]

private lemma fin6Graph_mem_realizations_three (es : List (Fin 6 × Fin 6)) (p q : Fin 6)
    (h : ∀ v : Fin 6, #(Finset.univ.filter ((fin6Graph es).Adj v)) =
      (if v.1 < 3 then v.1 + 1 else v.1) + (if v = p then 1 else 0) +
        (if v = q then 1 else 0)) :
    fin6Graph es ∈ realizations (perturbSeq (halfGraphSeq 3) p q) :=
  fin6Graph_mem_realizations es p q fun v ↦ by rw [halfGraphSeq_apply]; exact h v

private lemma card_ge_two_of_ne {α : Type*} {s : Finset α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : 2 ≤ #s := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact Finset.mem_singleton.mp hx' ▸ hb
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

private def g01List : Fin 6 → List (Fin 6 × Fin 6)
  | 0 => [(0, 4), (1, 2), (2, 3), (3, 4), (4, 1)]
  | 1 => [(0, 4), (1, 2), (2, 4), (4, 3), (3, 1)]
  | 2 => [(0, 4), (1, 3), (3, 2), (2, 4), (4, 1)]
  | 3 => [(0, 1), (4, 1), (4, 2), (4, 3), (2, 3)]
  | 4 => [(0, 2), (4, 1), (4, 2), (4, 3), (1, 3)]
  | 5 => [(0, 3), (4, 1), (4, 2), (4, 3), (1, 2)]

private lemma sum_fin6_pairs_ge (f : Fin 6 → Fin 6 → ℕ) :
    f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 ≤
      ∑ p : Fin 6, ∑ q ∈ Finset.univ.filter (p < ·), f p q := by
  simp [Finset.sum_filter, Fin.sum_univ_six]
  omega

private lemma thirteen_le_strictPerturbSum_three : 13 ≤ strictPerturbSum 3 := by
  have h01_mem : ∀ i : Fin 6,
      fin6Graph (g01List i) ∈ realizations (perturbSeq (halfGraphSeq 3) 0 1) :=
    fun i ↦ fin6Graph_mem_realizations_three (g01List i) 0 1 (by revert i; decide)
  have h01_inj : ∀ i j : Fin 6,
      (∀ p ∈ ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)] : List (Fin 6 × Fin 6)),
        ((fin6Graph (g01List i)).Adj p.1 p.2 ↔ (fin6Graph (g01List j)).Adj p.1 p.2)) → i = j := by
    decide
  have h01 : 6 ≤ #(realizations (perturbSeq (halfGraphSeq 3) 0 1)) := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ)
      (f := fun i : Fin 6 ↦ fin6Graph (g01List i))
      (fun i _ ↦ Finset.mem_coe.mpr (h01_mem i))
      (fun i _ j _ heq ↦ h01_inj i j fun p _ ↦ by dsimp only at heq; rw [heq])
    simpa using this
  have h02 : 2 ≤ #(realizations (perturbSeq (halfGraphSeq 3) 0 2)) :=
    card_ge_two_of_ne
      (fin6Graph_mem_realizations_three [(0, 2), (1, 4), (2, 3), (3, 4), (2, 4)] 0 2 (by decide))
      (fin6Graph_mem_realizations_three [(0, 4), (1, 2), (2, 3), (3, 4), (2, 4)] 0 2 (by decide))
      (fun heq ↦ by
        have h := congrArg (fun G ↦ G.Adj 0 4) heq
        exact (by decide : ¬ (fin6Graph [(0, 2), (1, 4), (2, 3), (3, 4), (2, 4)]).Adj 0 4)
          (h.mpr (by decide)))
  have h03 : 2 ≤ #(realizations (perturbSeq (halfGraphSeq 3) 0 3)) :=
    card_ge_two_of_ne
      (fin6Graph_mem_realizations_three [(0, 3), (1, 4), (2, 3), (3, 4), (2, 4)] 0 3 (by decide))
      (fin6Graph_mem_realizations_three [(0, 4), (1, 3), (2, 3), (3, 4), (2, 4)] 0 3 (by decide))
      (fun heq ↦ by
        have h := congrArg (fun G ↦ G.Adj 0 4) heq
        exact (by decide : ¬ (fin6Graph [(0, 3), (1, 4), (2, 3), (3, 4), (2, 4)]).Adj 0 4)
          (h.mpr (by decide)))
  have h04 : 1 ≤ #(realizations (perturbSeq (halfGraphSeq 3) 0 4)) :=
    Finset.card_pos.mpr ⟨_, fin6Graph_mem_realizations_three
      [(4, 0), (4, 1), (4, 2), (4, 3), (2, 3)] 0 4 (by decide)⟩
  have h12 : 1 ≤ #(realizations (perturbSeq (halfGraphSeq 3) 1 2)) :=
    Finset.card_pos.mpr ⟨_, fin6Graph_mem_realizations_three
      [(1, 2), (1, 4), (2, 3), (2, 4), (3, 4)] 1 2 (by decide)⟩
  have h13 : 1 ≤ #(realizations (perturbSeq (halfGraphSeq 3) 1 3)) :=
    Finset.card_pos.mpr ⟨_, fin6Graph_mem_realizations_three
      [(1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] 1 3 (by decide)⟩
  have hsum : #(realizations (perturbSeq (halfGraphSeq 3) 0 1)) +
      #(realizations (perturbSeq (halfGraphSeq 3) 0 2)) +
      #(realizations (perturbSeq (halfGraphSeq 3) 0 3)) +
      #(realizations (perturbSeq (halfGraphSeq 3) 0 4)) +
      #(realizations (perturbSeq (halfGraphSeq 3) 1 2)) +
      #(realizations (perturbSeq (halfGraphSeq 3) 1 3)) ≤ strictPerturbSum 3 :=
    sum_fin6_pairs_ge fun p q ↦ #(realizations (perturbSeq (halfGraphSeq 3) p q))
  omega

private def liftMidGraph (k : ℕ) (H : SimpleGraph (Fin (2 * k))) :
    SimpleGraph (Fin (2 * (k + 1))) where
  Adj u v := u ≠ v ∧ (u.1 = 2 * k + 1 ∨ v.1 = 2 * k + 1 ∨
    ∃ i j : Fin (2 * k), u = embMid k i ∧ v = embMid k j ∧ H.Adj i j)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | h2 | ⟨i, j, rfl, rfl, hij⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨j, i, rfl, rfl, hij.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma liftMidGraph_mem_realizations {k : ℕ} {p q : Fin (2 * k)}
    {H : SimpleGraph (Fin (2 * k))}
    (hH : H ∈ realizations (perturbSeq (halfGraphSeq k) p q)) :
    liftMidGraph k H ∈
      realizations (perturbSeq (halfGraphSeq (k + 1)) (embMid k p) (embMid k q)) := by
  rw [mem_realizations_iff] at hH ⊢
  intro w; have hw_lt := w.2
  let top : Fin (2 * (k + 1)) := ⟨2 * k + 1, by omega⟩
  have htop_val : top.1 = 2 * k + 1 := rfl
  by_cases hwt : w = top
  · rw [hwt]
    have hset : (liftMidGraph k H).neighborSet top = ↑(Finset.univ.erase top) := by
      ext v; simp [liftMidGraph, top, Fin.ext_iff, eq_comm]
    have hnp : top ≠ embMid k p := fun h ↦ by
      have := p.2; have := congrArg Fin.val h; simp [htop_val] at this; omega
    have hnq : top ≠ embMid k q := fun h ↦ by
      have := q.2; have := congrArg Fin.val h; simp [htop_val] at this; omega
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, perturbSeq_apply_of_ne _ hnp hnq,
      halfGraphSeq_apply, htop_val, ite_eq_right_iff.mpr (by omega)]; omega
  · by_cases hwb : w.1 = 0
    · have hset : (liftMidGraph k H).neighborSet w = {top} := by
        ext v; simp only [mem_neighborSet, liftMidGraph, Set.mem_singleton_iff]
        refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨hwt, Or.inr (Or.inl rfl)⟩⟩
        rcases h with h1 | h2 | ⟨i, _, hi, _, _⟩
        · omega
        · exact Fin.ext h2
        · have := congrArg Fin.val hi; simp at this; omega
      have hnp : w ≠ embMid k p := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have hnq : w ≠ embMid k q := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      rw [hset, Set.ncard_singleton, perturbSeq_apply_of_ne _ hnp hnq,
        halfGraphSeq_apply, hwb, ite_eq_left_iff.mpr (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * k), embMid k i = w :=
        ⟨⟨w.1 - 1, by
          have : w.1 ≠ 2 * k + 1 := fun h ↦ hwt (Fin.ext h)
          omega⟩, Fin.ext (by simp; omega)⟩
      have hi_lt := i.2
      have hset : (liftMidGraph k H).neighborSet (embMid k i) =
          insert top (embMid k '' H.neighborSet i) := by
        ext v; simp only [mem_neighborSet, liftMidGraph, Set.mem_insert_iff, Set.mem_image]
        refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
        · rcases h with h1 | h2 | ⟨a, b, ha, rfl, hab⟩
          · simp at h1; omega
          · exact Or.inl (Fin.ext h2)
          · exact Or.inr ⟨b, embMid_injective k ha ▸ hab, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [htop_val] at this; omega,
              Or.inr (Or.inl rfl)⟩
          · exact ⟨(embMid_injective k).ne hj.ne, Or.inr (Or.inr ⟨i, j, rfl, rfl, hj⟩)⟩
      have hnot : top ∉ embMid k '' H.neighborSet i := by
        rintro ⟨j, _, hj⟩; have := j.2; have := congrArg Fin.val hj; simp [htop_val] at this; omega
      have hseq : halfGraphSeq (k + 1) (embMid k i) = halfGraphSeq k i + 1 := by
        rw [halfGraphSeq_apply, halfGraphSeq_apply, embMid_val]; split_ifs <;> omega
      rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_image_of_injective _ (embMid_injective k), hH i,
        perturbSeq_apply, perturbSeq_apply, hseq,
        if_congr (embMid_injective k).eq_iff rfl rfl,
        if_congr (embMid_injective k).eq_iff rfl rfl]
      ring

private lemma strictPerturbSum_partB (m : ℕ) :
    strictPerturbSum (m + 1) ≤
      ∑ p ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * (m + 2))),
        ∑ q ∈ Finset.univ.filter (p < ·),
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) p q)) := by
  let bot₂ : Fin (2 * (m + 2)) := ⟨0, by omega⟩
  let mid₁ : Fin (2 * (m + 1)) ↪ Fin (2 * (m + 2)) := ⟨embMid (m + 1), embMid_injective (m + 1)⟩
  have hmap_p : Finset.univ.map mid₁ ⊆ Finset.univ.erase bot₂ := by
    intro p hp; rcases Finset.mem_map.mp hp with ⟨p', _, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h; dsimp [mid₁, bot₂] at this; omega, Finset.mem_univ _⟩
  calc strictPerturbSum (m + 1)
      ≤ ∑ p' : Fin (2 * (m + 1)), ∑ q' ∈ Finset.univ.filter (p' < ·),
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) (mid₁ p') (mid₁ q'))) := by
        refine Finset.sum_le_sum fun p' _ ↦ Finset.sum_le_sum fun q' _ ↦ ?_
        refine Finset.card_le_card_of_injOn (liftMidGraph (m + 1))
          (fun H hH ↦ Finset.mem_coe.mpr (liftMidGraph_mem_realizations (Finset.mem_coe.mp hH)))
          (fun H₁ _ H₂ _ heq ↦ ?_)
        ext i j
        have h := congrArg (fun G ↦ G.Adj (embMid (m + 1) i) (embMid (m + 1) j)) heq
        dsimp [liftMidGraph] at h
        have hi := i.2; have hj := j.2
        constructor <;> intro hij
        · rcases (h.mp ⟨(embMid_injective _).ne hij.ne, Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩)⟩).2
            with h1 | h2 | ⟨a, b, ha, hb, hab⟩
          · simp at h1; omega
          · simp at h2; omega
          · exact embMid_injective _ ha ▸ embMid_injective _ hb ▸ hab
        · rcases (h.mpr ⟨(embMid_injective _).ne hij.ne, Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩)⟩).2
            with h1 | h2 | ⟨a, b, ha, hb, hab⟩
          · simp at h1; omega
          · simp at h2; omega
          · exact embMid_injective _ ha ▸ embMid_injective _ hb ▸ hab
    _ ≤ ∑ p' : Fin (2 * (m + 1)), ∑ q ∈ Finset.univ.filter (mid₁ p' < ·),
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) (mid₁ p') q)) := by
        let g : Fin (2 * (m + 2)) → Fin (2 * (m + 2)) → ℕ :=
          fun p q ↦ #(realizations (perturbSeq (halfGraphSeq (m + 2)) p q))
        refine Finset.sum_le_sum fun p' _ ↦ ?_
        change ∑ q' ∈ Finset.univ.filter (p' < ·), g (mid₁ p') (mid₁ q') ≤
          ∑ q ∈ Finset.univ.filter (mid₁ p' < ·), g (mid₁ p') q
        rw [← Finset.sum_map (Finset.univ.filter (p' < ·)) mid₁ (g (mid₁ p'))]
        refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
        rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.add_lt_add_right (Finset.mem_filter.mp hq').2 1⟩
    _ = ∑ p ∈ Finset.univ.map mid₁, ∑ q ∈ Finset.univ.filter (p < ·),
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) p q)) :=
        (Finset.sum_map Finset.univ mid₁ fun p ↦ ∑ q ∈ Finset.univ.filter (p < ·),
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) p q))).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset hmap_p

private def embTwo (m : ℕ) (i : Fin (2 * m)) : Fin (2 * (m + 2)) := ⟨i.1 + 2, by omega⟩

@[simp]
private lemma embTwo_val (m : ℕ) (i : Fin (2 * m)) : (embTwo m i).1 = i.1 + 2 := rfl

private lemma embTwo_injective (m : ℕ) : Function.Injective (embTwo m) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private def extTwoStepGraph (m : ℕ) (drop : Fin (2 * m)) (K : SimpleGraph (Fin (2 * m))) :
    SimpleGraph (Fin (2 * (m + 2))) where
  Adj u v := u ≠ v ∧ (u.1 = 2 * m + 3 ∨ v.1 = 2 * m + 3 ∨
    (u.1 = 2 * m + 2 ∧ v.1 ≠ drop.1 + 2) ∨ (v.1 = 2 * m + 2 ∧ u.1 ≠ drop.1 + 2) ∨
    ∃ i j : Fin (2 * m), u = embTwo m i ∧ v = embTwo m j ∧ K.Adj i j)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h1 | h2 | h3 | h4 | ⟨i, j, rfl, rfl, hij⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, i, rfl, rfl, hij.symm⟩)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma extTwoStepGraph_mem_realizations {m : ℕ} {tgt drop : Fin (2 * m)}
    (htd : tgt ≠ drop) {K : SimpleGraph (Fin (2 * m))}
    (hK : K ∈ realizations (perturbSeq (halfGraphSeq m) tgt drop)) :
    extTwoStepGraph m drop K ∈ realizations (perturbSeq (halfGraphSeq (m + 2))
      ⟨0, by omega⟩ (embTwo m tgt)) := by
  have hdrop_lt := drop.2; have htgt_lt := tgt.2
  rw [mem_realizations_iff] at hK ⊢
  intro w; have hw_lt := w.2
  set bot₂ : Fin (2 * (m + 2)) := ⟨0, by omega⟩
  let top₁ : Fin (2 * (m + 2)) := ⟨2 * m + 2, by omega⟩
  let top₂ : Fin (2 * (m + 2)) := ⟨2 * m + 3, by omega⟩
  by_cases hw3 : w.1 = 2 * m + 3
  · have hset : (extTwoStepGraph m drop K).neighborSet w = ↑(Finset.univ.erase w) := by
      ext z; simp [extTwoStepGraph, hw3, eq_comm]
    have hnb : w ≠ bot₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [bot₂] at this; omega
    have hnt : w ≠ embTwo m tgt := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, perturbSeq_apply_of_ne _ hnb hnt,
      halfGraphSeq_apply, hw3, ite_eq_right_iff.mpr (by omega)]; omega
  · by_cases hw2 : w.1 = 2 * m + 2
    · have hset : (extTwoStepGraph m drop K).neighborSet w =
          ↑((Finset.univ.erase w).erase (embTwo m drop)) := by
        ext z; have hz_lt := z.2
        simp only [mem_neighborSet, extTwoStepGraph, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_univ, and_true]
        refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun ⟨hnd, hne⟩ ↦ ⟨hne.symm,
          Or.inr (Or.inr (Or.inl ⟨hw2, fun hc ↦ hnd (Fin.ext (by simp [hc]))⟩))⟩⟩
        rcases h with h1 | h2 | ⟨_, hnd⟩ | ⟨h4, _⟩ | ⟨i, _, hi, _, _⟩
        · omega
        · exact ⟨fun hc ↦ by have := congrArg Fin.val hc; simp [h2] at this; omega, hne.symm⟩
        · exact ⟨fun hc ↦ hnd (by simpa using congrArg Fin.val hc), hne.symm⟩
        · exact (hne (Fin.ext (by omega))).elim
        · have := i.2; have := congrArg Fin.val hi; simp at this; omega
      have hwd : w ≠ embTwo m drop := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      have hnb : w ≠ bot₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [bot₂] at this; omega
      have hnt : w ≠ embTwo m tgt := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      rw [hset, Set.ncard_coe_finset,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwd.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        perturbSeq_apply_of_ne _ hnb hnt, halfGraphSeq_apply, hw2,
        ite_eq_right_iff.mpr (by omega)]; omega
    · by_cases hw01 : w.1 < 2
      · have hset : (extTwoStepGraph m drop K).neighborSet w = {top₁, top₂} := by
          ext z; have hz_lt := z.2
          simp only [mem_neighborSet, extTwoStepGraph, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
          · rcases h with h1 | h2 | h3 | h4 | ⟨i, _, hi, _, _⟩
            · omega
            · exact Or.inr (Fin.ext h2)
            · omega
            · exact Or.inl (Fin.ext h4.1)
            · have := congrArg Fin.val hi; simp at this; omega
          · rintro (rfl | rfl)
            · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [top₁] at this; omega,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))⟩
            · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [top₂] at this; omega,
                Or.inr (Or.inl rfl)⟩
        have ht12 : top₁ ≠ top₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [top₁, top₂] at this; omega
        have hnt : w ≠ embTwo m tgt := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        rw [hset, Set.ncard_pair ht12]
        rcases (by omega : w.1 = 0 ∨ w.1 = 1) with hw0 | hw1
        · have hwb : w = bot₂ := Fin.ext hw0
          have hbt : bot₂ ≠ embTwo m tgt := hwb ▸ hnt
          rw [hwb, perturbSeq_apply_left _ hbt, halfGraphSeq_apply,
            show bot₂.1 = 0 from rfl, ite_eq_left_iff.mpr (by omega)]
        · have hnb : w ≠ bot₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [bot₂] at this; omega
          rw [perturbSeq_apply_of_ne _ hnb hnt, halfGraphSeq_apply, hw1,
            ite_eq_left_iff.mpr (by omega)]
      · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), embTwo m i = w :=
          ⟨⟨w.1 - 2, by omega⟩, Fin.ext (by simp; omega)⟩
        have hi_lt := i.2
        have hnb : embTwo m i ≠ bot₂ := fun h ↦ by
          have := congrArg Fin.val h; simp [bot₂] at this
        have hseq2 : halfGraphSeq (m + 2) (embTwo m i) = halfGraphSeq m i + 2 := by
          rw [halfGraphSeq_apply, halfGraphSeq_apply, embTwo_val]; split_ifs <;> omega
        have hnot1 : top₁ ∉ embTwo m '' K.neighborSet i := by
          rintro ⟨j, _, hj⟩; have := j.2; have := congrArg Fin.val hj; simp [top₁] at this; omega
        have hnot2_base : top₂ ∉ embTwo m '' K.neighborSet i := by
          rintro ⟨j, _, hj⟩; have := j.2; have := congrArg Fin.val hj; simp [top₂] at this; omega
        by_cases hid : i = drop
        · have hset : (extTwoStepGraph m drop K).neighborSet (embTwo m i) =
              insert top₂ (embTwo m '' K.neighborSet i) := by
            ext z; simp only [mem_neighborSet, extTwoStepGraph, Set.mem_insert_iff, Set.mem_image]
            refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
            · rcases h with h1 | h2 | h3 | h4 | ⟨a, b, ha, rfl, hab⟩
              · simp at h1; omega
              · exact Or.inl (Fin.ext h2)
              · simp at h3; omega
              · exact (h4.2 (by simp [hid])).elim
              · exact Or.inr ⟨b, embTwo_injective m ha ▸ hab, rfl⟩
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [top₂] at this; omega,
                  Or.inr (Or.inl rfl)⟩
              · exact ⟨(embTwo_injective m).ne hj.ne,
                  Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hj⟩)))⟩
          rw [hset, Set.ncard_insert_of_notMem hnot2_base (Set.toFinite _),
            Set.ncard_image_of_injective _ (embTwo_injective m), hK i,
            perturbSeq_apply, perturbSeq_apply, hseq2,
            ite_eq_right_iff.mpr fun h ↦ (hnb h).elim,
            if_congr (embTwo_injective m).eq_iff rfl rfl]
          simp only [hid, htd.symm, ↓reduceIte]
        · have hset : (extTwoStepGraph m drop K).neighborSet (embTwo m i) =
              insert top₂ (insert top₁ (embTwo m '' K.neighborSet i)) := by
            ext z; simp only [mem_neighborSet, extTwoStepGraph, Set.mem_insert_iff, Set.mem_image]
            refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
            · rcases h with h1 | h2 | h3 | h4 | ⟨a, b, ha, rfl, hab⟩
              · simp at h1; omega
              · exact Or.inl (Fin.ext h2)
              · simp at h3; omega
              · exact Or.inr (Or.inl (Fin.ext h4.1))
              · exact Or.inr (Or.inr ⟨b, embTwo_injective m ha ▸ hab, rfl⟩)
            · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
              · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [top₂] at this; omega,
                  Or.inr (Or.inl rfl)⟩
              · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [top₁] at this; omega,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
                    fun hc ↦ hid (Fin.ext (by simp at hc; omega))⟩)))⟩
              · exact ⟨(embTwo_injective m).ne hj.ne,
                  Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hj⟩)))⟩
          have hnot2 : top₂ ∉ insert top₁ (embTwo m '' K.neighborSet i) := by
            rintro (h12 | hmem)
            · have := congrArg Fin.val h12; dsimp [top₁, top₂] at this; omega
            · exact hnot2_base hmem
          rw [hset, Set.ncard_insert_of_notMem hnot2 (Set.toFinite _),
            Set.ncard_insert_of_notMem hnot1 (Set.toFinite _),
            Set.ncard_image_of_injective _ (embTwo_injective m), hK i,
            perturbSeq_apply, perturbSeq_apply, hseq2,
            ite_eq_right_iff.mpr fun h ↦ (hnb h).elim,
            if_congr (embTwo_injective m).eq_iff rfl rfl]
          simp only [hid, ↓reduceIte]; ring

private lemma strictPerturbSum_partA (m : ℕ) :
    2 * (m + 1) + 2 * strictPerturbSum m ≤
      ∑ q ∈ Finset.univ.filter ((⟨0, by omega⟩ : Fin (2 * (m + 2))) < ·),
        #(realizations (perturbSeq (halfGraphSeq (m + 2)) ⟨0, by omega⟩ q)) := by
  classical
  set bot₂ : Fin (2 * (m + 2)) := ⟨0, by omega⟩
  let top₁ : Fin (2 * (m + 2)) := ⟨2 * m + 2, by omega⟩
  let mid₁ : Fin (2 * (m + 1)) ↪ Fin (2 * (m + 2)) := ⟨embMid (m + 1), embMid_injective (m + 1)⟩
  let mid₀ : Fin (2 * m) ↪ Fin (2 * (m + 1)) := ⟨embMid m, embMid_injective m⟩
  let R : Fin (2 * (m + 1)) → Finset (SimpleGraph (Fin (2 * (m + 2)))) :=
    fun q' ↦ realizations (perturbSeq (halfGraphSeq (m + 2)) bot₂ (mid₁ q'))
  let Rplus : Fin (2 * m) → Finset (SimpleGraph (Fin (2 * (m + 2)))) :=
    fun w ↦ (R (mid₀ w)).filter (fun H ↦ H.Adj bot₂ top₁)
  let Rcell : Fin (2 * m) → Fin (2 * m) → Finset (SimpleGraph (Fin (2 * (m + 2)))) :=
    fun w d ↦ (Rplus w).filter (fun H ↦ ∀ j : Fin (2 * m), H.Adj top₁ (embTwo m j) ↔ j ≠ d)
  have hsum_R_le : ∑ q' : Fin (2 * (m + 1)), #(R q') ≤
      ∑ q ∈ Finset.univ.filter (bot₂ < ·),
        #(realizations (perturbSeq (halfGraphSeq (m + 2)) bot₂ q)) := by
    rw [show ∑ q' : Fin (2 * (m + 1)), #(R q') =
        ∑ q ∈ Finset.univ.map mid₁,
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) bot₂ q)) from
        (Finset.sum_map Finset.univ mid₁ fun q ↦
          #(realizations (perturbSeq (halfGraphSeq (m + 2)) bot₂ q))).symm]
    refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
    rcases Finset.mem_map.mp hq with ⟨q', _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change 0 < (embMid (m + 1) q').1; simp⟩
  have hbase : ∀ q' : Fin (2 * (m + 1)),
      halfGraph (m + 2) ⊔ fromEdgeSet {s(bot₂, mid₁ q')} ∈ R q' := fun q' ↦ by
    have hq' := q'.2
    refine addEdge_mem_realizations
      (fun h ↦ by have := congrArg Fin.val h; dsimp [bot₂, mid₁] at this; omega)
      (halfGraph_mem_realizations (m + 2)) ?_
    rw [halfGraph_adj]; dsimp [bot₂, mid₁]; omega
  have hR_mid : ∀ w : Fin (2 * m), 1 + #(Rplus w) ≤ #(R (mid₀ w)) := fun w ↦ by
    have hw := w.2
    let Gb := halfGraph (m + 2) ⊔ fromEdgeSet {s(bot₂, mid₁ (mid₀ w))}
    have hGb_not : ¬ Gb.Adj bot₂ top₁ := by
      simp only [Gb, sup_adj, halfGraph_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      dsimp [bot₂, top₁, mid₁, mid₀]
      rintro (⟨_, h1⟩ | ⟨⟨_, h3⟩ | ⟨h4, _⟩, _⟩)
      · omega
      · have := congrArg Fin.val h3; simp at this; omega
      · have := congrArg Fin.val h4; dsimp [bot₂, top₁] at this; omega
    have hsub : Rplus w ⊆ (R (mid₀ w)).erase Gb := fun H hH ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hGb_not (heq ▸ (Finset.mem_filter.mp hH).2),
        (Finset.mem_filter.mp hH).1⟩
    have hle : #(Rplus w) ≤ #((R (mid₀ w)).erase Gb) := Finset.card_le_card hsub
    have her : #((R (mid₀ w)).erase Gb) + 1 = #(R (mid₀ w)) :=
      Finset.card_erase_add_one (hbase (mid₀ w) : Gb ∈ R (mid₀ w))
    omega
  have hsplit : 2 * (m + 1) + ∑ w : Fin (2 * m), #(Rplus w) ≤
      ∑ q' : Fin (2 * (m + 1)), #(R q') := by
    let M₀ : Finset (Fin (2 * (m + 1))) := Finset.univ.map mid₀
    have h1 : ∑ q' : Fin (2 * (m + 1)), #(R q') =
        ∑ q' ∈ M₀, #(R q') + ∑ q' ∈ M₀ᶜ, #(R q') :=
      (Finset.sum_add_sum_compl M₀ (fun q' ↦ #(R q'))).symm
    have h2 : 2 * m + ∑ w : Fin (2 * m), #(Rplus w) ≤ ∑ q' ∈ M₀, #(R q') := by
      calc 2 * m + ∑ w : Fin (2 * m), #(Rplus w)
          = ∑ w : Fin (2 * m), (1 + #(Rplus w)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
        _ ≤ ∑ w : Fin (2 * m), #(R (mid₀ w)) := Finset.sum_le_sum fun w _ ↦ hR_mid w
        _ = ∑ q' ∈ M₀, #(R q') := (Finset.sum_map Finset.univ mid₀ fun q' ↦ #(R q')).symm
    have h3 : 2 ≤ ∑ q' ∈ M₀ᶜ, #(R q') := by
      have hM₀ : #M₀ = 2 * m := by simp [M₀]
      have htot := Finset.card_add_card_compl M₀
      rw [Fintype.card_fin, hM₀] at htot
      have hc : #(M₀ᶜ) = 2 := by omega
      calc 2 = #(M₀ᶜ) := hc.symm
        _ = ∑ _q' ∈ M₀ᶜ, 1 := by simp
        _ ≤ ∑ q' ∈ M₀ᶜ, #(R q') := Finset.sum_le_sum fun q' _ ↦ Finset.card_pos.mpr ⟨_, hbase q'⟩
    omega
  have hcell_le : ∀ {w d : Fin (2 * m)}, w ≠ d →
      #(realizations (perturbSeq (halfGraphSeq m) w d)) ≤ #(Rcell w d) := by
    intro w d hwd
    have hemb_eq : mid₁ (mid₀ w) = embTwo m w := Fin.ext (by simp [mid₁, mid₀])
    refine Finset.card_le_card_of_injOn (extTwoStepGraph m d)
      (fun K hK ↦ ?_) (fun K₁ _ K₂ _ heq ↦ ?_)
    · rw [Finset.mem_coe] at hK ⊢
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, fun j ↦ ?_⟩
      · dsimp [R]; rw [hemb_eq]; exact extTwoStepGraph_mem_realizations hwd hK
      · exact ⟨fun hc ↦ by have := congrArg Fin.val hc; dsimp [bot₂, top₁] at this; omega,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [bot₂]; omega⟩)))⟩
      · have hj := j.2; have hd := d.2
        have htop_val : top₁.1 = 2 * m + 2 := rfl
        simp only [extTwoStepGraph, embTwo_val]
        refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hne ↦ ⟨fun hc ↦ by
          have := congrArg Fin.val hc; simp [htop_val] at this; omega,
          Or.inr (Or.inr (Or.inl ⟨htop_val, fun hc ↦ hne (Fin.ext (by omega))⟩))⟩⟩
        rcases h with h1 | h2 | ⟨_, h3⟩ | ⟨h4, _⟩ | ⟨i, _, hi, _, _⟩
        · rw [htop_val] at h1; omega
        · omega
        · exact fun heq ↦ h3 (by rw [heq])
        · omega
        · have := i.2; have := congrArg Fin.val hi; simp [htop_val] at this; omega
    · ext i j; have hi := i.2; have hj := j.2
      have h := congrArg (fun G ↦ G.Adj (embTwo m i) (embTwo m j)) heq
      dsimp [extTwoStepGraph] at h
      constructor <;> intro hij
      · rcases (h.mp ⟨(embTwo_injective m).ne hij.ne,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩)))⟩).2
          with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨a, b, ha, hb, hab⟩
        · simp at h1; omega
        · simp at h2; omega
        · simp at h3; omega
        · simp at h4; omega
        · exact embTwo_injective m ha ▸ embTwo_injective m hb ▸ hab
      · rcases (h.mpr ⟨(embTwo_injective m).ne hij.ne,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩)))⟩).2
          with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨a, b, ha, hb, hab⟩
        · simp at h1; omega
        · simp at h2; omega
        · simp at h3; omega
        · simp at h4; omega
        · exact embTwo_injective m ha ▸ embTwo_injective m hb ▸ hab
  have hRplus_ge : ∀ w : Fin (2 * m),
      ∑ d ∈ Finset.univ.erase w, #(Rcell w d) ≤ #(Rplus w) := fun w ↦ by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun d _ ↦ Finset.filter_subset _ _)
    · intro d₁ _ d₂ _ hne
      change Disjoint (Rcell w d₁) (Rcell w d₂)
      rw [Finset.disjoint_left]
      intro H h1 h2
      have hd1 := (Finset.mem_filter.mp h1).2 d₁
      have hd2 := (Finset.mem_filter.mp h2).2 d₁
      exact (hd1.mp (hd2.mpr hne)) rfl
  have htwo_Sm : 2 * strictPerturbSum m ≤ ∑ w : Fin (2 * m), #(Rplus w) := by
    let f : Fin (2 * m) → Fin (2 * m) → ℕ :=
      fun w d ↦ #(realizations (perturbSeq (halfGraphSeq m) w d))
    have hsymm : ∀ u v : Fin (2 * m), f v u = f u v := fun u v ↦ by
      dsimp [f]; rw [perturbSeq_comm]
    have hdouble : 2 * strictPerturbSum m =
        ∑ w : Fin (2 * m), ∑ d ∈ Finset.univ.erase w, f w d := by
      have h1 : ∑ w : Fin (2 * m), ∑ d ∈ Finset.univ.erase w, f w d =
          ∑ pq ∈ (Finset.univ : Finset (Fin (2 * m))).offDiag, f pq.1 pq.2 := by
        have hoff : (Finset.univ : Finset (Fin (2 * m))).offDiag =
            Finset.univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.1 ≠ pq.2) := by
          ext ⟨u, v⟩; simp
        rw [hoff, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext v; simp [eq_comm]
      have hlt_gt : (Finset.univ : Finset (Fin (2 * m))).offDiag =
          (Finset.univ.filter fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.1 < pq.2) ∪
          (Finset.univ.filter fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.2 < pq.1) := by
        ext ⟨u, v⟩; simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_or_gt_of_ne h, fun h ↦ h.elim (·.ne) (·.ne')⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.1 < pq.2)
          (Finset.univ.filter fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.2 < pq.1) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hbij : ∑ pq ∈ Finset.univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.2 < pq.1),
            f pq.1 pq.2 =
          ∑ pq ∈ Finset.univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.1 < pq.2),
            f pq.1 pq.2 :=
        Finset.sum_bij (fun pq _ ↦ (pq.2, pq.1))
          (fun ⟨u, v⟩ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa [Prod.mk.injEq, and_comm] using h)
          (fun ⟨u, v⟩ h ↦ ⟨(v, u),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
          (fun pq _ ↦ hsymm pq.2 pq.1)
      have hlt_sum : ∑ pq ∈ Finset.univ.filter (fun pq : Fin (2 * m) × Fin (2 * m) ↦ pq.1 < pq.2),
          f pq.1 pq.2 = strictPerturbSum m := by
        simp only [strictPerturbSum, f, Finset.sum_filter]
        exact Fintype.sum_prod_type _
      rw [h1, hlt_gt, Finset.sum_union hdisj, hbij, hlt_sum, two_mul]
    rw [hdouble]
    refine Finset.sum_le_sum fun w _ ↦ (Finset.sum_le_sum fun d hd ↦ ?_).trans (hRplus_ge w)
    exact hcell_le (Finset.mem_erase.mp hd).1.symm
  omega

private lemma strictPerturbSum_rec (m : ℕ) :
    strictPerturbSum (m + 1) + 2 * strictPerturbSum m + 2 * (m + 1) ≤
      strictPerturbSum (m + 2) := by
  have hA := strictPerturbSum_partA m
  have hB := strictPerturbSum_partB m
  set bot₂ : Fin (2 * (m + 2)) := ⟨0, by omega⟩
  have hsplit : strictPerturbSum (m + 2) =
      (∑ q ∈ Finset.univ.filter (bot₂ < ·),
        #(realizations (perturbSeq (halfGraphSeq (m + 2)) bot₂ q))) +
      ∑ p ∈ Finset.univ.erase bot₂, ∑ q ∈ Finset.univ.filter (p < ·),
        #(realizations (perturbSeq (halfGraphSeq (m + 2)) p q)) := by
    rw [strictPerturbSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot₂)]
  omega

private lemma mul_strictPerturbSum_ge {k : ℕ} (hk : 3 ≤ k) :
    23 * 2 ^ k ≤ 16 * strictPerturbSum k := by
  have hs2 : 2 ≤ strictPerturbSum 2 := by
    have h := strictPerturbSum_rec 0; change _ ≤ strictPerturbSum 2 at h; omega
  have hs3 : 13 ≤ strictPerturbSum 3 := thirteen_le_strictPerturbSum_three
  have hs4 : 23 ≤ strictPerturbSum 4 := by
    have h := strictPerturbSum_rec 2
    change strictPerturbSum 3 + 2 * strictPerturbSum 2 + 6 ≤ strictPerturbSum 4 at h; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m'
    · norm_num; omega
    · norm_num; omega
    · have hrec := strictPerturbSum_rec (3 + m')
      have ih1 := ih (m' + 1) (by omega)
      have ih0 := ih m' (by omega)
      have h1 : 3 + (m' + 1 + 1) = (3 + m') + 2 := by omega
      have h2 : 3 + (m' + 1) = (3 + m') + 1 := by omega
      rw [h1]
      rw [h2] at ih1
      have hp1 : 2 ^ ((3 + m') + 2) = 4 * 2 ^ (3 + m') := by ring
      have hp2 : 2 ^ ((3 + m') + 1) = 2 * 2 ^ (3 + m') := by ring
      rw [hp1]; rw [hp2] at ih1; omega

/-- For `3 ≤ k`, the half-graph degree sequence `halfGraphSeq k` satisfies
`2 ^ k ≤ partialPPStrict (halfGraphSeq k)`. -/
theorem two_pow_le_partialPPStrict_halfGraphSeq {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ k ≤ partialPPStrict (halfGraphSeq k) := by
  rw [partialPPStrict_halfGraphSeq_eq]
  have hnat : 2 ^ k ≤ strictPerturbSum k := by have := mul_strictPerturbSum_ge hk; omega
  exact_mod_cast hnat

/-- For `3 ≤ k`, `2 ^ k ≤ partialPP (halfGraphSeq k)`. -/
theorem two_pow_le_partialPP_halfGraphSeq {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ k ≤ partialPP (halfGraphSeq k) :=
  (two_pow_le_partialPPStrict_halfGraphSeq hk).trans (partialPPStrict_le_partialPP _)

/-- Sharpened exponential lower bound `2 ^ ((2 * k + 1) / 2) ≤ partialPPStrict (halfGraphSeq k)`
for `3 ≤ k`, covering odd parameters `r = 2 * k + 1` as well as even `r = 2 * k`. -/
theorem two_rpow_odd_le_partialPPStrict_halfGraphSeq {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ partialPPStrict (halfGraphSeq k) := by
  rw [partialPPStrict_halfGraphSeq_eq, ← sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)]
  have hcast : (23 : ℝ) * (2 : ℝ) ^ k ≤ 16 * (strictPerturbSum k : ℝ) := by
    exact_mod_cast mul_strictPerturbSum_ge hk
  have hsq : ((2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2)) ^ 2 = 2 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    have hexp : ((2 * k + 1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]; ring
  rw [hsq]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hposS : (0 : ℝ) ≤ (strictPerturbSum k : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Sharpened exponential lower bound `2 ^ ((2 * k + 1) / 2) ≤ partialPP (halfGraphSeq k)` for
`3 ≤ k`. -/
theorem two_rpow_odd_le_partialPP_halfGraphSeq {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) ≤ partialPP (halfGraphSeq k) :=
  (two_rpow_odd_le_partialPPStrict_halfGraphSeq hk).trans (partialPPStrict_le_partialPP _)

end ExponentialHalfGraph

end Papers.arxiv_2511_13564
