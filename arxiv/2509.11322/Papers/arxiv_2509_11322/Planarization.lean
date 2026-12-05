module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarDiskGadget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Planarization of Arithmetic Circuits

This module formalizes `Lemma lem:planarization` (`prelims.tex:85-92`): every fan-in-2 arithmetic
circuit of size `s` can be planarized into a fan-in-2 planar arithmetic circuit of size
`(2 * s + 1) * (4 * s + 1)` (`O(s²)`) preserving `IsReadOnce` and every gate polynomial
(`Computes` / `ComputesTuple`), via a direct crossover-grid embedding into `triGrid`.

## Main results

* `planarization_circuit`: full multi-output / gate-preserving quadratic planarization.
* `lemma_planarization`: single-output corollary (`C_p(f) = O(C(f)²)`).
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Finset

section Planarization

variable {F ι : Type*} [CommRing F]

/-- `Lemma lem:planarization` (`prelims.tex:85-92`): every fan-in-2 arithmetic circuit `Φ` of size
`s` can be planarized into a fan-in-2 planar arithmetic circuit `Φ'` of size
`(2 * s + 1) * (4 * s + 1)` (`≤ 25 * s²` for `s ≥ 1`), preserving `IsReadOnce` and every gate
polynomial (`Computes` / `ComputesTuple`).

Implemented via a direct embedding into `triGrid (2 * s + 1) (4 * s + 1)` where row `2 * j`
carries `Φ.gatePoly j` eastward from `(2 * j, 4 * j + 3)` and columns `4 * k + 1`, `4 * k + 3`
route the `≤ 2` inputs of gate `k` southward across intervening horizontal tracks via 3-gate
additive crossover gadgets (`S = A + B`, `H' = S - B`, `V' = S - A`). -/
private def pIdx (s r c : ℕ) (hr : r < 2 * s + 1) (hc : c < 4 * s + 1) :
    Fin ((2 * s + 1) * (4 * s + 1)) :=
  ⟨r * (4 * s + 1) + c, by
    have : r * (4 * s + 1) + c < (r + 1) * (4 * s + 1) := by nlinarith
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right (4 * s + 1) hr)⟩

private lemma pIdx_div {s r c : ℕ} {hr : r < 2 * s + 1} {hc : c < 4 * s + 1} :
    (pIdx s r c hr hc).val / (4 * s + 1) = r := by
  dsimp [pIdx]
  rw [Nat.mul_comm r (4 * s + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]

private lemma pIdx_mod {s r c : ℕ} {hr : r < 2 * s + 1} {hc : c < 4 * s + 1} :
    (pIdx s r c hr hc).val % (4 * s + 1) = c := by
  dsimp [pIdx]
  rw [Nat.mul_comm r (4 * s + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private noncomputable def pKids (Φ : ArithCircuit F ι) (k : Fin Φ.size) : List (Fin Φ.size) :=
  (Φ.inEdges k).sort (· ≤ ·)

private noncomputable def pChild1 (Φ : ArithCircuit F ι) (k : Fin Φ.size) : Option (Fin Φ.size) :=
  (pKids Φ k)[0]?

private noncomputable def pChild2 (Φ : ArithCircuit F ι) (k : Fin Φ.size) : Option (Fin Φ.size) :=
  (pKids Φ k)[1]?

private noncomputable def pColSrc (Φ : ArithCircuit F ι) (c : ℕ) :
    Option (Fin Φ.size × Fin Φ.size) :=
  if hc : c < 4 * Φ.size then
    let k : Fin Φ.size := ⟨c / 4, by omega⟩
    if c % 4 = 1 then (pChild1 Φ k).map (k, ·)
    else if c % 4 = 3 then (pChild2 Φ k).map (k, ·)
    else none
  else none

private noncomputable def pCell (Φ : ArithCircuit F ι)
    (v : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1))) :
    GateLabel F ι × Finset (Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1))) ×
      (Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)) → F) := by
  classical
  let s := Φ.size
  let r := v.val / (4 * s + 1)
  let c := v.val % (4 * s + 1)
  have hr : r < 2 * s + 1 :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm (2 * s + 1) (4 * s + 1) ▸ v.isLt)
  have hc : c < 4 * s + 1 := Nat.mod_lt v.val (by omega)
  exact
    if hmain : r % 2 = 0 ∧ r / 2 < s ∧ c = 4 * (r / 2) + 3 then
      let k : Fin s := ⟨r / 2, hmain.2.1⟩
      match pChild1 Φ k, pChild2 Φ k with
      | none, none => (Φ.gate k, ∅, fun _ => 0)
      | some u₁, none =>
        let p₁ := pIdx s r (c - 1) hr (by omega)
        (Φ.gate k, {p₁}, fun a => if a = p₁ then Φ.wireWeight u₁ k else 0)
      | none, some u₂ =>
        let p₂ := pIdx s (r - 1) c (by omega) hc
        (Φ.gate k, {p₂}, fun a => if a = p₂ then Φ.wireWeight u₂ k else 0)
      | some u₁, some u₂ =>
        let p₁ := pIdx s r (c - 1) hr (by omega)
        let p₂ := pIdx s (r - 1) c (by omega) hc
        (Φ.gate k, {p₁, p₂}, fun a =>
          if a = p₁ then Φ.wireWeight u₁ k
          else if a = p₂ then Φ.wireWeight u₂ k else 0)
    else if hbr : r % 2 = 0 ∧ r / 2 < s ∧ c = 4 * (r / 2) + 2 then
      let k : Fin s := ⟨r / 2, hbr.2.1⟩
      match pChild1 Φ k with
      | some _ =>
        let p := pIdx s r (c - 1) hr (by omega)
        (.add, {p}, fun a => if a = p then 1 else 0)
      | none => (.const 0, ∅, fun _ => 0)
    else if hland : r % 2 = 0 ∧ r / 2 < s ∧ c = 4 * (r / 2) + 1 then
      let k : Fin s := ⟨r / 2, hland.2.1⟩
      match pChild1 Φ k with
      | some _ =>
        let p := pIdx s (r - 1) c (by omega) hc
        (.add, {p}, fun a => if a = p then 1 else 0)
      | none => (.const 0, ∅, fun _ => 0)
    else if hhor : r % 2 = 0 ∧ r / 2 < s ∧ 4 * (r / 2) + 3 < c then
      let i : Fin s := ⟨r / 2, hhor.2.1⟩
      match pColSrc Φ c with
      | some (k, u) =>
        if hu : u.val < i.val ∧ i.val < k.val then
          let hIn := pIdx s r (c - 1) hr (by omega)
          let vIn := pIdx s (r - 1) c (by omega) hc
          (.add, {hIn, vIn}, fun a => if a = hIn ∨ a = vIn then 1 else 0)
        else
          match pColSrc Φ (c - 1) with
          | some (k', u') =>
            if hu' : u'.val < i.val ∧ i.val < k'.val then
              let sGate := pIdx s r (c - 1) hr (by omega)
              let vIn := pIdx s (r - 1) (c - 1) (by omega) (by omega)
              (.add, {sGate, vIn}, fun a => if a = sGate then 1 else if a = vIn then -1 else 0)
            else
              let p := pIdx s r (c - 1) hr (by omega)
              (.add, {p}, fun a => if a = p then 1 else 0)
          | none =>
            let p := pIdx s r (c - 1) hr (by omega)
            (.add, {p}, fun a => if a = p then 1 else 0)
      | none =>
        match pColSrc Φ (c - 1) with
        | some (k', u') =>
          if hu' : u'.val < i.val ∧ i.val < k'.val then
            let sGate := pIdx s r (c - 1) hr (by omega)
            let vIn := pIdx s (r - 1) (c - 1) (by omega) (by omega)
            (.add, {sGate, vIn}, fun a => if a = sGate then 1 else if a = vIn then -1 else 0)
          else
            let p := pIdx s r (c - 1) hr (by omega)
            (.add, {p}, fun a => if a = p then 1 else 0)
        | none =>
          let p := pIdx s r (c - 1) hr (by omega)
          (.add, {p}, fun a => if a = p then 1 else 0)
    else if hodd : r % 2 = 1 ∧ r / 2 < s then
      let i : Fin s := ⟨r / 2, hodd.2⟩
      match pColSrc Φ c with
      | some (k, u) =>
        if hu_eq : u.val = i.val then
          let p := pIdx s (r - 1) c (by omega) hc
          (.add, {p}, fun a => if a = p then 1 else 0)
        else if hu_lt : u.val < i.val ∧ i.val < k.val then
          let sGate := pIdx s (r - 1) c (by omega) hc
          let hIn := pIdx s (r - 1) (c - 1) (by omega) (by omega)
          (.add, {sGate, hIn}, fun a => if a = sGate then 1 else if a = hIn then -1 else 0)
        else (.const 0, ∅, fun _ => 0)
      | none => (.const 0, ∅, fun _ => 0)
    else (.const 0, ∅, fun _ => 0)

omit [CommRing F] in
private lemma pChild1_lt (Φ : ArithCircuit F ι) (k u : Fin Φ.size)
    (h : pChild1 Φ k = some u) : u < k :=
  Φ.acyclic k u ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? h))

omit [CommRing F] in
private lemma pChild2_lt (Φ : ArithCircuit F ι) (k u : Fin Φ.size)
    (h : pChild2 Φ k = some u) : u < k :=
  Φ.acyclic k u ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? h))

omit [CommRing F] in
private lemma pChild_ne (Φ : ArithCircuit F ι) (k u₁ u₂ : Fin Φ.size)
    (h1 : pChild1 Φ k = some u₁) (h2 : pChild2 Φ k = some u₂) : u₁ ≠ u₂ := by
  intro heq; subst heq
  have hnd : (pKids Φ k).Nodup := Finset.sort_nodup _ _
  obtain ⟨h0, he0⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨h1', he1⟩ := List.getElem?_eq_some_iff.mp h2
  have := (List.Nodup.getElem_inj_iff hnd).mp (he0.trans he1.symm)
  omega

omit [CommRing F] in
private lemma pInEdges_eq (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo) (k : Fin Φ.size) :
    Φ.inEdges k =
      match pChild1 Φ k, pChild2 Φ k with
      | none, none => ∅
      | some u₁, none => {u₁}
      | none, some u₂ => {u₂}
      | some u₁, some u₂ => {u₁, u₂} := by
  have hlen : (pKids Φ k).length ≤ 2 := by simpa [pKids] using Φ.isFanInTwo_iff.mp hfi k
  ext u
  rw [← Finset.mem_sort (r := (· ≤ ·)) (s := Φ.inEdges k)]
  change u ∈ pKids Φ k ↔ _
  cases hL : pKids Φ k with
  | nil => simp [pChild1, pChild2, hL]
  | cons a t =>
    cases t with
    | nil => simp [pChild1, pChild2, hL]
    | cons b t' =>
      cases t' with
      | nil => simp [pChild1, pChild2, hL]
      | cons _ _ => rw [hL] at hlen; simp at hlen

omit [CommRing F] in
private lemma pDiv_lt (Φ : ArithCircuit F ι)
    (v : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1))) :
    v.val / (4 * Φ.size + 1) < 2 * Φ.size + 1 :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm (2 * Φ.size + 1) (4 * Φ.size + 1) ▸ v.isLt)

omit [CommRing F] in
private lemma pStep_lt (Φ : ArithCircuit F ι)
    (u v : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)))
    (h : triGridStep (2 * Φ.size + 1) (4 * Φ.size + 1) u v) : u < v := by
  rw [triGridStep_iff] at h
  rcases h with ⟨_, h⟩
  apply Fin.lt_def.mpr
  have h1 := Nat.div_add_mod u.val (4 * Φ.size + 1)
  have h2 := Nat.div_add_mod v.val (4 * Φ.size + 1)
  rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> nlinarith

omit [CommRing F] in
private lemma pColSrc_odd (Φ : ArithCircuit F ι) (c : ℕ) (k u : Fin Φ.size)
    (h : pColSrc Φ c = some (k, u)) :
    c % 2 = 1 ∧ c < 4 * Φ.size ∧ (c = 4 * k.val + 1 ∨ c = 4 * k.val + 3) ∧ u < k := by
  unfold pColSrc at h; dsimp only at h
  split_ifs at h with hc h1 h3
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨u0, hu0, rfl, rfl⟩ := h
    refine ⟨by omega, hc, Or.inl (by dsimp; omega), pChild1_lt Φ _ _ hu0⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨u0, hu0, rfl, rfl⟩ := h
    refine ⟨by omega, hc, Or.inr (by dsimp; omega), pChild2_lt Φ _ _ hu0⟩

omit [CommRing F] in
private lemma pColSrc_even (Φ : ArithCircuit F ι) (c : ℕ) (hc : c % 2 = 0) :
    pColSrc Φ c = none := by
  unfold pColSrc; dsimp only
  split_ifs with hlt h1 h3
  · omega
  · omega
  · rfl
  · rfl

private lemma pCell_step (Φ : ArithCircuit F ι) :
    ∀ v u : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)),
      u ∈ (pCell Φ v).2.1 → triGridStep (2 * Φ.size + 1) (4 * Φ.size + 1) u v := by
  classical
  have hN_pos : 0 < 4 * Φ.size + 1 := by omega
  have hdiv_lt := pDiv_lt Φ
  have hchild1_lt := pChild1_lt Φ
  have hchild2_lt := pChild2_lt Φ
  intro v u hu
  have hr_lt : v.val / (4 * Φ.size + 1) < (2 * Φ.size + 1) := hdiv_lt v
  have hc_lt : v.val % (4 * Φ.size + 1) < (4 * Φ.size + 1) := Nat.mod_lt v.val hN_pos
  have hW : ∀ (hc1 : 1 ≤ v.val % (4 * Φ.size + 1)),
      triGridStep (2 * Φ.size + 1) (4 * Φ.size + 1) (pIdx Φ.size (v.val / (4 * Φ.size +
        1)) (v.val % (4 * Φ.size + 1) - 1) hr_lt
        (lt_of_le_of_lt (Nat.sub_le _ _) hc_lt)) v := by
    intro hc1; rw [triGridStep_iff]; refine ⟨hN_pos, ?_⟩
    rw [pIdx_div, pIdx_mod]; left; exact ⟨rfl, by omega⟩
  have hN' : ∀ (hr1 : 1 ≤ v.val / (4 * Φ.size + 1)),
      triGridStep (2 * Φ.size + 1) (4 * Φ.size + 1) (pIdx Φ.size (v.val / (4 * Φ.size +
        1) - 1) (v.val % (4 * Φ.size + 1))
        (lt_of_le_of_lt (Nat.sub_le _ _) hr_lt) hc_lt) v := by
    intro hr1; rw [triGridStep_iff]; refine ⟨hN_pos, ?_⟩
    rw [pIdx_div, pIdx_mod]; right; left; exact ⟨by omega, rfl⟩
  have hNW : ∀ (hr1 : 1 ≤ v.val / (4 * Φ.size + 1)) (hc1 : 1 ≤ v.val % (4 * Φ.size + 1)),
      triGridStep (2 * Φ.size + 1) (4 * Φ.size + 1) (pIdx Φ.size (v.val / (4 * Φ.size +
        1) - 1) (v.val % (4 * Φ.size + 1) - 1)
        (lt_of_le_of_lt (Nat.sub_le _ _) hr_lt)
        (lt_of_le_of_lt (Nat.sub_le _ _) hc_lt)) v := by
    intro hr1 hc1; rw [triGridStep_iff]; refine ⟨hN_pos, ?_⟩
    rw [pIdx_div, pIdx_mod]; right; right; exact ⟨by omega, by omega⟩
  by_cases hmain : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
      v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3
  · have hcd : pCell Φ v = match pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩,
        pChild2 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ with
      | none, none => (Φ.gate ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩, ∅, fun _ => 0)
      | some u₁, none =>
        let p₁ :=
          pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size + 1) - 1) hr_lt (by omega)
        (Φ.gate ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩, {p₁}, fun a =>
          if a = p₁ then Φ.wireWeight u₁ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ else 0)
      | none, some u₂ =>
        let p₂ :=
          pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size + 1)) (by omega) hc_lt
        (Φ.gate ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩, {p₂}, fun a =>
          if a = p₂ then Φ.wireWeight u₂ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ else 0)
      | some u₁, some u₂ =>
        let p₁ :=
          pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size + 1) - 1) hr_lt (by omega)
        let p₂ :=
          pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size + 1)) (by omega) hc_lt
        (Φ.gate ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩, {p₁, p₂}, fun a =>
          if a = p₁ then Φ.wireWeight u₁ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩
          else if a = p₂ then Φ.wireWeight u₂ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ else 0) :=
      dite_eq_left hmain
    rw [hcd] at hu
    rcases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ with _ | u₁ <;>
      rcases h2 : pChild2 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ with _ | u₂ <;>
      rw [h1, h2] at hu
    · exact absurd hu (Finset.notMem_empty _)
    · have hlt := hchild2_lt _ _ h2
      rw [Finset.mem_singleton.mp hu]
      exact hN' (by have : u₂.val < v.val / (4 * Φ.size + 1) / 2 := hlt; omega)
    · rw [Finset.mem_singleton.mp hu]; exact hW (by omega)
    · have hlt := hchild2_lt _ _ h2
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · exact hW (by omega)
      · rw [Finset.mem_singleton.mp hu2]
        exact hN' (by have : u₂.val < v.val / (4 * Φ.size + 1) / 2 := hlt; omega)
  · by_cases hbr : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
        v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2
    · have hcd : (pCell Φ v).2.1 = match pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hbr.2.1⟩ with
        | some _ =>
          {pIdx Φ.size (v.val / (4 * Φ.size + 1))
            (v.val % (4 * Φ.size + 1) - 1) hr_lt (by omega)}
        | none => ∅ := by
        unfold pCell; dsimp only; rw [dite_eq_right hmain, dite_eq_left hbr]
        cases pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hbr.2.1⟩ <;> rfl
      rw [hcd] at hu
      cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hbr.2.1⟩ with
      | none => rw [h1] at hu; exact absurd hu (Finset.notMem_empty _)
      | some u₁ => rw [h1] at hu; rw [Finset.mem_singleton.mp hu]; exact hW (by omega)
    · by_cases hland : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1
      · have hcd : (pCell Φ v).2.1 =
            match pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hland.2.1⟩ with
          | some _ =>
            {pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1)
              (v.val % (4 * Φ.size + 1)) (by omega) hc_lt}
          | none => ∅ := by
          unfold pCell; dsimp only
          rw [dite_eq_right hmain, dite_eq_right hbr, dite_eq_left hland]
          cases pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hland.2.1⟩ <;> rfl
        rw [hcd] at hu
        cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hland.2.1⟩ with
        | none => rw [h1] at hu; exact absurd hu (Finset.notMem_empty _)
        | some u₁ =>
          rw [h1] at hu
          have hlt := hchild1_lt _ _ h1
          rw [Finset.mem_singleton.mp hu]
          exact hN' (by have : u₁.val < v.val / (4 * Φ.size + 1) / 2 := hlt; omega)
      · by_cases hhor : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            4 * (v.val / (4 * Φ.size + 1) / 2) + 3 < v.val % (4 * Φ.size + 1)
        · have hcd : pCell Φ v =
            let i : Fin Φ.size := ⟨v.val / (4 * Φ.size + 1) / 2, hhor.2.1⟩
            match pColSrc Φ (v.val % (4 * Φ.size + 1)) with
            | some (k, u0) =>
              if hu0 : u0.val < i.val ∧ i.val < k.val then
                let hIn :=
                  pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                  1) - 1) hr_lt (by omega)
                let vIn :=
                  pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                  1)) (by omega) hc_lt
                (.add, {hIn, vIn}, fun a => if a = hIn ∨ a = vIn then 1 else 0)
              else
                match pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
                | some (k', u') =>
                  if hu' : u'.val < i.val ∧ i.val < k'.val then
                    let sGate :=
                      pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                      1) - 1) hr_lt (by omega)
                    let vIn :=
                      pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                      1) - 1) (by omega) (by omega)
                    (.add, {sGate, vIn}, fun a =>
                      if a = sGate then 1 else if a = vIn then -1 else 0)
                  else
                    let p :=
                      pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                      1) - 1) hr_lt (by omega)
                    (.add, {p}, fun a => if a = p then 1 else 0)
                | none =>
                  let p :=
                    pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                    1) - 1) hr_lt (by omega)
                  (.add, {p}, fun a => if a = p then 1 else 0)
            | none =>
              match pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
              | some (k', u') =>
                if hu' : u'.val < i.val ∧ i.val < k'.val then
                  let sGate :=
                    pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                    1) - 1) hr_lt (by omega)
                  let vIn :=
                    pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                    1) - 1) (by omega) (by omega)
                  (.add, {sGate, vIn}, fun a =>
                    if a = sGate then 1 else if a = vIn then -1 else 0)
                else
                  let p :=
                    pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                    1) - 1) hr_lt (by omega)
                  (.add, {p}, fun a => if a = p then 1 else 0)
              | none =>
                let p :=
                  pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                  1) - 1) hr_lt (by omega)
                (.add, {p}, fun a => if a = p then 1 else 0) := by
            unfold pCell; dsimp only
            rw [dite_eq_right hmain, dite_eq_right hbr, dite_eq_right hland, dite_eq_left hhor]
          rw [hcd] at hu
          cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
          | none =>
            rw [hcs] at hu
            cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
            | none => rw [hcs1] at hu; rw [Finset.mem_singleton.mp hu]; exact hW (by omega)
            | some p' =>
              rcases p' with ⟨k', u'⟩; rw [hcs1] at hu
              dsimp only at hu
              by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                  v.val / (4 * Φ.size + 1) / 2 < k'.val
              · rw [dite_eq_left hu'] at hu
                rcases Finset.mem_insert.mp hu with rfl | hu2
                · exact hW (by omega)
                · rw [Finset.mem_singleton.mp hu2]; exact hNW (by omega) (by omega)
              · rw [dite_eq_right hu'] at hu; rw [Finset.mem_singleton.mp hu]; exact hW (by omega)
          | some p =>
            rcases p with ⟨k, u0⟩; rw [hcs] at hu
            dsimp only at hu
            by_cases hu0 : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                v.val / (4 * Φ.size + 1) / 2 < k.val
            · rw [dite_eq_left hu0] at hu
              rcases Finset.mem_insert.mp hu with rfl | hu2
              · exact hW (by omega)
              · rw [Finset.mem_singleton.mp hu2]; exact hN' (by omega)
            · rw [dite_eq_right hu0] at hu
              cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
              | none => rw [hcs1] at hu; rw [Finset.mem_singleton.mp hu]; exact hW (by omega)
              | some p' =>
                rcases p' with ⟨k', u'⟩; rw [hcs1] at hu
                dsimp only at hu
                by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                    v.val / (4 * Φ.size + 1) / 2 < k'.val
                · rw [dite_eq_left hu'] at hu
                  rcases Finset.mem_insert.mp hu with rfl | hu2
                  · exact hW (by omega)
                  · rw [Finset.mem_singleton.mp hu2]; exact hNW (by omega) (by omega)
                · rw [dite_eq_right hu'] at hu
                  rw [Finset.mem_singleton.mp hu]; exact hW (by omega)
        · by_cases hodd : v.val / (4 * Φ.size + 1) % 2 = 1 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size
          · have hcd : (pCell Φ v).2.1 =
              match pColSrc Φ (v.val % (4 * Φ.size + 1)) with
              | some (k, u0) =>
                if u0.val = v.val / (4 * Φ.size + 1) / 2 then
                  {pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1)
                    (v.val % (4 * Φ.size + 1)) (by omega) hc_lt}
                else if u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                    v.val / (4 * Φ.size + 1) / 2 < k.val then
                  {pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1)
                      (v.val % (4 * Φ.size + 1)) (by omega) hc_lt,
                   pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1)
                      (v.val % (4 * Φ.size + 1) - 1) (by omega) (by omega)}
                else ∅
              | none => ∅ := by
              unfold pCell; dsimp only
              rw [dite_eq_right hmain, dite_eq_right hbr, dite_eq_right hland,
                dite_eq_right hhor, dite_eq_left hodd]
              cases pColSrc Φ (v.val % (4 * Φ.size + 1)) with
              | none => rfl
              | some p =>
                rcases p with ⟨k, u0⟩
                dsimp only
                by_cases h1 : u0.val = v.val / (4 * Φ.size + 1) / 2
                · rw [dite_eq_left h1, ite_eq_left h1]
                · rw [dite_eq_right h1, ite_eq_right h1]
                  by_cases h2 : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                      v.val / (4 * Φ.size + 1) / 2 < k.val
                  · rw [dite_eq_left h2, ite_eq_left h2]
                  · rw [dite_eq_right h2, ite_eq_right h2]
            rw [hcd] at hu
            cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
            | none => rw [hcs] at hu; exact absurd hu (Finset.notMem_empty _)
            | some p =>
              rcases p with ⟨k, u0⟩; rw [hcs] at hu
              dsimp only at hu
              by_cases hu_eq : u0.val = v.val / (4 * Φ.size + 1) / 2
              · rw [ite_eq_left hu_eq] at hu
                rw [Finset.mem_singleton.mp hu]; exact hN' (by omega)
              · rw [ite_eq_right hu_eq] at hu
                by_cases hu_lt : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                    v.val / (4 * Φ.size + 1) / 2 < k.val
                · rw [ite_eq_left hu_lt] at hu
                  have hc_pos : 1 ≤ v.val % (4 * Φ.size + 1) := by
                    unfold pColSrc at hcs; dsimp only at hcs
                    by_cases hc4 : v.val % (4 * Φ.size + 1) < 4 * Φ.size
                    · rw [dite_eq_left hc4] at hcs
                      by_cases h1 : v.val % (4 * Φ.size + 1) % 4 = 1
                      · omega
                      · by_cases h3 : v.val % (4 * Φ.size + 1) % 4 = 3
                        · omega
                        · rw [ite_eq_right h1, ite_eq_right h3] at hcs; cases hcs
                    · rw [dite_eq_right hc4] at hcs; cases hcs
                  rcases Finset.mem_insert.mp hu with rfl | hu2
                  · exact hN' (by omega)
                  · rw [Finset.mem_singleton.mp hu2]; exact hNW (by omega) hc_pos
                · rw [ite_eq_right hu_lt] at hu; exact absurd hu (Finset.notMem_empty _)
          · have hcd : (pCell Φ v).2.1 = ∅ := by
              unfold pCell; dsimp only
              rw [dite_eq_right hmain, dite_eq_right hbr, dite_eq_right hland,
                dite_eq_right hhor, dite_eq_right hodd]
            rw [hcd] at hu; exact absurd hu (Finset.notMem_empty _)

private lemma pCell_card_le2 (Φ : ArithCircuit F ι) :
    ∀ v : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)), (pCell Φ v).2.1.card ≤ 2 := by
  classical
  intro v
  unfold pCell; dsimp only
  by_cases h1 : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
      v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3
  · rw [dite_eq_left h1]
    cases pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2,
      h1.2.1⟩ <;> cases pChild2 Φ ⟨v.val / (4 * Φ.size + 1) / 2, h1.2.1⟩ <;>
      simp [Finset.card_le_two]
  · rw [dite_eq_right h1]
    by_cases h2 : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
        v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2
    · rw [dite_eq_left h2]; cases pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, h2.2.1⟩ <;> simp
    · rw [dite_eq_right h2]
      by_cases h3 : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1
      · rw [dite_eq_left h3]; cases pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, h3.2.1⟩ <;> simp
      · rw [dite_eq_right h3]
        by_cases h4 : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            4 * (v.val / (4 * Φ.size + 1) / 2) + 3 < v.val % (4 * Φ.size + 1)
        · rw [dite_eq_left h4]
          cases pColSrc Φ (v.val % (4 * Φ.size + 1)) with
          | none =>
            cases pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
            | none => simp
            | some p =>
              rcases p with ⟨k', u'⟩; dsimp only
              by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                  v.val / (4 * Φ.size + 1) / 2 < k'.val
              · rw [dite_eq_left hu']; exact Finset.card_le_two
              · rw [dite_eq_right hu']; simp
          | some p =>
            rcases p with ⟨k, u0⟩; dsimp only
            by_cases hu0 : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                v.val / (4 * Φ.size + 1) / 2 < k.val
            · rw [dite_eq_left hu0]; exact Finset.card_le_two
            · rw [dite_eq_right hu0]
              cases pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
              | none => simp
              | some p' =>
                rcases p' with ⟨k', u'⟩; dsimp only
                by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                    v.val / (4 * Φ.size + 1) / 2 < k'.val
                · rw [dite_eq_left hu']; exact Finset.card_le_two
                · rw [dite_eq_right hu']; simp
        · rw [dite_eq_right h4]
          by_cases h5 : v.val / (4 * Φ.size + 1) % 2 = 1 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size
          · rw [dite_eq_left h5]
            cases pColSrc Φ (v.val % (4 * Φ.size + 1)) with
            | none => simp
            | some p =>
              rcases p with ⟨k, u0⟩; dsimp only
              by_cases ha : u0.val = v.val / (4 * Φ.size + 1) / 2
              · rw [dite_eq_left ha]; simp
              · rw [dite_eq_right ha]
                by_cases hb : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                    v.val / (4 * Φ.size + 1) / 2 < k.val
                · rw [dite_eq_left hb]; exact Finset.card_le_two
                · rw [dite_eq_right hb]; simp
          · rw [dite_eq_right h5]; simp

private noncomputable abbrev pCircuit (Φ : ArithCircuit F ι) : ArithCircuit F ι where
  size := (2 * Φ.size + 1) * (4 * Φ.size + 1)
  gate := fun v => (pCell Φ v).1
  inEdges := fun v => (pCell Φ v).2.1
  wireWeight := fun u v => (pCell Φ v).2.2 u
  acyclic := fun v u hu => pStep_lt Φ u v (pCell_step Φ v u hu)
  input_inEdges_empty := fun v hv => by
        unfold pCell at hv ⊢; dsimp only at hv ⊢
        by_cases hmain : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3
        · rw [dite_eq_left hmain] at hv ⊢
          have hemp : Φ.inEdges ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ = ∅ := by
            apply Φ.input_inEdges_empty
            cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ <;>
              cases h2 : pChild2 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ <;>
              simpa [h1, h2] using hv
          have hk0 : pKids Φ ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩ = [] := by
            dsimp only [pKids]; rw [hemp]; simp
          simp [pChild1, pChild2, hk0]
        · rw [dite_eq_right hmain] at hv ⊢
          by_cases hbr : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
              v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2
          · rw [dite_eq_left hbr] at hv ⊢
            cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hbr.2.1⟩ with
            | none => simp
            | some _ => rw [h1] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · rw [dite_eq_right hbr] at hv ⊢
            by_cases hland : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
                v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
                v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1
            · rw [dite_eq_left hland] at hv ⊢
              cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hland.2.1⟩ with
              | none => simp
              | some _ => rw [h1] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · rw [dite_eq_right hland] at hv ⊢
              by_cases hhor : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
                  v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
                  4 * (v.val / (4 * Φ.size + 1) / 2) + 3 < v.val % (4 * Φ.size + 1)
              · rw [dite_eq_left hhor] at hv ⊢
                cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
                | none =>
                  rw [hcs] at hv
                  cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
                  | none => rw [hcs1] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                  | some p =>
                    rcases p with ⟨k', u'⟩; rw [hcs1] at hv; dsimp only at hv
                    by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                        v.val / (4 * Φ.size + 1) / 2 < k'.val
                    · rw [dite_eq_left hu'] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                    · rw [dite_eq_right hu'] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                | some p =>
                  rcases p with ⟨k, u0⟩; rw [hcs] at hv; dsimp only at hv
                  by_cases hu0 : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                      v.val / (4 * Φ.size + 1) / 2 < k.val
                  · rw [dite_eq_left hu0] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                  · rw [dite_eq_right hu0] at hv
                    cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
                    | none => rw [hcs1] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                    | some p' =>
                      rcases p' with ⟨k', u'⟩; rw [hcs1] at hv; dsimp only at hv
                      by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                          v.val / (4 * Φ.size + 1) / 2 < k'.val
                      · rw [dite_eq_left hu'] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                      · rw [dite_eq_right hu'] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
              · rw [dite_eq_right hhor] at hv ⊢
                by_cases hodd : v.val / (4 * Φ.size + 1) % 2 = 1 ∧
                    v.val / (4 * Φ.size + 1) / 2 < Φ.size
                · rw [dite_eq_left hodd] at hv ⊢
                  cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
                  | none => simp
                  | some p =>
                    rcases p with ⟨k, u0⟩; rw [hcs] at hv; dsimp only at hv ⊢
                    by_cases ha : u0.val = v.val / (4 * Φ.size + 1) / 2
                    · rw [dite_eq_left ha] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                    · rw [dite_eq_right ha] at hv ⊢
                      by_cases hb : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                          v.val / (4 * Φ.size + 1) / 2 < k.val
                      · rw [dite_eq_left hb] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                      · rw [dite_eq_right hb]
                · rw [dite_eq_right hodd]


private def pEmb (Φ : ArithCircuit F ι) :
    Fin Φ.size ↪ Fin (pCircuit Φ).size :=
  { toFun := fun k => pIdx Φ.size (2 * k.val) (4 * k.val + 3) (by omega) (by omega)
    inj' := fun k₁ k₂ h => by
      have hdiv := congrArg (fun x : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)) =>
        x.val / (4 * Φ.size + 1)) h
      dsimp only at hdiv
      rw [pIdx_div, pIdx_div] at hdiv
      exact Fin.ext (by omega) }

private lemma pCircuit_isPlanar (Φ : ArithCircuit F ι) : (pCircuit Φ).IsPlanar := by
  rw [(pCircuit Φ).isPlanar_iff]
  refine isPlanarGraph_mono (G := triGrid (2 * Φ.size + 1) (4 * Φ.size + 1)) ?_
    (isPlanarGraph_triGrid (2 * Φ.size + 1) (4 * Φ.size + 1))
  intro a b hab
  rw [(pCircuit Φ).underlyingGraph_adj_iff] at hab
  rw [triGrid_adj_iff]
  rcases hab with h1 | h2
  · exact Or.inl (pCell_step Φ b a h1)
  · exact Or.inr (pCell_step Φ a b h2)

private lemma pCircuit_isReadOnce (Φ : ArithCircuit F ι) :
    Φ.IsReadOnce → (pCircuit Φ).IsReadOnce := by
  let Φ' := pCircuit Φ
  let emb := pEmb Φ
  rw [Φ.isReadOnce_iff, Φ'.isReadOnce_iff]
  intro hro x v₁ v₂ h1 h2
  have honly_main : ∀ v : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)), Φ'.gate v = .var x →
      ∃ k : Fin Φ.size, v = emb k ∧ Φ.gate k = .var x := by
    intro v hv
    change (pCell Φ v).1 = .var x at hv
    unfold pCell at hv; dsimp only at hv
    by_cases hmain : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
        v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3
    · rw [dite_eq_left hmain] at hv
      let k : Fin Φ.size := ⟨v.val / (4 * Φ.size + 1) / 2, hmain.2.1⟩
      have hgk : Φ.gate k = .var x := by
        cases hc1 : pChild1 Φ k <;> cases hc2 : pChild2 Φ k <;> simpa [k, hc1, hc2] using hv
      refine ⟨k, Fin.ext ?_, hgk⟩
      change v.val = (2 * k.val) * (4 * Φ.size + 1) + (4 * k.val + 3)
      have hdm := Nat.div_add_mod v.val (4 * Φ.size + 1)
      have h2 : 2 * k.val = v.val / (4 * Φ.size + 1) := by dsimp [k]; omega
      have h3 : 4 * k.val + 3 = v.val % (4 * Φ.size + 1) := hmain.2.2.symm
      rw [h2, h3, Nat.mul_comm (v.val / (4 * Φ.size + 1)), hdm]
    · rw [dite_eq_right hmain] at hv
      by_cases hbr : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2
      · rw [dite_eq_left hbr] at hv
        cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hbr.2.1⟩ <;>
          (rw [h1] at hv; cases hv)
      · rw [dite_eq_right hbr] at hv
        by_cases hland : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
            v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1
        · rw [dite_eq_left hland] at hv
          cases h1 : pChild1 Φ ⟨v.val / (4 * Φ.size + 1) / 2, hland.2.1⟩ <;>
            (rw [h1] at hv; cases hv)
        · rw [dite_eq_right hland] at hv
          by_cases hhor : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
              v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
              4 * (v.val / (4 * Φ.size + 1) / 2) + 3 < v.val % (4 * Φ.size + 1)
          · rw [dite_eq_left hhor] at hv
            cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
            | none =>
              rw [hcs] at hv
              cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
              | none => rw [hcs1] at hv; cases hv
              | some p =>
                rcases p with ⟨k', u'⟩; rw [hcs1] at hv; dsimp only at hv
                by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                    v.val / (4 * Φ.size + 1) / 2 < k'.val
                · rw [dite_eq_left hu'] at hv; cases hv
                · rw [dite_eq_right hu'] at hv; cases hv
            | some p =>
              rcases p with ⟨k, u0⟩; rw [hcs] at hv; dsimp only at hv
              by_cases hu0 : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                  v.val / (4 * Φ.size + 1) / 2 < k.val
              · rw [dite_eq_left hu0] at hv; cases hv
              · rw [dite_eq_right hu0] at hv
                cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
                | none => rw [hcs1] at hv; cases hv
                | some p' =>
                  rcases p' with ⟨k', u'⟩; rw [hcs1] at hv; dsimp only at hv
                  by_cases hu' : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                      v.val / (4 * Φ.size + 1) / 2 < k'.val
                  · rw [dite_eq_left hu'] at hv; cases hv
                  · rw [dite_eq_right hu'] at hv; cases hv
          · rw [dite_eq_right hhor] at hv
            by_cases hodd : v.val / (4 * Φ.size + 1) % 2 = 1 ∧
                v.val / (4 * Φ.size + 1) / 2 < Φ.size
            · rw [dite_eq_left hodd] at hv
              cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
              | none => rw [hcs] at hv; cases hv
              | some p =>
                rcases p with ⟨k, u0⟩; rw [hcs] at hv; dsimp only at hv
                by_cases ha : u0.val = v.val / (4 * Φ.size + 1) / 2
                · rw [dite_eq_left ha] at hv; cases hv
                · rw [dite_eq_right ha] at hv
                  by_cases hb : u0.val < v.val / (4 * Φ.size + 1) / 2 ∧
                      v.val / (4 * Φ.size + 1) / 2 < k.val
                  · rw [dite_eq_left hb] at hv; cases hv
                  · rw [dite_eq_right hb] at hv; cases hv
            · rw [dite_eq_right hodd] at hv; dsimp only at hv; cases hv
  obtain ⟨k₁, rfl, hk₁⟩ := honly_main v₁ h1
  obtain ⟨k₂, rfl, hk₂⟩ := honly_main v₂ h2
  exact congrArg emb (hro x k₁ k₂ hk₁ hk₂)

private lemma pCircuit_eval (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo) :
    ∀ m : ℕ, ∀ v : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)), v.val < m →
      let r := v.val / (4 * Φ.size + 1); let c := v.val % (4 * Φ.size + 1)
      (∀ (i : Fin Φ.size), r = 2 * i.val → 4 * i.val + 3 ≤ c →
        match pColSrc Φ c with
        | some (k, u) =>
          if u.val < i.val ∧ i.val < k.val then
            (pCircuit Φ).gatePoly v = Φ.gatePoly i + Φ.gatePoly u
          else (pCircuit Φ).gatePoly v = Φ.gatePoly i
        | none => (pCircuit Φ).gatePoly v = Φ.gatePoly i) ∧
      (∀ (i k u : Fin Φ.size), r = 2 * i.val + 1 → pColSrc Φ c = some (k, u) →
        u.val ≤ i.val → i.val < k.val → (pCircuit Φ).gatePoly v = Φ.gatePoly u) ∧
      (∀ (k u₁ : Fin Φ.size), r = 2 * k.val → (c = 4 * k.val + 1 ∨ c = 4 * k.val + 2) →
        pChild1 Φ k = some u₁ → (pCircuit Φ).gatePoly v = Φ.gatePoly u₁) := by
  classical
  let Φ' := pCircuit Φ
  have hN_pos : 0 < 4 * Φ.size + 1 := by omega
  have hdiv_lt := pDiv_lt Φ
  have hstep_lt := pStep_lt Φ
  have hchild1_lt := pChild1_lt Φ
  have hchild2_lt := pChild2_lt Φ
  have hchild_ne := pChild_ne Φ
  have hinEdges_eq := pInEdges_eq Φ hfi
  have hcolSrc_odd := pColSrc_odd Φ
  have hcolSrc_even := pColSrc_even Φ
  change ∀ m v, v.val < m →
      let r := v.val / (4 * Φ.size + 1); let c := v.val % (4 * Φ.size + 1)
      (∀ (i : Fin Φ.size), r = 2 * i.val → 4 * i.val + 3 ≤ c →
        match pColSrc Φ c with
        | some (k, u) =>
          if u.val < i.val ∧ i.val < k.val then Φ'.gatePoly v = Φ.gatePoly i + Φ.gatePoly u
          else Φ'.gatePoly v = Φ.gatePoly i
        | none => Φ'.gatePoly v = Φ.gatePoly i) ∧
      (∀ (i k u : Fin Φ.size), r = 2 * i.val + 1 → pColSrc Φ c = some (k, u) →
        u.val ≤ i.val → i.val < k.val → Φ'.gatePoly v = Φ.gatePoly u) ∧
      (∀ (k u₁ : Fin Φ.size), r = 2 * k.val → (c = 4 * k.val + 1 ∨ c = 4 * k.val + 2) →
        pChild1 Φ k = some u₁ → Φ'.gatePoly v = Φ.gatePoly u₁)
  intro m
  induction m with
  | zero => intro v hv; omega
  | succ m ih =>
    intro v hv
    have hlt_ih : ∀ w : Fin ((2 * Φ.size + 1) * (4 * Φ.size + 1)), w < v →
        (∀ (i : Fin Φ.size), w.val / (4 * Φ.size + 1) = 2 * i.val →
          4 * i.val + 3 ≤ w.val % (4 * Φ.size + 1) →
          match pColSrc Φ (w.val % (4 * Φ.size + 1)) with
          | some (k, u) =>
            if u.val < i.val ∧ i.val < k.val then
              Φ'.gatePoly w = Φ.gatePoly i + Φ.gatePoly u
            else Φ'.gatePoly w = Φ.gatePoly i
          | none => Φ'.gatePoly w = Φ.gatePoly i) ∧
        (∀ (i k u : Fin Φ.size), w.val / (4 * Φ.size + 1) = 2 * i.val + 1 →
          pColSrc Φ (w.val % (4 * Φ.size + 1)) = some (k, u) →
          u.val ≤ i.val → i.val < k.val → Φ'.gatePoly w = Φ.gatePoly u) ∧
        (∀ (k u₁ : Fin Φ.size), w.val / (4 * Φ.size + 1) = 2 * k.val →
          (w.val % (4 * Φ.size + 1) = 4 * k.val + 1 ∨ w.val % (4 * Φ.size + 1) = 4 * k.val + 2) →
          pChild1 Φ k = some u₁ → Φ'.gatePoly w = Φ.gatePoly u₁) :=
      fun w hw => ih w (by omega)
    have hr_lt : v.val / (4 * Φ.size + 1) < (2 * Φ.size + 1) := hdiv_lt v
    have hc_lt : v.val % (4 * Φ.size + 1) < (4 * Φ.size + 1) := Nat.mod_lt v.val hN_pos
    have hW_lt : ∀ (hc1 : 1 ≤ v.val % (4 * Φ.size + 1)),
        pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
          1) - 1) hr_lt (by omega) < v := fun hc1 =>
      hstep_lt _ _ ((triGridStep_iff (2 * Φ.size + 1) (4 * Φ.size + 1) _ _).mpr
        ⟨hN_pos, by rw [pIdx_div, pIdx_mod]; left; omega⟩)
    have hN_lt : ∀ (hr1 : 1 ≤ v.val / (4 * Φ.size + 1)),
        pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
          1)) (by omega) hc_lt < v := fun hr1 =>
      hstep_lt _ _ ((triGridStep_iff (2 * Φ.size + 1) (4 * Φ.size + 1) _ _).mpr
        ⟨hN_pos, by rw [pIdx_div, pIdx_mod]; right; left; omega⟩)
    have hNW_lt : ∀ (hr1 : 1 ≤ v.val / (4 * Φ.size + 1)) (hc1 : 1 ≤ v.val % (4 * Φ.size + 1)),
        pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
          1) - 1) (by omega) (by omega) < v := fun hr1 hc1 =>
      hstep_lt _ _ ((triGridStep_iff (2 * Φ.size + 1) (4 * Φ.size + 1) _ _).mpr
        ⟨hN_pos, by rw [pIdx_div, pIdx_mod]; right; right; omega⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro i hri hci
      by_cases hceq : v.val % (4 * Φ.size + 1) = 4 * i.val + 3
      · have hnot_cross : match pColSrc Φ (v.val % (4 * Φ.size + 1)) with
            | some (k, u) => ¬ (u.val < i.val ∧ i.val < k.val)
            | none => True := by
          cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
          | none => trivial
          | some ku =>
            rcases ku with ⟨k, u⟩
            have ⟨_, _, hk_eq, _⟩ := hcolSrc_odd _ k u hcs
            rcases hk_eq with h | h <;> omega
        have hgoal_eq : Φ'.gatePoly v = Φ.gatePoly i := by
          have hmain_cond : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
            v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
              v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3 :=
                ⟨by omega, by omega, by omega⟩
          have hi_eq : (⟨v.val / (4 * Φ.size + 1) / 2, hmain_cond.2.1⟩ : Fin Φ.size) = i :=
            Fin.ext (by dsimp; omega)
          have hgate_v : Φ'.gate v = Φ.gate i := by
            change (pCell Φ v).1 = Φ.gate i
            unfold pCell; dsimp only
            rw [dite_eq_left hmain_cond, hi_eq]
            cases pChild1 Φ i <;> cases pChild2 Φ i <;> rfl
          have hp1_val : ∀ u₁, pChild1 Φ i = some u₁ →
              Φ'.gatePoly (pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                1) - 1) hr_lt (by omega)) =
                Φ.gatePoly u₁ := by
            intro u₁ hu₁
            exact (hlt_ih _ (hW_lt (by omega))).2.2 i u₁
              (by rw [pIdx_div, hri]) (Or.inr (by rw [pIdx_mod]; omega)) hu₁
          have hp2_val : ∀ u₂, pChild2 Φ i = some u₂ →
              Φ'.gatePoly (pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                1)) (by omega) hc_lt) =
                Φ.gatePoly u₂ := by
            intro u₂ hu₂
            have hlt2 : u₂ < i := hchild2_lt i u₂ hu₂
            have hcs2 : pColSrc Φ (v.val % (4 * Φ.size + 1)) = some (i, u₂) := by
              unfold pColSrc; dsimp only
              rw [dite_eq_left (by omega : v.val % (4 * Φ.size + 1) < 4 * Φ.size)]
              have hk_eq : (⟨v.val % (4 * Φ.size + 1) / 4, by omega⟩ : Fin Φ.size) = i :=
                Fin.ext (by dsimp; omega)
              rw [ite_eq_right (by omega), ite_eq_left (by omega), hk_eq, hu₂]; rfl
            let iPrev : Fin Φ.size := ⟨i.val - 1, by omega⟩
            exact (hlt_ih _ (hN_lt (by omega))).2.1 iPrev i u₂
              (by rw [pIdx_div]; dsimp [iPrev]; omega)
              (by rw [pIdx_mod]; exact hcs2)
              (by dsimp [iPrev]; omega) (by dsimp [iPrev]; omega)
          rcases hgi : Φ.gate i with varx | c0 | _ | _
          · rw [ArithCircuit.gatePoly_var Φ hgi, ArithCircuit.gatePoly_var Φ' (hgate_v.trans hgi)]
          · rw [ArithCircuit.gatePoly_const Φ hgi,
              ArithCircuit.gatePoly_const Φ' (hgate_v.trans hgi)]
          · rw [ArithCircuit.gatePoly_add Φ hgi, ArithCircuit.gatePoly_add Φ' (hgate_v.trans hgi),
              hinEdges_eq i]
            change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
            unfold pCell; dsimp only
            rw [dite_eq_left hmain_cond, hi_eq]
            cases hc1 : pChild1 Φ i with
            | none =>
              cases hc2 : pChild2 Φ i with
              | none => simp
              | some u₂ =>
                simp only [Finset.sum_singleton, ↓reduceIte]
                rw [hp2_val u₂ hc2]
            | some u₁ =>
              cases hc2 : pChild2 Φ i with
              | none =>
                simp only [Finset.sum_singleton, ↓reduceIte]
                rw [hp1_val u₁ hc1]
              | some u₂ =>
                have hpne : pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                  1) - 1) hr_lt (by omega) ≠
                    pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                      1)) (by omega) hc_lt := by
                  intro h; have h1 :=
                    congrArg (fun x : Fin ((2 * Φ.size + 1) * (4 * Φ.size +
                    1)) => x.val / (4 * Φ.size + 1)) h
                  rw [pIdx_div, pIdx_div] at h1
                  have := hchild2_lt i u₂ hc2; omega
                rw [Finset.sum_pair hpne, Finset.sum_pair (hchild_ne i u₁ u₂ hc1 hc2)]
                simp only [↓reduceIte, hpne.symm, hp1_val u₁ hc1, hp2_val u₂ hc2]
          · rw [ArithCircuit.gatePoly_mul Φ hgi, ArithCircuit.gatePoly_mul Φ' (hgate_v.trans hgi),
              hinEdges_eq i]
            change ∏ a ∈ (pCell Φ v).2.1, (C ((pCell Φ v).2.2 a) * Φ'.gatePoly a) = _
            unfold pCell; dsimp only
            rw [dite_eq_left hmain_cond, hi_eq]
            cases hc1 : pChild1 Φ i with
            | none =>
              cases hc2 : pChild2 Φ i with
              | none => simp
              | some u₂ =>
                simp only [Finset.prod_singleton, ↓reduceIte]
                rw [hp2_val u₂ hc2]
            | some u₁ =>
              cases hc2 : pChild2 Φ i with
              | none =>
                simp only [Finset.prod_singleton, ↓reduceIte]
                rw [hp1_val u₁ hc1]
              | some u₂ =>
                have hpne : pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                  1) - 1) hr_lt (by omega) ≠
                    pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                      1)) (by omega) hc_lt := by
                  intro h; have h1 :=
                    congrArg (fun x : Fin ((2 * Φ.size + 1) * (4 * Φ.size +
                    1)) => x.val / (4 * Φ.size + 1)) h
                  rw [pIdx_div, pIdx_div] at h1
                  have := hchild2_lt i u₂ hc2; omega
                rw [Finset.prod_pair hpne, Finset.prod_pair (hchild_ne i u₁ u₂ hc1 hc2)]
                simp only [↓reduceIte, hpne.symm, hp1_val u₁ hc1, hp2_val u₂ hc2]
        cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
        | none => exact hgoal_eq
        | some ku =>
          rcases ku with ⟨k, u⟩
          rw [hcs] at hnot_cross
          dsimp only at hnot_cross ⊢
          rw [ite_eq_right hnot_cross]
          exact hgoal_eq
      · have hcgt : 4 * i.val + 3 < v.val % (4 * Φ.size + 1) := by omega
        have hhor_cond : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
          v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            4 * (v.val / (4 * Φ.size + 1) / 2) + 3 < v.val % (4 * Φ.size + 1) :=
              ⟨by omega, by omega, by omega⟩
        have hn1 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3) := by omega
        have hn2 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2) := by omega
        have hn3 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1) := by omega
        have hi_eq : (⟨v.val / (4 * Φ.size + 1) / 2, hhor_cond.2.1⟩ : Fin Φ.size) = i :=
          Fin.ext (by dsimp; omega)
        have hW_plain : (match pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
            | some (k', u') => ¬ (u'.val < i.val ∧ i.val < k'.val)
            | none => True) →
            Φ'.gatePoly (pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
              1) - 1) hr_lt (by omega)) = Φ.gatePoly i := by
          intro hnc
          have hw := (hlt_ih _ (hW_lt (by omega))).1 i (by rw [pIdx_div, hri])
            (by rw [pIdx_mod]; omega)
          rw [pIdx_mod] at hw
          cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
          | none => simpa [hcs1] using hw
          | some p' =>
            rcases p' with ⟨k', u'⟩
            rw [hcs1] at hw hnc
            dsimp only at hw hnc
            rwa [ite_eq_right hnc] at hw
        cases hcs : pColSrc Φ (v.val % (4 * Φ.size + 1)) with
        | some ku =>
          rcases ku with ⟨k, u⟩
          have ⟨hcodd, _, _, _⟩ := hcolSrc_odd _ k u hcs
          have hcs_prev : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) = none :=
            hcolSrc_even _ (by omega)
          dsimp only
          by_cases hu : u.val < i.val ∧ i.val < k.val
          · rw [ite_eq_left hu]
            have hu_v : u.val < v.val / (4 * Φ.size + 1) / 2 ∧
                v.val / (4 * Φ.size + 1) / 2 < k.val := by omega
            have hgv : Φ'.gate v = .add := by
              change (pCell Φ v).1 = .add
              unfold pCell; dsimp only
              rw [dite_eq_right hn1, dite_eq_right hn2,
                dite_eq_right hn3, dite_eq_left hhor_cond, hcs]; dsimp only
              rw [dite_eq_left hu_v]
            rw [ArithCircuit.gatePoly_add Φ' hgv]
            change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
            unfold pCell; dsimp only
            rw [dite_eq_right hn1, dite_eq_right hn2,
              dite_eq_right hn3, dite_eq_left hhor_cond, hcs]; dsimp only
            rw [dite_eq_left hu_v]
            have hpne : pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
              1) - 1) hr_lt (by omega) ≠
                pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                  1)) (by omega) hc_lt := by
              intro h; have h1 :=
                congrArg (fun x : Fin ((2 * Φ.size + 1) * (4 * Φ.size +
                1)) => x.val / (4 * Φ.size + 1)) h
              rw [pIdx_div, pIdx_div] at h1; omega
            rw [Finset.sum_pair hpne]
            have hW_eq := hW_plain (by rw [hcs_prev]; trivial)
            let iPrev : Fin Φ.size := ⟨i.val - 1, by omega⟩
            have hN_eq : Φ'.gatePoly (pIdx Φ.size (v.val / (4 * Φ.size +
              1) - 1) (v.val % (4 * Φ.size + 1)) (by omega) hc_lt) =
                Φ.gatePoly u :=
              (hlt_ih _ (hN_lt (by omega))).2.1 iPrev k u
                (by rw [pIdx_div]; dsimp [iPrev]; omega)
                (by rw [pIdx_mod]; exact hcs)
                (by dsimp [iPrev]; omega) (by dsimp [iPrev]; omega)
            simp only [true_or, or_true, ↓reduceIte, map_one, one_mul, hW_eq, hN_eq]
          · rw [ite_eq_right hu]
            have hnu_v : ¬ (u.val < v.val / (4 * Φ.size + 1) / 2 ∧
                v.val / (4 * Φ.size + 1) / 2 < k.val) := by omega
            have hgv : Φ'.gate v = .add := by
              change (pCell Φ v).1 = .add
              unfold pCell; dsimp only
              rw [dite_eq_right hn1, dite_eq_right hn2,
                dite_eq_right hn3, dite_eq_left hhor_cond, hcs]; dsimp only
              rw [dite_eq_right hnu_v, hcs_prev]
            rw [ArithCircuit.gatePoly_add Φ' hgv]
            change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
            unfold pCell; dsimp only
            rw [dite_eq_right hn1, dite_eq_right hn2,
              dite_eq_right hn3, dite_eq_left hhor_cond, hcs]; dsimp only
            rw [dite_eq_right hnu_v, hcs_prev]
            simp only [Finset.sum_singleton, ↓reduceIte, map_one, one_mul]
            exact hW_plain (by rw [hcs_prev]; trivial)
        | none =>
          cases hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1) - 1) with
          | none =>
            have hgv : Φ'.gate v = .add := by
              change (pCell Φ v).1 = .add
              unfold pCell; dsimp only
              rw [dite_eq_right hn1, dite_eq_right hn2,
                dite_eq_right hn3, dite_eq_left hhor_cond, hcs, hcs1]
            rw [ArithCircuit.gatePoly_add Φ' hgv]
            change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
            unfold pCell; dsimp only
            rw [dite_eq_right hn1, dite_eq_right hn2,
              dite_eq_right hn3, dite_eq_left hhor_cond, hcs, hcs1]
            simp only [Finset.sum_singleton, ↓reduceIte, map_one, one_mul]
            exact hW_plain (by rw [hcs1]; trivial)
          | some ku' =>
            rcases ku' with ⟨k', u'⟩
            by_cases hu' : u'.val < i.val ∧ i.val < k'.val
            · have hu'_v : u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                  v.val / (4 * Φ.size + 1) / 2 < k'.val := by omega
              have hgv : Φ'.gate v = .add := by
                change (pCell Φ v).1 = .add
                unfold pCell; dsimp only
                rw [dite_eq_right hn1, dite_eq_right hn2,
                  dite_eq_right hn3, dite_eq_left hhor_cond, hcs, hcs1]; dsimp only
                rw [dite_eq_left hu'_v]
              rw [ArithCircuit.gatePoly_add Φ' hgv]
              change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
              unfold pCell; dsimp only
              rw [dite_eq_right hn1, dite_eq_right hn2,
                dite_eq_right hn3, dite_eq_left hhor_cond, hcs, hcs1]; dsimp only
              rw [dite_eq_left hu'_v]
              have hpne : pIdx Φ.size (v.val / (4 * Φ.size + 1)) (v.val % (4 * Φ.size +
                1) - 1) hr_lt (by omega) ≠
                  pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                    1) - 1) (by omega) (by omega) := by
                intro h; have h1 :=
                  congrArg (fun x : Fin ((2 * Φ.size + 1) * (4 * Φ.size +
                  1)) => x.val / (4 * Φ.size + 1)) h
                rw [pIdx_div, pIdx_div] at h1; omega
              rw [Finset.sum_pair hpne]
              have hS_eq : Φ'.gatePoly (pIdx Φ.size (v.val / (4 * Φ.size +
                1)) (v.val % (4 * Φ.size + 1) - 1) hr_lt (by omega)) =
                  Φ.gatePoly i + Φ.gatePoly u' := by
                have hw := (hlt_ih _ (hW_lt (by omega))).1 i (by rw [pIdx_div, hri])
                  (by rw [pIdx_mod]; omega)
                rw [pIdx_mod, hcs1] at hw; dsimp only at hw; rw [ite_eq_left hu'] at hw
                exact hw
              let iPrev : Fin Φ.size := ⟨i.val - 1, by omega⟩
              have hV_eq : Φ'.gatePoly
                  (pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
                    1) - 1) (by omega) (by omega)) =
                  Φ.gatePoly u' :=
                (hlt_ih _ (hNW_lt (by omega) (by omega))).2.1 iPrev k' u'
                  (by rw [pIdx_div]; dsimp [iPrev]; omega)
                  (by rw [pIdx_mod]; exact hcs1)
                  (by dsimp [iPrev]; omega) (by dsimp [iPrev]; omega)
              simp only [↓reduceIte, hpne.symm, map_one, one_mul, map_neg, hS_eq, hV_eq]
              ring
            · have hnu'_v : ¬ (u'.val < v.val / (4 * Φ.size + 1) / 2 ∧
                  v.val / (4 * Φ.size + 1) / 2 < k'.val) := by omega
              have hgv : Φ'.gate v = .add := by
                change (pCell Φ v).1 = .add
                unfold pCell; dsimp only
                rw [dite_eq_right hn1, dite_eq_right hn2,
                  dite_eq_right hn3, dite_eq_left hhor_cond, hcs, hcs1]; dsimp only
                rw [dite_eq_right hnu'_v]
              rw [ArithCircuit.gatePoly_add Φ' hgv]
              change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
              unfold pCell; dsimp only
              rw [dite_eq_right hn1, dite_eq_right hn2,
                dite_eq_right hn3, dite_eq_left hhor_cond, hcs, hcs1]; dsimp only
              rw [dite_eq_right hnu'_v]
              simp only [Finset.sum_singleton, ↓reduceIte, map_one, one_mul]
              exact hW_plain (by rw [hcs1]; exact hu')
    · intro i k u hri hcs hui hik
      have ⟨hcodd, _, hk_eq, _⟩ := hcolSrc_odd _ k u hcs
      have hc_ge : 4 * u.val + 3 < v.val % (4 * Φ.size + 1) := by
        rcases hk_eq with h | h <;> omega
      have hc_ge_i : 4 * i.val + 3 < v.val % (4 * Φ.size + 1) := by
        rcases hk_eq with h | h <;> omega
      have hodd_cond : v.val / (4 * Φ.size + 1) % 2 = 1 ∧
        v.val / (4 * Φ.size + 1) / 2 < Φ.size := ⟨by omega, by omega⟩
      have hn1 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3) := by omega
      have hn2 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2) := by omega
      have hn3 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1) := by omega
      have hn4 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
          4 * (v.val / (4 * Φ.size + 1) / 2) + 3 < v.val % (4 * Φ.size + 1)) := by omega
      by_cases hueq : u.val = i.val
      · have hueq_v : u.val = v.val / (4 * Φ.size + 1) / 2 := by omega
        have hgv : Φ'.gate v = .add := by
          change (pCell Φ v).1 = .add
          unfold pCell; dsimp only
          rw [dite_eq_right hn1, dite_eq_right hn2,
            dite_eq_right hn3, dite_eq_right hn4, dite_eq_left hodd_cond, hcs]; dsimp only
          rw [dite_eq_left hueq_v]
        rw [ArithCircuit.gatePoly_add Φ' hgv]
        change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
        unfold pCell; dsimp only
        rw [dite_eq_right hn1, dite_eq_right hn2,
          dite_eq_right hn3, dite_eq_right hn4, dite_eq_left hodd_cond, hcs]; dsimp only
        rw [dite_eq_left hueq_v]
        simp only [Finset.sum_singleton, ↓reduceIte, map_one, one_mul]
        have hN_eq := (hlt_ih _ (hN_lt (by omega))).1 u (by rw [pIdx_div]; omega)
          (by rw [pIdx_mod]; omega)
        rw [pIdx_mod, hcs] at hN_eq; dsimp only at hN_eq
        rw [ite_eq_right (by omega)] at hN_eq
        exact hN_eq
      · have hnueq_v : u.val ≠ v.val / (4 * Φ.size + 1) / 2 := by omega
        have hult_v : u.val < v.val / (4 * Φ.size + 1) / 2 ∧
            v.val / (4 * Φ.size + 1) / 2 < k.val := ⟨by omega, by omega⟩
        have hgv : Φ'.gate v = .add := by
          change (pCell Φ v).1 = .add
          unfold pCell; dsimp only
          rw [dite_eq_right hn1, dite_eq_right hn2,
            dite_eq_right hn3, dite_eq_right hn4, dite_eq_left hodd_cond, hcs]; dsimp only
          rw [dite_eq_right hnueq_v, dite_eq_left hult_v]
        rw [ArithCircuit.gatePoly_add Φ' hgv]
        change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
        unfold pCell; dsimp only
        rw [dite_eq_right hn1, dite_eq_right hn2,
          dite_eq_right hn3, dite_eq_right hn4, dite_eq_left hodd_cond, hcs]; dsimp only
        rw [dite_eq_right hnueq_v, dite_eq_left hult_v]
        have hpne : pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
          1)) (by omega) hc_lt ≠
            pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
              1) - 1) (by omega) (by omega) := by
          intro h; have h1 :=
            congrArg (fun x : Fin ((2 * Φ.size + 1) * (4 * Φ.size +
            1)) => x.val % (4 * Φ.size + 1)) h
          rw [pIdx_mod, pIdx_mod] at h1; omega
        rw [Finset.sum_pair hpne]
        have hS_eq : Φ'.gatePoly (pIdx Φ.size (v.val / (4 * Φ.size +
          1) - 1) (v.val % (4 * Φ.size + 1)) (by omega) hc_lt) =
            Φ.gatePoly i + Φ.gatePoly u := by
          have h1 := (hlt_ih _ (hN_lt (by omega))).1 i (by rw [pIdx_div]; omega)
            (by rw [pIdx_mod]; omega)
          rw [pIdx_mod, hcs] at h1; dsimp only at h1
          rw [ite_eq_left (⟨by omega, hik⟩ : u.val < i.val ∧ i.val < k.val)] at h1
          exact h1
        have hH_eq : Φ'.gatePoly
            (pIdx Φ.size (v.val / (4 * Φ.size + 1) - 1) (v.val % (4 * Φ.size +
              1) - 1) (by omega) (by omega)) = Φ.gatePoly i := by
          have h1 := (hlt_ih _ (hNW_lt (by omega) (by omega))).1 i (by rw [pIdx_div]; omega)
            (by rw [pIdx_mod]; omega)
          rw [pIdx_mod, hcolSrc_even _ (by omega)] at h1
          exact h1
        simp only [↓reduceIte, hpne.symm, map_one, one_mul, map_neg, hS_eq, hH_eq]
        ring
    · -- (C) Landing `(2 * k, 4 * k + 1)` and bridge `(2 * k, 4 * k + 2)` for `pChild1 Φ k`.
      intro k u₁ hrk hck hu₁
      have hlt1 : u₁ < k := hchild1_lt k u₁ hu₁
      rcases hck with hc1 | hc2
      · have hland_cond : v.val / (4 * Φ.size + 1) % 2 = 0 ∧
        v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 1 :=
              ⟨by omega, by omega, by omega⟩
        have hn1 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3) := by omega
        have hn2 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2) := by omega
        have hk_eq : (⟨v.val / (4 * Φ.size + 1) / 2, hland_cond.2.1⟩ : Fin Φ.size) = k :=
          Fin.ext (by dsimp; omega)
        have hgv : Φ'.gate v = .add := by
          change (pCell Φ v).1 = .add
          unfold pCell; dsimp only
          rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hland_cond, hk_eq, hu₁]
        rw [ArithCircuit.gatePoly_add Φ' hgv]
        change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
        unfold pCell; dsimp only
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hland_cond, hk_eq, hu₁]
        simp only [Finset.sum_singleton, ↓reduceIte, map_one, one_mul]
        have hcs1 : pColSrc Φ (v.val % (4 * Φ.size + 1)) = some (k, u₁) := by
          unfold pColSrc; dsimp only
          rw [dite_eq_left (by omega : v.val % (4 * Φ.size + 1) < 4 * Φ.size)]
          have hk' : (⟨v.val % (4 * Φ.size + 1) / 4, by omega⟩ : Fin Φ.size) = k :=
            Fin.ext (by dsimp; omega)
          rw [ite_eq_left (by omega), hk', hu₁]; rfl
        let kPrev : Fin Φ.size := ⟨k.val - 1, by omega⟩
        exact (hlt_ih _ (hN_lt (by omega))).2.1 kPrev k u₁
          (by rw [pIdx_div]; dsimp [kPrev]; omega)
          (by rw [pIdx_mod]; exact hcs1)
          (by dsimp [kPrev]; omega) (by dsimp [kPrev]; omega)
      · have hbr_cond : v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 2 :=
              ⟨by omega, by omega, by omega⟩
        have hn1 : ¬ (v.val / (4 * Φ.size + 1) % 2 = 0 ∧ v.val / (4 * Φ.size + 1) / 2 < Φ.size ∧
            v.val % (4 * Φ.size + 1) = 4 * (v.val / (4 * Φ.size + 1) / 2) + 3) := by omega
        have hk_eq : (⟨v.val / (4 * Φ.size + 1) / 2, hbr_cond.2.1⟩ : Fin Φ.size) = k :=
          Fin.ext (by dsimp; omega)
        have hgv : Φ'.gate v = .add := by
          change (pCell Φ v).1 = .add
          unfold pCell; dsimp only
          rw [dite_eq_right hn1, dite_eq_left hbr_cond, hk_eq, hu₁]
        rw [ArithCircuit.gatePoly_add Φ' hgv]
        change ∑ a ∈ (pCell Φ v).2.1, C ((pCell Φ v).2.2 a) * Φ'.gatePoly a = _
        unfold pCell; dsimp only
        rw [dite_eq_right hn1, dite_eq_left hbr_cond, hk_eq, hu₁]
        simp only [Finset.sum_singleton, ↓reduceIte, map_one, one_mul]
        exact (hlt_ih _ (hW_lt (by omega))).2.2 k u₁
          (by rw [pIdx_div, hrk]) (Or.inl (by rw [pIdx_mod]; omega)) hu₁

/-- `Lemma lem:planarization` (`prelims.tex:85-92`): every fan-in-2 arithmetic circuit `Φ` of size
`s` can be planarized into a fan-in-2 planar arithmetic circuit `Φ'` of size
`(2 * s + 1) * (4 * s + 1)` (`≤ 25 * s²` for `s ≥ 1`), preserving `IsReadOnce` and every gate
polynomial (`Computes` / `ComputesTuple`). -/
theorem planarization_circuit (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo) :
    ∃ (Φ' : ArithCircuit F ι) (emb : Fin Φ.size ↪ Fin Φ'.size),
      Φ'.size = (2 * Φ.size + 1) * (4 * Φ.size + 1) ∧
      Φ'.IsFanInTwo ∧
      Φ'.IsPlanar ∧
      (Φ.IsReadOnce → Φ'.IsReadOnce) ∧
      (∀ v : Fin Φ.size, Φ'.gatePoly (emb v) = Φ.gatePoly v) := by
  let Φ' := pCircuit Φ
  let emb := pEmb Φ
  have hcard_le2 := pCell_card_le2 Φ
  have hΦ'_planar := pCircuit_isPlanar Φ
  have hΦ'_ro := pCircuit_isReadOnce Φ
  have hinv := pCircuit_eval Φ hfi
  have hcolSrc_odd := pColSrc_odd Φ
  refine ⟨Φ', emb, rfl, (Φ'.isFanInTwo_iff).mpr hcard_le2, hΦ'_planar, hΦ'_ro, fun v => ?_⟩
  have hemb_eq : emb v = pIdx Φ.size (2 * v.val) (4 * v.val + 3) (by omega) (by omega) := rfl
  have h := (hinv ((2 * Φ.size + 1) * (4 * Φ.size + 1)) (emb v) (emb v).isLt).1 v
    (by rw [hemb_eq, pIdx_div]) (by rw [hemb_eq, pIdx_mod])
  rw [hemb_eq, pIdx_mod] at h
  cases hcs : pColSrc Φ (4 * v.val + 3) with
  | none =>
    rw [hcs] at h
    exact hemb_eq ▸ h
  | some ku =>
    rcases ku with ⟨k, u⟩
    have ⟨_, _, hk_eq, _⟩ := hcolSrc_odd _ k u hcs
    have hnot : ¬ (u.val < v.val ∧ v.val < k.val) := by rcases hk_eq with h' | h' <;> omega
    rw [hcs] at h; dsimp only at h; rw [ite_eq_right hnot] at h
    exact hemb_eq ▸ h

/-- Single-output corollary of `planarization_circuit` matching `Lemma lem:planarization`
(`prelims.tex:85-92`): `C_p(f) ≤ 25 * C(f)²` for every nonzero circuit size (and
`readOncePlanarCircuitSize` for read-once circuits). -/
theorem lemma_planarization (Φ : ArithCircuit F ι) (hfi : Φ.IsFanInTwo)
    {f : MvPolynomial ι F} (hcomp : Φ.Computes f) :
    ∃ Φ' : ArithCircuit F ι,
      Φ'.size = (2 * Φ.size + 1) * (4 * Φ.size + 1) ∧
      Φ'.IsFanInTwo ∧ Φ'.IsPlanar ∧ (Φ.IsReadOnce → Φ'.IsReadOnce) ∧ Φ'.Computes f := by
  obtain ⟨Φ', emb, hsz, hfi', hP', hro', hpoly'⟩ := planarization_circuit Φ hfi
  obtain ⟨o, ho⟩ := (Φ.computes_iff f).mp hcomp
  exact ⟨Φ', hsz, hfi', hP', hro', (Φ'.computes_iff f).mpr ⟨emb o, (hpoly' o).trans ho⟩⟩

end Planarization

end Papers.arxiv_2509_11322
