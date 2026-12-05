module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumud Singh Porte, RB Sandeep, Kamal
   Santra, "Improved upper bounds on color reversal by local inversions", arXiv:2510.00149
   (v1), https://arxiv.org/abs/2510.00149v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2510_00149.OddTree

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Polynomial-Time Algorithm for Perfect Forests

This module formalizes under standard Lean axioms the deterministic polynomial-time algorithm
and correctness proof (`Computability.ComputableInPolyTime`) for computing a perfect forest of a
finite connected graph of even order via boolean matrix-squaring reachability, edge-minimal path
extraction, and parity-preserving walk toggling.

## Main declarations

- `Papers.arxiv_2510_00149.exists_computableInPolyTime_perfectForest`,
  `Papers.arxiv_2510_00149.exists_computableInPolyTime_perfectForest_graph`: polynomial-time
  computability of a perfect forest on `SimpleGraph.FinGraph` under `SimpleGraph.encodeFinGraph`.

## Source correspondence

- `\label{perfect_forest_theo}` (polynomial-time constructibility):
  `exists_computableInPolyTime_perfectForest`, `exists_computableInPolyTime_perfectForest_graph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00149

open SimpleGraph Computability

/-! ### Array-machine polynomial-time combinators and minimum-index search -/

section PolyTimeCombinators

private lemma p_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma p_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma p_const {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ)
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma p_getD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD

private lemma p_set {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {i : α → ℕ} {b : α → Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).set (i x) (b x)) :=
  ((hf.prodMk hi).prodMk hb).comp computableInPolyTime_list_set

private lemma p_replicate {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma p_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma p_mod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma p_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma iterUnary_length_eq {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (len : α → ℕ) (h0 : ∀ x, (init x).length = len x)
    (hs : ∀ q, q.2.length = len q.1.1 → (step q).length = len q.1.1) (x : α) (t : ℕ) :
    (iterUnary step init x t).length = len x := by
  induction t with
  | zero => rw [iterUnary_zero]; exact h0 x
  | succ _ ih => rw [iterUnary_succ]; exact hs _ ih

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private def findFirst {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α) : ℕ :=
  ((List.range (bound x)).filter fun j ↦ (List.range (j + 1)).all fun i ↦ !P (x, i)).length

private lemma findFirst_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (findFirst bound P) :=
  hbound.count_lt ((p_snd.comp computableInPolyTime_succ_unary).forall_lt
    (((p_fst.comp p_fst).prodMk p_snd).comp hP.not))

private lemma findFirst_eq_bound_of_forall_false {α : Type} (bound : α → ℕ)
    (P : α × ℕ → Bool) (x : α) (h : ∀ i < bound x, P (x, i) = false) :
    findFirst bound P x = bound x := by
  dsimp only [findFirst]; rw [List.filter_eq_self.mpr, List.length_range]
  intro j hj; simp only [List.mem_range] at hj
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']; exact fun i hi ↦ h i (by omega)

private lemma findFirst_spec_of_exists {α : Type} (bound : α → ℕ)
    (P : α × ℕ → Bool) (x : α) (h : ∃ i < bound x, P (x, i) = true) :
    let k := findFirst bound P x
    k < bound x ∧ P (x, k) = true ∧ ∀ j < k, P (x, j) = false := by
  classical
  let k₀ := Nat.find h; have hk₀ := Nat.find_spec h
  have hmin : ∀ j < k₀, P (x, j) = false := fun j hj ↦ by
    cases hP : P (x, j)
    · rfl
    · exact False.elim (Nat.find_min h hj ⟨by omega, hP⟩)
  have hfilt : (fun j ↦ (List.range (j + 1)).all fun i ↦ !P (x, i)) =
      (fun j ↦ decide (j < k₀)) := funext fun j ↦ by
    by_cases hjk : j < k₀
    · simp only [hjk, decide_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      exact fun i hi ↦ hmin i (by omega)
    · simp only [hjk, decide_false, Bool.eq_false_iff, ne_eq, List.all_eq_true,
        List.mem_range, Bool.not_eq_true', not_forall, not_not]; exact ⟨k₀, by omega, hk₀.2⟩
  have heq : findFirst bound P x = k₀ := by
    dsimp only [findFirst]; rw [hfilt, count_range_lt_eq (bound x) k₀ hk₀.1.le]
  simpa [heq] using ⟨hk₀.1, hk₀.2, hmin⟩

private lemma findFirst_lt_true {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α)
    (hlt : findFirst bound P x < bound x) : P (x, findFirst bound P x) = true := by
  by_contra hf
  have hex : ∃ i < bound x, P (x, i) = true := by
    by_contra hno; push Not at hno
    have := findFirst_eq_bound_of_forall_false bound P x fun i hi ↦
      Bool.eq_false_iff.mpr fun htr ↦ hno i hi htr
    omega
  rw [(findFirst_spec_of_exists bound P x hex).2.1] at hf; exact hf rfl

private lemma findFirst_eq_bound_imp {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α)
    (heq : ¬ findFirst bound P x < bound x) : ∀ i < bound x, P (x, i) = false := by
  intro i hi; by_contra hf
  exact heq (findFirst_spec_of_exists bound P x ⟨i, hi, Bool.eq_true_of_not_eq_false hf⟩).1

end PolyTimeCombinators

/-! ### Bit-matrix graph primitives, reachability, and minimal path extraction -/

section BitMatrixGraphs

private lemma mul_add_eq_iff {n a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < n) (hb₂ : b₂ < n) :
    a₁ * n + b₁ = a₂ * n + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hmod := congrArg (· % n) h
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hb₁) (by omega), hmod⟩

private lemma div_mul_add {n a b : ℕ} (hb : b < n) : (a * n + b) / n = a := by
  rw [mul_comm a n, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero]

private lemma mod_mul_add {n a b : ℕ} (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]

private lemma orderedPair_of_ne {n : ℕ} {x y : Fin n} (hne : x ≠ y) :
    ∃ a b : Fin n, a.1 < b.1 ∧ s(a, b) = s(x, y) := by
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h | h
  · exact ⟨x, y, h, rfl⟩
  · exact ⟨y, x, h, Sym2.eq_swap⟩

private def adjMatrixPred (n : ℕ) (E : List Bool) : Prop :=
  E.length = n * n ∧
  (∀ u v : Fin n, E.getD (u.1 * n + v.1) false = E.getD (v.1 * n + u.1) false) ∧
  (∀ u : Fin n, E.getD (u.1 * n + u.1) false = false)

private def graphOfBits (n : ℕ) (E : List Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ E.getD (u.1 * n + v.1) false = true ∧ E.getD (v.1 * n + u.1) false = true
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma graphOfBits_adj_iff {n : ℕ} {E : List Bool} (hE : adjMatrixPred n E)
    (u v : Fin n) : (graphOfBits n E).Adj u v ↔ E.getD (u.1 * n + v.1) false = true := by
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨?_, h, ?_⟩⟩
  · intro huv; subst huv; rw [hE.2.2 u] at h; cases h
  · rw [hE.2.1 v u]; exact h

private lemma finRange_flatMap_getElem {n : ℕ} (f : Fin n → Fin n → Bool) (i j : Fin n) :
    ((List.finRange n).flatMap fun a ↦ (List.finRange n).map fun b ↦ f a b)[i.1 * n + j.1]'(by
        simp [List.length_flatMap, List.sum_replicate]; nlinarith [i.2, j.2]) = f i j := by
  let g : Fin n → List Bool := fun a ↦ (List.finRange n).map fun b ↦ f a b
  have hlen : ∀ a, (g a).length = n := fun _ ↦ by simp [g]
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap g)[k * n + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (g (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero => simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
                rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k => simp only [List.flatMap_cons, List.getElem_cons_succ]
                  rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
                  simp only [show (k + 1) * n + j.1 - (g a).length = k * n + j.1 by
                    rw [hlen, Nat.add_one_mul]; omega]
                  exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [g] using haux (List.finRange n) i.1 (by simp)

private lemma encodeFinGraph_getD_eq_true_iff (I : FinGraph) (i j : Fin I.1) :
    (encodeFinGraph I).getD (i.1 * I.1 + j.1) false = true ↔ I.2.Adj i j := by
  classical
  have hL := congrArg (fun L : List Bool ↦ L.getD (i.1 * I.1 + j.1) false) (encodeFinGraph_def I)
  dsimp only at hL
  rw [hL, List.getD_eq_getElem _ false (by
    simp [List.length_flatMap, List.sum_replicate]; nlinarith [i.2, j.2]),
    finRange_flatMap_getElem]
  simp

private lemma encodeFinGraph_adjMatrixPred (I : FinGraph) :
    adjMatrixPred I.1 (encodeFinGraph I) := by
  refine ⟨length_encodeFinGraph I, fun u v ↦ Bool.eq_iff_iff.mpr ?_, fun u ↦ ?_⟩
  · rw [encodeFinGraph_getD_eq_true_iff, encodeFinGraph_getD_eq_true_iff, SimpleGraph.adj_comm]
  · rw [Bool.eq_false_iff, ne_eq, encodeFinGraph_getD_eq_true_iff]; exact I.2.loopless.irrefl u

private lemma graphOfBits_encodeFinGraph (I : FinGraph) :
    graphOfBits I.1 (encodeFinGraph I) = I.2 := by
  ext u v
  rw [graphOfBits_adj_iff (encodeFinGraph_adjMatrixPred I), encodeFinGraph_getD_eq_true_iff]

private lemma encodeFinGraph_graphOfBits {n : ℕ} {E : List Bool} (hE : adjMatrixPred n E) :
    encodeFinGraph ⟨n, graphOfBits n E⟩ = E := by
  refine List.ext_getElem (by rw [length_encodeFinGraph, hE.1]) fun idx h1 h2 ↦ ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hE.1] at h2
  let u : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr (hE.1 ▸ h2)⟩
  let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
  have huv : u.1 * n + v.1 = idx := by dsimp only [u, v]; rw [mul_comm, Nat.div_add_mod]
  rw [← List.getD_eq_getElem (encodeFinGraph ⟨n, graphOfBits n E⟩) false h1,
    ← List.getD_eq_getElem E false h2, Bool.eq_iff_iff, ← huv,
    encodeFinGraph_getD_eq_true_iff ⟨n, graphOfBits n E⟩ u v, graphOfBits_adj_iff hE u v]

private def emptyBits (n : ℕ) : List Bool := List.replicate (n * n) false

private lemma emptyBits_getD_of_lt {n k : ℕ} (hk : k < n * n) :
    (emptyBits n).getD k false = false := by
  dsimp only [emptyBits]
  rw [List.getD_eq_getElem _ false (by simp [hk]), List.getElem_replicate]

private lemma emptyBits_adjMatrixPred (n : ℕ) : adjMatrixPred n (emptyBits n) := by
  refine ⟨List.length_replicate, fun u v ↦ ?_, fun u ↦ emptyBits_getD_of_lt (by nlinarith [u.2])⟩
  rw [emptyBits_getD_of_lt (by nlinarith [u.2, v.2]),
    emptyBits_getD_of_lt (by nlinarith [u.2, v.2])]

private lemma graphOfBits_emptyBits (n : ℕ) : graphOfBits n (emptyBits n) = ⊥ := by
  ext u v
  rw [graphOfBits_adj_iff (emptyBits_adjMatrixPred n),
    emptyBits_getD_of_lt (by nlinarith [u.2, v.2])]
  simp

private def setEdgeBits (n : ℕ) (E : List Bool) (u v : ℕ) (b : Bool) : List Bool :=
  if decide (u < n) && decide (v < n) && !(decide (u = v)) then
    (E.set (u * n + v) b).set (v * n + u) b
  else E

private lemma setEdgeBits_length (n : ℕ) (E : List Bool) (u v : ℕ) (b : Bool) :
    (setEdgeBits n E u v b).length = E.length := by dsimp only [setEdgeBits]; split_ifs <;> simp

private lemma setEdgeBits_poly {α αΓ : Type} {ea : α → List αΓ}
    {n : α → ℕ} {E : α → List Bool} {u v : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hE : ComputableInPolyTime ea (id : List Bool → List Bool) E)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ setEdgeBits (n x) (E x) (u x) (v x) (b x)) :=
  ComputableInPolyTime.ite (((p_lt hu hn).and (p_lt hv hn)).and (p_eq hu hv).not)
    (p_set (p_set hE (p_add (p_mul hu hn) hv) hb) (p_add (p_mul hv hn) hu) hb) hE

private lemma setEdgeBits_getD_of_lt {n : ℕ} {E : List Bool} (hlen : E.length = n * n)
    {u v : ℕ} (hun : u < n) (hvn : v < n) (huv : u ≠ v) (b : Bool) (i j : Fin n) :
    (setEdgeBits n E u v b).getD (i.1 * n + j.1) false =
      if (i.1 = u ∧ j.1 = v) ∨ (i.1 = v ∧ j.1 = u) then b else E.getD (i.1 * n + j.1) false := by
  have hc : (decide (u < n) && decide (v < n) && !(decide (u = v))) = true := by
    simp [hun, hvn, huv]
  dsimp only [setEdgeBits]; simp only [hc, ↓reduceIte]
  have hij : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
  rw [List.getD_eq_getElem _ false (by simp [hlen, hij]), List.getElem_set, List.getElem_set,
    List.getD_eq_getElem _ false (hlen.symm ▸ hij)]
  have heq1 : (v * n + u = i.1 * n + j.1) ↔ (i.1 = v ∧ j.1 = u) := by
    rw [eq_comm, mul_add_eq_iff j.2 hun]
  have heq2 : (u * n + v = i.1 * n + j.1) ↔ (i.1 = u ∧ j.1 = v) := by
    rw [eq_comm, mul_add_eq_iff j.2 hvn]
  simp only [heq1, heq2]
  by_cases h1 : i.1 = v ∧ j.1 = u <;> by_cases h2 : i.1 = u ∧ j.1 = v <;> simp [h1, h2]

private lemma setEdgeBits_adjMatrixPred {n : ℕ} {E : List Bool}
    (hE : adjMatrixPred n E) (u v : ℕ) (b : Bool) : adjMatrixPred n (setEdgeBits n E u v b) := by
  dsimp only [setEdgeBits]; split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hc
    rcases hc with ⟨⟨hun, hvn⟩, huv⟩
    have hg : ∀ i j : Fin n,
        ((E.set (u * n + v) b).set (v * n + u) b).getD (i.1 * n + j.1) false =
          if (i.1 = u ∧ j.1 = v) ∨ (i.1 = v ∧ j.1 = u) then b
          else E.getD (i.1 * n + j.1) false := fun i j ↦ by
      have h1 := setEdgeBits_getD_of_lt hE.1 hun hvn huv b i j
      dsimp only [setEdgeBits] at h1; simpa [hun, hvn, huv] using h1
    refine ⟨by simp [hE.1], fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [hg i j, hg j i, hE.2.1 i j]
      by_cases h1 : (i.1 = u ∧ j.1 = v) ∨ (i.1 = v ∧ j.1 = u)
      · simp [h1, show (j.1 = u ∧ i.1 = v) ∨ (j.1 = v ∧ i.1 = u) by tauto]
      · simp [h1, show ¬ ((j.1 = u ∧ i.1 = v) ∨ (j.1 = v ∧ i.1 = u)) by tauto]
    · rw [hg i i, hE.2.2 i]
      simp [show ¬ ((i.1 = u ∧ i.1 = v) ∨ (i.1 = v ∧ i.1 = u)) by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact huv (by omega)]
  · exact hE

private lemma graphOfBits_setEdgeBits_iff {n : ℕ} {E : List Bool} (hE : adjMatrixPred n E)
    {u v : Fin n} (huv : u ≠ v) (b : Bool) (x y : Fin n) :
    (graphOfBits n (setEdgeBits n E u.1 v.1 b)).Adj x y ↔
      if s(x, y) = s(u, v) then b = true else (graphOfBits n E).Adj x y := by
  rw [graphOfBits_adj_iff (setEdgeBits_adjMatrixPred hE u.1 v.1 b), graphOfBits_adj_iff hE,
    setEdgeBits_getD_of_lt hE.1 u.2 v.2 (Fin.val_injective.ne huv) b x y]
  simp only [Sym2.eq_iff, Fin.ext_iff]; split_ifs <;> rfl

private def xorBits (n : ℕ) (A B : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦ xor (A.getD idx false) (B.getD idx false)

private lemma xorBits_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {A B : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hA : ComputableInPolyTime ea (id : List Bool → List Bool) A)
    (hB : ComputableInPolyTime ea (id : List Bool → List Bool) B) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ xorBits (n x) (A x) (B x)) := by
  have hpred : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q ↦ xor ((A q.1).getD q.2 false) ((B q.1).getD q.2 false)) :=
    ((p_getD (p_fst.comp hA) p_snd).beq_bool (p_getD (p_fst.comp hB) p_snd)).not.of_eq
      fun ⟨x, idx⟩ ↦ by dsimp only [Function.comp_apply]
                        cases (A x).getD idx false <;> cases (B x).getD idx false <;> rfl
  exact (p_mul hn hn).build_bool_list hpred

private lemma xorBits_adjMatrixPred {n : ℕ} {A B : List Bool}
    (hA : adjMatrixPred n A) (hB : adjMatrixPred n B) : adjMatrixPred n (xorBits n A B) := by
  refine ⟨by simp [xorBits], fun u v ↦ ?_, fun u ↦ ?_⟩
  · have h1 : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
    have h2 : v.1 * n + u.1 < n * n := by nlinarith [u.2, v.2]
    dsimp only [xorBits]
    rw [List.getD_eq_getElem _ false (by simp [h1]), List.getD_eq_getElem _ false (by simp [h2]),
      List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range,
      hA.2.1 u v, hB.2.1 u v]
  · have h1 : u.1 * n + u.1 < n * n := by nlinarith [u.2]
    dsimp only [xorBits]
    rw [List.getD_eq_getElem _ false (by simp [h1]), List.getElem_map, List.getElem_range,
      hA.2.2 u, hB.2.2 u]; rfl

private lemma graphOfBits_xorBits_adj_iff {n : ℕ} {A B : List Bool}
    (hA : adjMatrixPred n A) (hB : adjMatrixPred n B) (x y : Fin n) :
    (graphOfBits n (xorBits n A B)).Adj x y ↔
      Xor ((graphOfBits n A).Adj x y) ((graphOfBits n B).Adj x y) := by
  rw [graphOfBits_adj_iff (xorBits_adjMatrixPred hA hB), graphOfBits_adj_iff hA,
    graphOfBits_adj_iff hB]
  have h1 : x.1 * n + y.1 < n * n := by nlinarith [x.2, y.2]
  dsimp only [xorBits]; rw [List.getD_eq_getElem _ false (by simp [h1]), List.getElem_map,
    List.getElem_range]
  cases A.getD (x.1 * n + y.1) false <;> cases B.getD (x.1 * n + y.1) false <;> simp [Xor]

private def degBits (n : ℕ) (E : List Bool) (u : ℕ) : ℕ :=
  ((List.range n).filter fun v ↦ E.getD (u * n + v) false).length

private lemma degBits_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {E : α → List Bool} {u : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hE : ComputableInPolyTime ea (id : List Bool → List Bool) E)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ degBits (n x) (E x) (u x)) :=
  hn.count_lt (p_getD (p_fst.comp hE) (p_add (p_mul (p_fst.comp hu) (p_fst.comp hn)) p_snd))

private lemma degBits_eq_ncard {n : ℕ} {E : List Bool} (hE : adjMatrixPred n E) (u : Fin n) :
    ((graphOfBits n E).neighborSet u).ncard = degBits n E u.1 := by
  let s : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ E.getD (u.1 * n + v.1) false = true
  have hset : (graphOfBits n E).neighborSet u = ↑s := by
    ext v; simp [s, SimpleGraph.mem_neighborSet, graphOfBits_adj_iff hE]
  rw [hset, Set.ncard_coe_finset, degBits,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun (v : Fin n) _ ↦ v.1)
    (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨v.2, hv⟩
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
    exact ⟨⟨k, hk.1⟩, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk.2,
      rfl⟩

private def reachInit (n : ℕ) (E : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦ decide (idx / n = idx % n) || E.getD idx false

private def reachStep (n : ℕ) (R : List Bool) : List Bool :=
  (List.range (n * n)).map fun idx ↦ R.getD idx false ||
    (List.range n).any fun k ↦ R.getD ((idx / n) * n + k) false && R.getD (k * n + idx % n) false

private noncomputable def reachBits (n : ℕ) (E : List Bool) : List Bool :=
  iterUnary (fun q ↦ reachStep q.1.1.1 q.2) (fun p ↦ reachInit p.1 p.2) (n, E) n

private lemma reachBits_poly {α αΓ : Type} {ea : α → List αΓ}
    {n : α → ℕ} {E : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hE : ComputableInPolyTime ea (id : List Bool → List Bool) E) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ reachBits (n x) (E x)) := by
  let enc0 := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encSt := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let encI := encodeProdList (encodeProdList encSt unaryUnit) unaryUnit
  have hnSt : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.1.1) :=
    (p_fst.comp p_fst).comp p_fst
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun p : ℕ × List Bool ↦ reachInit p.1 p.2) :=
    (p_mul p_fst p_fst).build_bool_list
      ((p_eq (p_div p_snd (p_fst.comp p_fst)) (p_mod p_snd (p_fst.comp p_fst))).or
        (p_getD (p_fst.comp p_snd) p_snd))
  have hInner : ComputableInPolyTime encI encodeBool (fun r ↦
      r.1.1.2.getD ((r.1.2 / r.1.1.1.1.1) * r.1.1.1.1.1 + r.2) false &&
      r.1.1.2.getD (r.2 * r.1.1.1.1.1 + r.1.2 % r.1.1.1.1.1) false) :=
    have hni := (p_fst.comp p_fst).comp hnSt
    have hRi := (p_fst.comp p_fst).comp (p_snd : ComputableInPolyTime encSt _ _)
    have hidx := p_fst.comp (p_snd : ComputableInPolyTime (encodeProdList encSt unaryUnit) _ _)
    (p_getD hRi (p_add (p_mul (p_div hidx hni) hni) p_snd)).and
      (p_getD hRi (p_add (p_mul p_snd hni) (p_mod hidx hni)))
  have hStep : ComputableInPolyTime encSt (id : List Bool → List Bool)
      (fun q ↦ reachStep q.1.1.1 q.2) :=
    (p_mul hnSt hnSt).build_bool_list
      ((p_getD (p_fst.comp p_snd) p_snd).or ((p_fst.comp hnSt).exists_lt hInner))
  refine ((hn.prodMk hE).comp (p_fst.iterate_unary hinit hStep (Polynomial.X * Polynomial.X)
    fun ⟨m, L⟩ j _ ↦ ?_)).of_eq fun _ ↦ rfl
  rw [iterUnary_length_eq _ _ (fun p ↦ p.1 * p.1) (fun _ ↦ by simp [reachInit])
    (fun _ _ ↦ by simp [reachStep]), Polynomial.eval_mul, Polynomial.eval_X,
    length_encodeProdList, length_unaryUnit]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma walk_splitAt {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (m : ℕ),
      ∃ k : V, (∃ w₁ : G.Walk u k, w₁.length ≤ m) ∧ (∃ w₂ : G.Walk k v, w₂.length ≤ w.length - m)
  | u, _, .nil, _ => ⟨u, ⟨.nil, by simp⟩, ⟨.nil, by simp⟩⟩
  | u, _, .cons h q, 0 => ⟨u, ⟨.nil, by simp⟩, ⟨.cons h q, by simp⟩⟩
  | _, _, .cons h q, m + 1 => by
    obtain ⟨k, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := walk_splitAt q m
    exact ⟨k, ⟨.cons h w₁, by simp; omega⟩, ⟨w₂, by simpa using hw₂⟩⟩

private lemma reachBits_iff {n : ℕ} {E : List Bool} (hE : adjMatrixPred n E) (u v : Fin n) :
    (reachBits n E).getD (u.1 * n + v.1) false = true ↔ (graphOfBits n E).Reachable u v := by
  let R : ℕ → List Bool := fun t ↦
    iterUnary (fun q ↦ reachStep q.1.1.1 q.2) (fun p ↦ reachInit p.1 p.2) (n, E) t
  have h0_get : ∀ a b : Fin n,
      (R 0).getD (a.1 * n + b.1) false = (decide (a = b) || E.getD (a.1 * n + b.1) false) := by
    intro a b; have hab : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
    dsimp only [R]; rw [iterUnary_zero]; dsimp only [reachInit]
    rw [List.getD_eq_getElem _ false (by simp [hab]), List.getElem_map, List.getElem_range,
      div_mul_add b.2, mod_mul_add b.2,
      show decide (a.1 = b.1) = decide (a = b) from Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])]
  have hget : ∀ t (a b : Fin n),
      (R (t + 1)).getD (a.1 * n + b.1) false = ((R t).getD (a.1 * n + b.1) false ||
        (List.range n).any fun k ↦
          (R t).getD (a.1 * n + k) false && (R t).getD (k * n + b.1) false) := by
    intro t a b; have hab : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
    dsimp only [R]; rw [iterUnary_succ]; dsimp only [reachStep]
    rw [List.getD_eq_getElem _ false (by simp [hab]), List.getElem_map, List.getElem_range,
      div_mul_add b.2, mod_mul_add b.2]
  have hsound : ∀ t (a b : Fin n),
      (R t).getD (a.1 * n + b.1) false = true → (graphOfBits n E).Reachable a b := fun t ↦ by
    induction t with
    | zero =>
      intro a b h0; rw [h0_get, Bool.or_eq_true, decide_eq_true_eq] at h0
      rcases h0 with rfl | h
      · exact .rfl
      · exact ((graphOfBits_adj_iff hE a b).mpr h).reachable
    | succ t ih =>
      intro a b ht; rw [hget, Bool.or_eq_true] at ht
      rcases ht with h | h
      · exact ih a b h
      · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
        obtain ⟨k, hk, h1, h2⟩ := h; exact (ih a ⟨k, hk⟩ h1).trans (ih ⟨k, hk⟩ b h2)
  have hcomp : ∀ t (a b : Fin n) (w : (graphOfBits n E).Walk a b),
      w.length ≤ 2 ^ t → (R t).getD (a.1 * n + b.1) false = true := fun t ↦ by
    induction t with
    | zero =>
      intro a b w hw; rw [h0_get, Bool.or_eq_true, decide_eq_true_eq]
      cases w with
      | nil => exact Or.inl rfl
      | @cons _ y _ hadj q => cases q with
        | nil => exact Or.inr ((graphOfBits_adj_iff hE a b).mp hadj)
        | cons _ _ => simp at hw
    | succ t ih =>
      intro a b w hw; rw [hget, Bool.or_eq_true]
      obtain ⟨k, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := walk_splitAt w (2 ^ t)
      have hw₂' : w₂.length ≤ 2 ^ t := by rw [pow_succ'] at hw; omega
      refine Or.inr ?_; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact ⟨k.1, k.2, ih a k w₁ hw₁, ih k b w₂ hw₂'⟩
  refine ⟨hsound n u v, fun hreach ↦ ?_⟩
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hsup : p.support.length ≤ Fintype.card (Fin n) := hp.support_nodup.length_le_card
  simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hsup
  exact hcomp n u v p ((by omega : p.length ≤ n).trans (Nat.lt_two_pow_self).le)

end BitMatrixGraphs

/-! ### Minimal path extraction and parity/edge-count walk toggling -/

section ExtractPathAndToggle

private noncomputable def extractPathStep (n u v idx : ℕ) (P : List Bool) : List Bool :=
  let a := idx / n; let b := idx % n
  if decide (a < b) && P.getD idx false &&
      (reachBits n (setEdgeBits n P a b false)).getD (u * n + v) false then
    setEdgeBits n P a b false
  else P

private noncomputable def extractPathBits (n u v : ℕ) (E : List Bool) : List Bool :=
  iterUnary (fun q ↦ extractPathStep q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2 q.2)
    (fun p ↦ (List.range (p.1.1 * p.1.1)).map fun i ↦ p.2.getD i false) ((n, (u, v)), E) (n * n)

private lemma extractPathBits_poly {α αΓ : Type} {ea : α → List αΓ}
    {n u v : α → ℕ} {E : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v)
    (hE : ComputableInPolyTime ea (id : List Bool → List Bool) E) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ extractPathBits (n x) (u x) (v x) (E x)) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
    (id : List Bool → List Bool)
  let encSt := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let init : (ℕ × ℕ × ℕ) × List Bool → List Bool :=
    fun p ↦ (List.range (p.1.1 * p.1.1)).map fun i ↦ p.2.getD i false
  let step : (((ℕ × ℕ × ℕ) × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ extractPathStep q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2 q.2
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool) init :=
    (p_mul (p_fst.comp p_fst) (p_fst.comp p_fst)).build_bool_list (p_getD (p_fst.comp p_snd) p_snd)
  have hnSt : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.1.1.1) :=
    ((p_fst.comp p_fst).comp p_fst).comp p_fst
  have huSt : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.1.1.2.1) :=
    (((p_fst.comp p_fst).comp p_fst).comp p_snd).comp p_fst
  have hvSt : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.1.1.2.2) :=
    (((p_fst.comp p_fst).comp p_fst).comp p_snd).comp p_snd
  have hidxSt : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.2) := p_fst.comp p_snd
  have hClr := setEdgeBits_poly hnSt p_snd (p_div hidxSt hnSt) (p_mod hidxSt hnSt)
    (p_const encSt encodeBool false)
  have hCond := ((p_lt (p_div hidxSt hnSt) (p_mod hidxSt hnSt)).and (p_getD p_snd hidxSt)).and
    (p_getD (reachBits_poly hnSt hClr) (p_add (p_mul huSt hnSt) hvSt))
  have hStep : ComputableInPolyTime encSt (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite hCond hClr p_snd).of_eq fun _ ↦ rfl
  refine (((hn.prodMk (hu.prodMk hv)).prodMk hE).comp
    (((p_mul (p_fst.comp p_fst) (p_fst.comp p_fst)).iterate_unary hinit hStep
      (Polynomial.X * Polynomial.X) fun ⟨⟨m, a, b⟩, L⟩ j _ ↦ ?_))).of_eq fun _ ↦ rfl
  rw [iterUnary_length_eq step init (fun p ↦ p.1.1 * p.1.1) (fun _ ↦ by simp [init])
    (fun q hq ↦ by dsimp only [step, extractPathStep]; split_ifs <;> simp [setEdgeBits_length, hq]),
    Polynomial.eval_mul, Polynomial.eval_X, length_encodeProdList, length_encodeProdList,
    length_encodeProdList, length_unaryUnit]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma extractPathBits_adjMatrixPred {n : ℕ} {E : List Bool}
    (hE : adjMatrixPred n E) (u v : ℕ) : adjMatrixPred n (extractPathBits n u v E) := by
  let step : (((ℕ × ℕ × ℕ) × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ extractPathStep q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2 q.2
  let init : (ℕ × ℕ × ℕ) × List Bool → List Bool :=
    fun p ↦ (List.range (p.1.1 * p.1.1)).map fun i ↦ p.2.getD i false
  have hinit_eq : init ((n, (u, v)), E) = E := by
    refine List.ext_getElem (by simp [init, hE.1]) fun i hi _ ↦ ?_
    have hi' : i < n * n := by simpa [init] using hi
    simp only [init, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem E false (hE.1.symm ▸ hi')
  have hinv : ∀ t, adjMatrixPred n (iterUnary step init ((n, (u, v)), E) t) := fun t ↦ by
    induction t with
    | zero => rw [iterUnary_zero, hinit_eq]; exact hE
    | succ _ ih =>
      rw [iterUnary_succ]; dsimp only [step, extractPathStep]; split_ifs
      · exact setEdgeBits_adjMatrixPred ih _ _ false
      · exact ih
  exact hinv (n * n)

private lemma walk_transfer_of_edges {V : Type*} {G H : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), (∀ a b : V, s(a, b) ∈ w.edges → H.Adj a b) → H.Reachable u v
  | _, _, .nil, _ => .rfl
  | _, _, .cons _ q, h => (h _ _ (by simp)).reachable.trans
      (walk_transfer_of_edges q fun x y hxy ↦ h x y (by simp [hxy]))

private lemma extractPathBits_spec {n : ℕ} {E : List Bool} (hE : adjMatrixPred n E)
    {u v : Fin n} (hreach : (graphOfBits n E).Reachable u v) :
    adjMatrixPred n (extractPathBits n u.1 v.1 E) ∧
    graphOfBits n (extractPathBits n u.1 v.1 E) ≤ graphOfBits n E ∧
    ∃ p : (graphOfBits n E).Walk u v, p.IsPath ∧
      ∀ x y : Fin n, (graphOfBits n (extractPathBits n u.1 v.1 E)).Adj x y ↔ s(x, y) ∈ p.edges := by
  let step : (((ℕ × ℕ × ℕ) × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ extractPathStep q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.2 q.2
  let init : (ℕ × ℕ × ℕ) × List Bool → List Bool :=
    fun p ↦ (List.range (p.1.1 * p.1.1)).map fun i ↦ p.2.getD i false
  let P : ℕ → List Bool := fun t ↦ iterUnary step init ((n, (u.1, v.1)), E) t
  have hinit_eq : P 0 = E := by
    dsimp only [P]; rw [iterUnary_zero]
    refine List.ext_getElem (by simp [init, hE.1]) fun i hi _ ↦ ?_
    have hi' : i < n * n := by simpa [init] using hi
    simp only [init, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem E false (hE.1.symm ▸ hi')
  have hinv : ∀ t ≤ n * n,
      adjMatrixPred n (P t) ∧ graphOfBits n (P t) ≤ graphOfBits n E ∧
      (graphOfBits n (P t)).Reachable u v ∧
      ∀ idx < t, idx / n < idx % n → (P t).getD idx false = true →
        ¬ (graphOfBits n (setEdgeBits n (P t) (idx / n) (idx % n) false)).Reachable u v := by
    intro t ht; induction t with
    | zero => rw [hinit_eq]; exact ⟨hE, le_rfl, hreach, fun _ h0 _ _ ↦ (Nat.not_lt_zero _ h0).elim⟩
    | succ t ih =>
      obtain ⟨hPt, hPtE, hReach, hMin⟩ := ih (by omega)
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ht
      have ht_nn : t < n * n := by omega
      have hstep : P (t + 1) = extractPathStep n u.1 v.1 t (P t) := iterUnary_succ _ _ _ t
      rw [hstep]; dsimp only [extractPathStep]
      by_cases hc : (decide (t / n < t % n) && (P t).getD t false &&
          (reachBits n (setEdgeBits n (P t) (t / n) (t % n) false)).getD (u.1 * n + v.1) false) =
          true
      · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        let a := t / n; let b := t % n
        have ha : a < n := (Nat.div_lt_iff_lt_mul hn).mpr ht_nn
        have hb : b < n := Nat.mod_lt t hn
        have hab_eq : a * n + b = t := by dsimp only [a, b]; rw [mul_comm, Nat.div_add_mod]
        let P' := setEdgeBits n (P t) a b false
        have hP' : adjMatrixPred n P' := setEdgeBits_adjMatrixPred hPt a b false
        have hne_ab : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
          ne_of_lt (show (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ from hc.1.1)
        have hP'Pt : graphOfBits n P' ≤ graphOfBits n (P t) := fun x y hxy ↦ by
          change (graphOfBits n (setEdgeBits n (P t) a b false)).Adj x y at hxy
          rw [graphOfBits_setEdgeBits_iff hPt hne_ab false x y] at hxy
          split_ifs at hxy; simp_all
        refine ⟨hP', hP'Pt.trans hPtE, (reachBits_iff hP' u v).mp hc.2,
          fun idx hidx hdiv hPidx ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hidx) with hidx_eq | hidx_lt
        · subst idx
          have hf : P'.getD (a * n + b) false = false := by
            dsimp only [P']
            rw [setEdgeBits_getD_of_lt hPt.1 ha hb (Fin.val_injective.ne hne_ab) false
              ⟨a, ha⟩ ⟨b, hb⟩]
            simp
          rw [hab_eq] at hf; change P'.getD t false = true at hPidx; rw [hf] at hPidx; cases hPidx
        · have idx_nn : idx < n * n := hidx_lt.trans ht_nn
          let ai : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr idx_nn⟩
          let bi : Fin n := ⟨idx % n, Nat.mod_lt idx hn⟩
          have hai_eq : ai.1 * n + bi.1 = idx := by
            dsimp only [ai, bi]; rw [mul_comm, Nat.div_add_mod]
          have hP_idx : (P t).getD idx false = true := by
            change P'.getD idx false = true at hPidx
            rw [← hai_eq] at hPidx ⊢
            exact (graphOfBits_adj_iff hPt ai bi).mp
              (hP'Pt ((graphOfBits_adj_iff hP' ai bi).mpr hPidx))
          have hne_i : ai ≠ bi := ne_of_lt (show ai < bi from hdiv)
          have hle_clr : graphOfBits n (setEdgeBits n P' (idx / n) (idx % n) false) ≤
              graphOfBits n (setEdgeBits n (P t) (idx / n) (idx % n) false) := fun x y hxy ↦ by
            change (graphOfBits n (setEdgeBits n P' ai.1 bi.1 false)).Adj x y at hxy
            rw [graphOfBits_setEdgeBits_iff hP' hne_i false x y] at hxy
            change (graphOfBits n (setEdgeBits n (P t) ai.1 bi.1 false)).Adj x y
            rw [graphOfBits_setEdgeBits_iff hPt hne_i false x y]
            split_ifs at hxy ⊢; simp_all [hP'Pt _]
          exact fun hcon ↦ hMin idx hidx_lt hdiv hP_idx (hcon.mono hle_clr)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hPt, hPtE, hReach, fun idx hidx hdiv hPidx ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hidx) with hidx_eq | hidx_lt
        · subst idx; intro hcon
          have hrc :=
            (reachBits_iff (setEdgeBits_adjMatrixPred hPt (t / n) (t % n) false) u v).mpr hcon
          exact hc (by rw [hPidx, hrc]; simp [hdiv])
        · exact hMin idx hidx_lt hdiv hPidx
  obtain ⟨hP, hPE, hReach, hMin⟩ := hinv (n * n) le_rfl
  obtain ⟨q, hq⟩ := hReach.exists_isPath
  let p : (graphOfBits n E).Walk u v := q.map (SimpleGraph.Hom.ofLE hPE)
  have hp_edges : p.edges = q.edges := by
    change (q.map (SimpleGraph.Hom.ofLE hPE)).edges = q.edges
    rw [SimpleGraph.Walk.edges_map]; simp [SimpleGraph.Hom.ofLE]
  refine ⟨hP, hPE, p, hq.map Function.injective_id, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
  · rw [hp_edges]; by_contra hnot
    obtain ⟨a, b, hab, hsab⟩ := orderedPair_of_ne ((graphOfBits n (P (n * n))).ne_of_adj hxy)
    have hidx : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
    have hP_idx : (P (n * n)).getD (a.1 * n + b.1) false = true := by
      rw [← graphOfBits_adj_iff hP a b, ← SimpleGraph.mem_edgeSet, hsab]; exact hxy
    have hmin_idx := hMin (a.1 * n + b.1) hidx
      (by rw [div_mul_add b.2, mod_mul_add b.2]; exact hab) hP_idx
    rw [div_mul_add b.2, mod_mul_add b.2] at hmin_idx
    refine hmin_idx (walk_transfer_of_edges q fun c d hcd ↦ ?_)
    rw [graphOfBits_setEdgeBits_iff hP (ne_of_lt hab) false]
    have hne_s : s(c, d) ≠ s(a, b) := fun heq ↦ hnot (hsab ▸ heq ▸ hcd)
    split_ifs with heq
    · exact (hne_s heq).elim
    · exact q.edges_subset_edgeSet hcd
  · rw [hp_edges] at hxy; exact q.edges_subset_edgeSet hxy

open scoped symmDiff

private def toggleEdge {V : Type*} (H : SimpleGraph V) (a b : V) : SimpleGraph V :=
  H ∆ SimpleGraph.edge a b

private lemma toggleEdge_le {V : Type*} {G H : SimpleGraph V} {a b : V}
    (hH : H ≤ G) (hab : G.Adj a b) : toggleEdge H a b ≤ G :=
  symmDiff_le_sup.trans (sup_le hH ((SimpleGraph.edge_le_iff G).mpr (.inr hab)))

private lemma toggleEdge_edgeSet {V : Type*} (H : SimpleGraph V) {a b : V} (hab : a ≠ b) :
    (toggleEdge H a b).edgeSet = H.edgeSet ∆ {s(a, b)} := by
  simp [toggleEdge, symmDiff_def, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sdiff,
    SimpleGraph.edgeSet_edge_of_ne hab]

private lemma toggleEdge_adj_iff {V : Type*} (H : SimpleGraph V) {a b x y : V} (hab : a ≠ b) :
    (toggleEdge H a b).Adj x y ↔
      (H.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨ (¬ H.Adj x y ∧ s(x, y) = s(a, b)) := by
  by_cases hxy : x = y
  · subst hxy
    have hne : s(x, x) ≠ s(a, b) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl
    simp [hne]
  · rw [← SimpleGraph.mem_edgeSet, toggleEdge_edgeSet H hab, symmDiff_def, Set.mem_union,
      Set.mem_sdiff, Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet]; tauto

private lemma toggleEdge_ncard_neighborSet_mod_two {V : Type*} [Finite V]
    (H : SimpleGraph V) {a b : V} (hab : a ≠ b) [DecidableEq V] (z : V) :
    ((toggleEdge H a b).neighborSet z).ncard % 2 =
      ((H.neighborSet z).ncard + (if z = a then 1 else 0) + (if z = b then 1 else 0)) % 2 := by
  have hleft : ∀ {x y : V} (H₀ : SimpleGraph V), x ≠ y →
      ((toggleEdge H₀ x y).neighborSet x).ncard % 2 = ((H₀.neighborSet x).ncard + 1) % 2 := by
    intro x y H₀ hxy; by_cases hadj : H₀.Adj x y
    · have hset : (toggleEdge H₀ x y).neighborSet x = H₀.neighborSet x \ {y} := by
        ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
          toggleEdge_adj_iff H₀ hxy]
        by_cases hwy : w = y
        · subst hwy; simp [hadj]
        · simp [show s(x, w) ≠ s(x, y) by simp [hwy, hxy], hwy]
      have hcard := Set.ncard_sdiff_singleton_add_one (s := H₀.neighborSet x) hadj
      rw [← hset] at hcard; lia
    · have hset : (toggleEdge H₀ x y).neighborSet x = insert y (H₀.neighborSet x) := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, toggleEdge_adj_iff H₀ hxy]
        by_cases hwy : w = y
        · subst hwy; simp [hadj]
        · simp [show s(x, w) ≠ s(x, y) by simp [hwy, hxy], hwy]
      rw [hset, Set.ncard_insert_of_notMem hadj]
  by_cases hza : z = a
  · rw [hza, hleft H hab]; simp [hab]
  · by_cases hzb : z = b
    · rw [hzb, show toggleEdge H a b = toggleEdge H b a by simp [toggleEdge, SimpleGraph.edge_comm],
        hleft H hab.symm]; simp [hab.symm]
    · have hset : (toggleEdge H a b).neighborSet z = H.neighborSet z := by
        ext w; simp only [SimpleGraph.mem_neighborSet, toggleEdge_adj_iff H hab]
        simp [show s(z, w) ≠ s(a, b) by simp [hza, hzb]]
      rw [hset]; simp [hza, hzb]

private lemma toggleEdge_ncard_edgeSet_of_mem {V : Type*} [Finite V] (H : SimpleGraph V)
    {a b : V} (hab : a ≠ b) (hmem : s(a, b) ∈ H.edgeSet) :
    (toggleEdge H a b).edgeSet.ncard + 1 = H.edgeSet.ncard := by
  have hset : (toggleEdge H a b).edgeSet = H.edgeSet \ {s(a, b)} := by
    ext e; simp only [toggleEdge_edgeSet H hab, symmDiff_def, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]; grind
  rw [hset]; exact Set.ncard_sdiff_singleton_add_one hmem

private lemma toggleEdge_ncard_edgeSet_of_notMem {V : Type*} [Finite V] (H : SimpleGraph V)
    {a b : V} (hab : a ≠ b) (hnot : s(a, b) ∉ H.edgeSet) :
    (toggleEdge H a b).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  have hset : (toggleEdge H a b).edgeSet = insert s(a, b) H.edgeSet := by
    ext e; simp only [toggleEdge_edgeSet H hab, symmDiff_def, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]; grind
  rw [hset, Set.ncard_insert_of_notMem hnot]

private def toggleWalk {V : Type*} {G : SimpleGraph V} (H : SimpleGraph V) :
    {u v : V} → G.Walk u v → SimpleGraph V
  | _, _, .nil => H
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ _ p => toggleWalk (toggleEdge H x y) p

private lemma toggleWalk_le {V : Type*} {G₀ G H : SimpleGraph V} {u v : V} (w : G₀.Walk u v)
    (hG₀ : G₀ ≤ G) (hH : H ≤ G) : toggleWalk H w ≤ G := by
  induction w generalizing H with
  | nil => exact hH
  | cons hab _ ih => exact ih (toggleEdge_le hH (hG₀ hab))

private lemma toggleWalk_ncard_neighborSet_mod_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : SimpleGraph V) {u v : V} (w : G.Walk u v) [DecidableEq V] (z : V) :
    ((toggleWalk H w).neighborSet z).ncard % 2 =
      ((H.neighborSet z).ncard + (if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2 := by
  induction w generalizing H with
  | @nil u => dsimp only [toggleWalk]; split_ifs <;> lia
  | @cons x y _ hxy _ ih =>
    dsimp only [toggleWalk]; rw [ih (toggleEdge H x y)]
    have h2 := toggleEdge_ncard_neighborSet_mod_two H hxy.ne z
    split_ifs at h2 ⊢ <;> lia

private lemma toggleWalk_ncard_edgeSet_of_edges_subset {V : Type*} [Finite V]
    {G : SimpleGraph V} (H : SimpleGraph V) {u v : V} (w : G.Walk u v)
    (hnodup : w.edges.Nodup) (hsub : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (toggleWalk H w).edgeSet.ncard + w.length = H.edgeSet.ncard := by
  induction w generalizing H with
  | nil => simp [toggleWalk]
  | @cons x y _ hxy p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hsub' : ∀ e ∈ p.edges, e ∈ (toggleEdge H x y).edgeSet := fun e he ↦ by
      rw [toggleEdge_edgeSet H hxy.ne]
      exact Or.inl ⟨hsub e (by simp [he]), fun h ↦ hnodup.1 (h ▸ he)⟩
    have hcard1 := toggleEdge_ncard_edgeSet_of_mem H hxy.ne (hsub s(x, y) (by simp))
    have hcard2 := ih (toggleEdge H x y) hnodup.2 hsub'
    dsimp only [toggleWalk] at hcard2 ⊢; rw [SimpleGraph.Walk.length_cons]; lia

private lemma toggleWalk_adj_iff_xor {V : Type*} {G : SimpleGraph V}
    (H : SimpleGraph V) {u v : V} (w : G.Walk u v) (hnodup : w.edges.Nodup) (a b : V) :
    (toggleWalk H w).Adj a b ↔ Xor (H.Adj a b) (s(a, b) ∈ w.edges) := by
  induction w generalizing H with
  | nil => simp [toggleWalk, Xor]
  | @cons x y _ hxy p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    dsimp only [toggleWalk]
    rw [ih (toggleEdge H x y) hnodup.2, toggleEdge_adj_iff H hxy.ne, SimpleGraph.Walk.edges_cons,
      List.mem_cons]
    by_cases he : s(a, b) = s(x, y)
    · rw [he]; have := hnodup.1; simp only [Xor]; tauto
    · simp only [Xor, he, false_or]; tauto

private lemma graphOfBits_xorBits_eq_toggleWalk {n : ℕ} {H_bits P_bits : List Bool}
    (hH : adjMatrixPred n H_bits) (hP : adjMatrixPred n P_bits)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v) (hnodup : p.edges.Nodup)
    (hedge : ∀ x y : Fin n, (graphOfBits n P_bits).Adj x y ↔ s(x, y) ∈ p.edges) :
    graphOfBits n (xorBits n H_bits P_bits) = toggleWalk (graphOfBits n H_bits) p := by
  ext x y; rw [graphOfBits_xorBits_adj_iff hH hP x y,
    toggleWalk_adj_iff_xor (graphOfBits n H_bits) p hnodup, hedge x y]

end ExtractPathAndToggle

/-! ### Phase A and Phase B: Polynomial-time perfect forest construction -/

section PerfectForestAlgorithm

private noncomputable def initOddPred (n : ℕ) (G_bits H : List Bool) (idx : ℕ) : Bool :=
  let u := idx / n; let v := idx % n
  decide (u < v) && decide (degBits n H u % 2 = 0) && decide (degBits n H v % 2 = 0) &&
    (reachBits n G_bits).getD idx false

private noncomputable def initOddStep (n : ℕ) (G_bits H : List Bool) : List Bool :=
  let idx := findFirst (fun _ ↦ n * n) (fun q ↦ initOddPred q.1.1 q.1.2.1 q.1.2.2 q.2)
    (n, G_bits, H)
  if decide (idx < n * n) then xorBits n H (extractPathBits n (idx / n) (idx % n) G_bits) else H

private noncomputable def initOddBits (n : ℕ) (G_bits : List Bool) : List Bool :=
  iterUnary (fun q ↦ initOddStep q.1.1.1 q.1.1.2 q.2) (fun p ↦ emptyBits p.1) (n, G_bits) n

private lemma initOddBits_poly :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p : ℕ × List Bool ↦ initOddBits p.1 p.2) := by
  let enc0 := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encSt := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let encFind := encodeProdList (encodeProdList unaryUnit
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))) unaryUnit
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ initOddStep q.1.1.1 q.1.1.2 q.2
  have hPred : ComputableInPolyTime encFind encodeBool
      (fun q : (ℕ × List Bool × List Bool) × ℕ ↦ initOddPred q.1.1 q.1.2.1 q.1.2.2 q.2) := by
    have hn : ComputableInPolyTime encFind unaryUnit (fun q ↦ q.1.1) := p_fst.comp p_fst
    have hG : ComputableInPolyTime encFind (id : List Bool → List Bool) (fun q ↦ q.1.2.1) :=
      (p_fst.comp p_snd).comp p_fst
    have hH : ComputableInPolyTime encFind (id : List Bool → List Bool) (fun q ↦ q.1.2.2) :=
      (p_fst.comp p_snd).comp p_snd
    have htwo := p_const encFind unaryUnit 2
    have hzero := p_const encFind unaryUnit 0
    exact (((p_lt (p_div p_snd hn) (p_mod p_snd hn)).and
      (p_eq (p_mod (degBits_poly hn hH (p_div p_snd hn)) htwo) hzero)).and
      (p_eq (p_mod (degBits_poly hn hH (p_mod p_snd hn)) htwo) hzero)).and
      (p_getD (reachBits_poly hn hG) p_snd)
  have hFind := findFirst_poly (p_mul p_fst p_fst) hPred
  have hStep : ComputableInPolyTime encSt (id : List Bool → List Bool) step := by
    have hn : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.1.1) :=
      (p_fst.comp p_fst).comp p_fst
    have hG : ComputableInPolyTime encSt (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      (p_fst.comp p_fst).comp p_snd
    have hidx := (hn.prodMk (hG.prodMk p_snd)).comp hFind
    exact (ComputableInPolyTime.ite (p_lt hidx (p_mul hn hn))
      (xorBits_poly hn p_snd (extractPathBits_poly hn (p_div hidx hn) (p_mod hidx hn) hG))
      p_snd).of_eq fun _ ↦ rfl
  have hInit : ComputableInPolyTime enc0 (id : List Bool → List Bool) (fun p ↦ emptyBits p.1) :=
    p_replicate (p_mul p_fst p_fst) (p_const enc0 encodeBool false)
  refine (p_fst.iterate_unary hInit hStep (Polynomial.X * Polynomial.X)
    fun ⟨m, L⟩ j _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [iterUnary_length_eq step (fun p ↦ emptyBits p.1) (fun p ↦ p.1 * p.1)
    (fun _ ↦ by simp [emptyBits])
    (fun q hq ↦ by dsimp only [step, initOddStep]; split_ifs <;> simp [xorBits, hq]),
    Polynomial.eval_mul, Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma initOddBits_adjMatrixPred {n : ℕ} {G_bits : List Bool}
    (hG : adjMatrixPred n G_bits) : adjMatrixPred n (initOddBits n G_bits) := by
  have hinv : ∀ t, adjMatrixPred n (iterUnary (fun q ↦ initOddStep q.1.1.1 q.1.1.2 q.2)
      (fun p ↦ emptyBits p.1) (n, G_bits) t) := fun t ↦ by
    induction t with
    | zero => rw [iterUnary_zero]; exact emptyBits_adjMatrixPred n
    | succ _ ih =>
      rw [iterUnary_succ]; dsimp only [initOddStep]; split_ifs
      · exact xorBits_adjMatrixPred ih (extractPathBits_adjMatrixPred hG _ _)
      · exact ih
  exact hinv n

private lemma initOddBits_spec {n : ℕ} {G_bits : List Bool} (hG : adjMatrixPred n G_bits)
    (hconn : (graphOfBits n G_bits).Connected) (heven : Even n) :
    adjMatrixPred n (initOddBits n G_bits) ∧
    graphOfBits n (initOddBits n G_bits) ≤ graphOfBits n G_bits ∧
    ∀ v : Fin n, Odd ((graphOfBits n (initOddBits n G_bits)).neighborSet v).ncard := by
  let H : ℕ → List Bool := fun t ↦
    iterUnary (fun q ↦ initOddStep q.1.1.1 q.1.1.2 q.2) (fun p ↦ emptyBits p.1) (n, G_bits) t
  have hinv : ∀ t : ℕ, adjMatrixPred n (H t) ∧ graphOfBits n (H t) ≤ graphOfBits n G_bits ∧
      {v : Fin n | Even ((graphOfBits n (H t)).neighborSet v).ncard}.ncard ≤ n - 2 * t := by
    intro t; induction t with
    | zero =>
      have h0 : H 0 = emptyBits n := iterUnary_zero _ _ (n, G_bits)
      refine ⟨by rw [h0]; exact emptyBits_adjMatrixPred n,
        by rw [h0, graphOfBits_emptyBits]; exact bot_le, ?_⟩
      simpa using (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
    | succ t ih =>
      obtain ⟨hHt, hHtG, hcard⟩ := ih
      have hstep_eq : H (t + 1) = initOddStep n G_bits (H t) := iterUnary_succ _ _ (n, G_bits) t
      let Eset : Set (Fin n) := {v : Fin n | Even ((graphOfBits n (H t)).neighborSet v).ncard}
      have hE_even : Even Eset.ncard := by
        classical
        have hcompl : Esetᶜ = {v : Fin n | Odd ((graphOfBits n (H t)).neighborSet v).ncard} := by
          ext v; simp [Eset, Nat.not_even_iff_odd]
        have hpart : Eset.ncard +
            {v : Fin n | Odd ((graphOfBits n (H t)).neighborSet v).ncard}.ncard = n := by
          rw [← hcompl, Set.ncard_add_ncard_compl]; simp
        have hodd_finset : {v : Fin n | Odd ((graphOfBits n (H t)).neighborSet v).ncard}.ncard =
            (Finset.univ.filter fun v : Fin n ↦ Odd ((graphOfBits n (H t)).degree v)).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
        rcases heven with ⟨m, hm⟩
        rcases (graphOfBits n (H t)).even_card_odd_degree_vertices with ⟨r, hr⟩
        have hsum : Eset.ncard + (r + r) = m + m := by rw [← hr, ← hodd_finset, hpart, hm]
        exact ⟨m - r, by omega⟩
      by_cases hE0 : Eset.ncard = 0
      · have hnone : ∀ idx < n * n, initOddPred n G_bits (H t) idx = false := fun idx hidx ↦ by
          by_contra htr; have htr' := Bool.eq_true_of_not_eq_false htr
          simp only [initOddPred, Bool.and_eq_true, decide_eq_true_eq] at htr'
          have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hidx
          let u : Fin n := ⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr hidx⟩
          have hu_mem : u ∈ Eset := by
            simp only [Eset, Set.mem_ofPred_eq, degBits_eq_ncard hHt u, Nat.even_iff]
            exact htr'.1.1.2
          have := (Set.ncard_pos (s := Eset)).mpr ⟨u, hu_mem⟩; omega
        have hfind := findFirst_eq_bound_of_forall_false (fun _ ↦ n * n)
          (fun q ↦ initOddPred q.1.1 q.1.2.1 q.1.2.2 q.2) (n, G_bits, H t) hnone
        have hEq : H (t + 1) = H t := by
          rw [hstep_eq]; dsimp only [initOddStep]; rw [hfind]; simp
        rw [hEq]
        exact ⟨hHt, hHtG, by change Eset.ncard ≤ _; rw [hE0]; exact Nat.zero_le _⟩
      · obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ :=
          (Set.one_lt_ncard_iff (s := Eset)).mp (by rcases hE_even with ⟨k, hk⟩; omega)
        obtain ⟨a₀, b₀, hlt₀, hsab₀⟩ := orderedPair_of_ne huv₀
        have hex : ∃ idx < n * n, initOddPred n G_bits (H t) idx = true := by
          refine ⟨a₀.1 * n + b₀.1, by nlinarith [a₀.2, b₀.2], ?_⟩
          have hrch := (reachBits_iff hG a₀ b₀).mpr (hconn.preconnected _ _)
          have hmem : ∀ z : Fin n, z ∈ ({u₀, v₀} : Set (Fin n)) → degBits n (H t) z.1 % 2 = 0 := by
            rintro z (rfl | rfl) <;> rw [← degBits_eq_ncard hHt _, ← Nat.even_iff]
            · exact hu₀
            · exact hv₀
          have hab_mem : a₀ ∈ ({u₀, v₀} : Set (Fin n)) ∧ b₀ ∈ ({u₀, v₀} : Set (Fin n)) := by
            rcases Sym2.eq_iff.mp hsab₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          dsimp only [initOddPred]
          simp only [div_mul_add b₀.2, mod_mul_add b₀.2, hrch]
          simp [hlt₀, hmem a₀ hab_mem.1, hmem b₀ hab_mem.2]
        have hsp := findFirst_spec_of_exists (fun _ ↦ n * n)
          (fun q ↦ initOddPred q.1.1 q.1.2.1 q.1.2.2 q.2) (n, G_bits, H t) hex
        set k := findFirst (fun _ ↦ n * n)
          (fun q ↦ initOddPred q.1.1 q.1.2.1 q.1.2.2 q.2) (n, G_bits, H t)
        have hk_nn : k < n * n := hsp.1
        have hP_k := hsp.2.1
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk_nn
        let u : Fin n := ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hk_nn⟩
        let v : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
        have huv_idx : u.1 * n + v.1 = k := by dsimp only [u, v]; rw [mul_comm, Nat.div_add_mod]
        change initOddPred n G_bits (H t) k = true at hP_k
        dsimp only [initOddPred] at hP_k
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP_k
        rcases hP_k with ⟨⟨⟨huv_lt, hdu_ev⟩, hdv_ev⟩, hrch_k⟩
        have huv_ne : u ≠ v := ne_of_lt (show u < v from huv_lt)
        rw [← huv_idx] at hrch_k
        obtain ⟨hP, _, p, hp_path, hp_edges⟩ :=
          extractPathBits_spec hG ((reachBits_iff hG u v).mp hrch_k)
        have hNext : H (t + 1) = xorBits n (H t) (extractPathBits n u.1 v.1 G_bits) := by
          rw [hstep_eq]; dsimp only [initOddStep]; simp [hk_nn, u, v, k]
        have hGeq : graphOfBits n (H (t + 1)) = toggleWalk (graphOfBits n (H t)) p := by
          rw [hNext]
          exact graphOfBits_xorBits_eq_toggleWalk hHt hP p hp_path.isTrail.edges_nodup hp_edges
        refine ⟨by rw [hNext]; exact xorBits_adjMatrixPred hHt hP,
          by rw [hGeq]; exact toggleWalk_le p le_rfl hHtG, ?_⟩
        have hdu_ncard : ((graphOfBits n (H t)).neighborSet u).ncard % 2 = 0 := by
          rw [degBits_eq_ncard hHt u]; exact hdu_ev
        have hdv_ncard : ((graphOfBits n (H t)).neighborSet v).ncard % 2 = 0 := by
          rw [degBits_eq_ncard hHt v]; exact hdv_ev
        classical
        have hset : {z : Fin n | Even ((graphOfBits n (H (t + 1))).neighborSet z).ncard} =
            Eset \ {u, v} := by
          ext z
          rw [hGeq, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_or, Nat.even_iff, toggleWalk_ncard_neighborSet_mod_two _ p z]
          by_cases hzu : z = u
          · rw [hzu]
            refine iff_of_false ?_ fun h ↦ h.2.1 rfl
            simp only [↓reduceIte, huv_ne]; omega
          · by_cases hzv : z = v
            · rw [hzv]
              refine iff_of_false ?_ fun h ↦ h.2.2 rfl
              simp only [huv_ne.symm, ↓reduceIte]; omega
            · simp only [Eset, Set.mem_ofPred_eq, hzu, hzv, ite_false, add_zero, Nat.even_iff]
              tauto
        have hsub_uv : ({u, v} : Set (Fin n)) ⊆ Eset := by
          intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzv
          · exact Nat.even_iff.mpr hdu_ncard
          · rw [Set.mem_singleton_iff.mp hzv]; exact Nat.even_iff.mpr hdv_ncard
        have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub_uv
        rw [← hset, Set.ncard_pair huv_ne] at hsum
        dsimp only [Eset] at hsum; omega
  obtain ⟨hHn, hHnG, hcard⟩ := hinv n
  change adjMatrixPred n (H n) ∧ graphOfBits n (H n) ≤ graphOfBits n G_bits ∧
    ∀ v : Fin n, Odd ((graphOfBits n (H n)).neighborSet v).ncard
  refine ⟨hHn, hHnG, fun v ↦ ?_⟩
  rw [← Nat.not_even_iff_odd]; intro hv
  let Efin : Set (Fin n) := {z : Fin n | Even ((graphOfBits n (H n)).neighborSet z).ncard}
  have hpos : 0 < Efin.ncard := (Set.ncard_pos (s := Efin)).mpr ⟨v, hv⟩
  dsimp only [Efin] at hpos; omega

private noncomputable def cyclePred (n : ℕ) (H : List Bool) (idx : ℕ) : Bool :=
  decide (idx / n < idx % n) && H.getD idx false &&
    (reachBits n (setEdgeBits n H (idx / n) (idx % n) false)).getD idx false

private noncomputable def chordPred (n : ℕ) (G_bits H : List Bool) (idx : ℕ) : Bool :=
  decide (idx / n < idx % n) && G_bits.getD idx false && !(H.getD idx false) &&
    (reachBits n H).getD idx false

private noncomputable def pruneStep (n : ℕ) (G_bits H : List Bool) : List Bool :=
  let idxA := findFirst (fun _ ↦ n * n) (fun q ↦ cyclePred q.1.1 q.1.2 q.2) (n, H)
  let idxB := findFirst (fun _ ↦ n * n) (fun q ↦ chordPred q.1.1 q.1.2.1 q.1.2.2 q.2)
    (n, G_bits, H)
  if decide (idxA < n * n) then
    let u := idxA / n; let v := idxA % n; let H' := setEdgeBits n H u v false
    xorBits n H' (extractPathBits n u v H')
  else if decide (idxB < n * n) then
    let u := idxB / n; let v := idxB % n
    setEdgeBits n (xorBits n H (extractPathBits n u v H)) u v true
  else H

private noncomputable def pruneForestBits (n : ℕ) (G_bits : List Bool) : List Bool :=
  iterUnary (fun q ↦ pruneStep q.1.1.1 q.1.1.2 q.2) (fun p ↦ initOddBits p.1 p.2) (n, G_bits)
    (n * n)

private lemma initOddBits_length (n : ℕ) (G_bits : List Bool) :
    (initOddBits n G_bits).length = n * n := by
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ initOddStep q.1.1.1 q.1.1.2 q.2
  rw [initOddBits, iterUnary_length_eq step (fun p ↦ emptyBits p.1) (fun p ↦ p.1 * p.1)
    (fun _ ↦ by simp [emptyBits])
    (fun q hq ↦ by
      dsimp only [step, initOddStep]
      split_ifs
      · simp [xorBits]
      · exact hq)]

private lemma pruneForestBits_poly :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p : ℕ × List Bool ↦ pruneForestBits p.1 p.2) := by
  let enc0 := encodeProdList unaryUnit (id : List Bool → List Bool)
  let encSt := encodeProdList (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
  let encA := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
  let encB := encodeProdList (encodeProdList unaryUnit
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))) unaryUnit
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ pruneStep q.1.1.1 q.1.1.2 q.2
  have hFindA : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      unaryUnit (fun p ↦ findFirst (fun q ↦ q.1 * q.1) (fun q ↦ cyclePred q.1.1 q.1.2 q.2) p) :=
    findFirst_poly (p_mul p_fst p_fst) (by
      have hn : ComputableInPolyTime encA unaryUnit (fun q ↦ q.1.1) := p_fst.comp p_fst
      have hH : ComputableInPolyTime encA (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
        p_fst.comp p_snd
      have hClr := setEdgeBits_poly hn hH (p_div p_snd hn) (p_mod p_snd hn)
        (p_const encA encodeBool false)
      exact ((p_lt (p_div p_snd hn) (p_mod p_snd hn)).and (p_getD hH p_snd)).and
        (p_getD (reachBits_poly hn hClr) p_snd))
  have hFindB : ComputableInPolyTime (encodeProdList unaryUnit
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      unaryUnit (fun p ↦ findFirst (fun q ↦ q.1 * q.1)
        (fun q ↦ chordPred q.1.1 q.1.2.1 q.1.2.2 q.2) p) :=
    findFirst_poly (p_mul p_fst p_fst) (by
      have hn : ComputableInPolyTime encB unaryUnit (fun q ↦ q.1.1) := p_fst.comp p_fst
      have hG : ComputableInPolyTime encB (id : List Bool → List Bool) (fun q ↦ q.1.2.1) :=
        (p_fst.comp p_snd).comp p_fst
      have hH : ComputableInPolyTime encB (id : List Bool → List Bool) (fun q ↦ q.1.2.2) :=
        (p_fst.comp p_snd).comp p_snd
      exact (((p_lt (p_div p_snd hn) (p_mod p_snd hn)).and (p_getD hG p_snd)).and
        (p_getD hH p_snd).not).and (p_getD (reachBits_poly hn hH) p_snd))
  have hStep : ComputableInPolyTime encSt (id : List Bool → List Bool) step := by
    have hn : ComputableInPolyTime encSt unaryUnit (fun q ↦ q.1.1.1) :=
      (p_fst.comp p_fst).comp p_fst
    have hG : ComputableInPolyTime encSt (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      (p_fst.comp p_fst).comp p_snd
    have hidxA := (hn.prodMk p_snd).comp hFindA
    have hidxB := (hn.prodMk (hG.prodMk p_snd)).comp hFindB
    have hH' := setEdgeBits_poly hn p_snd (p_div hidxA hn) (p_mod hidxA hn)
      (p_const encSt encodeBool false)
    have hBrA :=
      xorBits_poly hn hH' (extractPathBits_poly hn (p_div hidxA hn) (p_mod hidxA hn) hH')
    have hBrB := setEdgeBits_poly hn (xorBits_poly hn p_snd
      (extractPathBits_poly hn (p_div hidxB hn) (p_mod hidxB hn) p_snd))
      (p_div hidxB hn) (p_mod hidxB hn) (p_const encSt encodeBool true)
    exact (ComputableInPolyTime.ite (p_lt hidxA (p_mul hn hn)) hBrA
      (ComputableInPolyTime.ite (p_lt hidxB (p_mul hn hn)) hBrB p_snd)).of_eq fun _ ↦ rfl
  refine ((p_mul p_fst p_fst).iterate_unary initOddBits_poly hStep
    (Polynomial.X * Polynomial.X) fun ⟨m, L⟩ j _ ↦ ?_).of_eq fun _ ↦ rfl
  rw [iterUnary_length_eq step (fun p ↦ initOddBits p.1 p.2) (fun p ↦ p.1 * p.1)
    (fun p ↦ initOddBits_length p.1 p.2)
    (fun q hq ↦ by
      dsimp only [step, pruneStep]; split_ifs
      · simp [xorBits]
      · rw [setEdgeBits_length]; simp [xorBits]
      · exact hq),
    Polynomial.eval_mul, Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
  exact Nat.mul_le_mul (by omega) (by omega)

private lemma pruneForestBits_adjMatrixPred (I : FinGraph) :
    adjMatrixPred I.1 (pruneForestBits I.1 (encodeFinGraph I)) := by
  have hinv : ∀ t, adjMatrixPred I.1 (iterUnary (fun q ↦ pruneStep q.1.1.1 q.1.1.2 q.2)
      (fun p ↦ initOddBits p.1 p.2) (I.1, encodeFinGraph I) t) := fun t ↦ by
    induction t with
    | zero => rw [iterUnary_zero]; exact initOddBits_adjMatrixPred (encodeFinGraph_adjMatrixPred I)
    | succ _ ih =>
      rw [iterUnary_succ]; dsimp only [pruneStep]; split_ifs
      · exact xorBits_adjMatrixPred (setEdgeBits_adjMatrixPred ih _ _ false)
          (extractPathBits_adjMatrixPred (setEdgeBits_adjMatrixPred ih _ _ false) _ _)
      · exact setEdgeBits_adjMatrixPred
          (xorBits_adjMatrixPred ih (extractPathBits_adjMatrixPred ih _ _)) _ _ true
      · exact ih
  exact hinv (I.1 * I.1)

private lemma one_le_length_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (huv : u ≠ v) : 1 ≤ p.length := by
  cases p with
  | nil => exact False.elim (huv rfl)
  | cons _ _ => simp

private lemma two_le_length_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ p.length := by
  cases p with
  | nil => exact False.elim (huv rfl)
  | cons h1 p1 =>
    cases p1 with
    | nil => exact False.elim (hnadj h1)
    | cons _ _ => simp

private lemma pruneForestBits_isPerfectForest (I : FinGraph)
    (hconn : I.2.Connected) (heven : Even I.1) :
    IsPerfectForest I.2 (graphOfBits I.1 (pruneForestBits I.1 (encodeFinGraph I))) := by
  let n := I.1; let G_bits := encodeFinGraph I
  have hG : adjMatrixPred n G_bits := encodeFinGraph_adjMatrixPred I
  have hGeq : graphOfBits n G_bits = I.2 := graphOfBits_encodeFinGraph I
  obtain ⟨hH0, hH0G, hH0odd⟩ := initOddBits_spec hG (hGeq ▸ hconn) heven
  let H : ℕ → List Bool := fun t ↦
    iterUnary (fun q ↦ pruneStep q.1.1.1 q.1.1.2 q.2) (fun p ↦ initOddBits p.1 p.2) (n, G_bits) t
  let m : ℕ → ℕ := fun t ↦ (graphOfBits n (H t)).edgeSet.ncard
  let findA := fun L ↦ findFirst (fun _ ↦ n * n) (fun q ↦ cyclePred q.1.1 q.1.2 q.2) (n, L)
  let findB := fun L ↦ findFirst (fun _ ↦ n * n) (fun q ↦ chordPred q.1.1 q.1.2.1 q.1.2.2 q.2)
    (n, G_bits, L)
  have hinv : ∀ t : ℕ, adjMatrixPred n (H t) ∧ graphOfBits n (H t) ≤ graphOfBits n G_bits ∧
      (∀ z : Fin n, Odd ((graphOfBits n (H t)).neighborSet z).ncard) ∧
      ((¬ findA (H t) < n * n ∧ ¬ findB (H t) < n * n) ∨ m t + t ≤ m 0) := by
    intro t; induction t with
    | zero =>
      have h0 : H 0 = initOddBits n G_bits := iterUnary_zero _ _ (n, G_bits)
      exact ⟨by rw [h0]; exact hH0, by rw [h0]; exact hH0G, by rw [h0]; exact hH0odd,
        Or.inr (by simp)⟩
    | succ t ih =>
      obtain ⟨hHt, hHtG, hHtOdd, hStop⟩ := ih
      have hstep_eq : H (t + 1) = pruneStep n G_bits (H t) := iterUnary_succ _ _ (n, G_bits) t
      by_cases hA : findA (H t) < n * n
      · have hm_le := hStop.resolve_left fun h ↦ h.1 hA
        have hPA := findFirst_lt_true (fun _ ↦ n * n) (fun q ↦ cyclePred q.1.1 q.1.2 q.2)
          (n, H t) hA
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hA
        let k := findA (H t)
        let u : Fin n := ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hA⟩
        let v : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
        have huv_idx : u.1 * n + v.1 = k := by dsimp only [u, v]; rw [mul_comm, Nat.div_add_mod]
        change cyclePred n (H t) k = true at hPA
        simp only [cyclePred, Bool.and_eq_true] at hPA
        rcases hPA with ⟨⟨huv_lt, hHk⟩, hreach_k⟩
        have huv_lt' : u.1 < v.1 := of_decide_eq_true huv_lt
        have huv_ne : u ≠ v := ne_of_lt huv_lt'
        let H' := setEdgeBits n (H t) u.1 v.1 false
        have hH' : adjMatrixPred n H' := setEdgeBits_adjMatrixPred hHt u.1 v.1 false
        have hG_H' : graphOfBits n H' = toggleEdge (graphOfBits n (H t)) u v := by
          ext x y; dsimp only [H']
          rw [graphOfBits_setEdgeBits_iff hHt huv_ne false, toggleEdge_adj_iff _ huv_ne]
          have hmem : (graphOfBits n (H t)).Adj u v :=
            (graphOfBits_adj_iff hHt u v).mpr (huv_idx ▸ hHk)
          by_cases h : s(x, y) = s(u, v)
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hmem, hmem.symm]
          · simp [h]
        have hreach_uv : (reachBits n H').getD (u.1 * n + v.1) false = true :=
          huv_idx.symm ▸ hreach_k
        obtain ⟨hP, _, p, hp_path, hp_edges⟩ :=
          extractPathBits_spec hH' ((reachBits_iff hH' u v).mp hreach_uv)
        have hNext : H (t + 1) = xorBits n H' (extractPathBits n u.1 v.1 H') := by
          rw [hstep_eq]; dsimp only [pruneStep]; simp [findA, hA, u, v, H', k]
        have hGeq' : graphOfBits n (H (t + 1)) = toggleWalk (graphOfBits n H') p := by
          rw [hNext]; exact graphOfBits_xorBits_eq_toggleWalk hH' hP p
            hp_path.isTrail.edges_nodup hp_edges
        have hH'G : graphOfBits n H' ≤ graphOfBits n G_bits := by
          rw [hG_H']
          exact toggleEdge_le hHtG (hHtG ((graphOfBits_adj_iff hHt u v).mpr (huv_idx ▸ hHk)))
        have hle_G : graphOfBits n (H (t + 1)) ≤ graphOfBits n G_bits := by
          rw [hGeq']; exact toggleWalk_le p hH'G hH'G
        have hodd_next : ∀ z : Fin n, Odd ((graphOfBits n (H (t + 1))).neighborSet z).ncard := by
          intro z
          classical
          have h1 := toggleWalk_ncard_neighborSet_mod_two (graphOfBits n H') p z
          have h2 := toggleEdge_ncard_neighborSet_mod_two (graphOfBits n (H t)) huv_ne z
          rw [← hGeq'] at h1; rw [← hG_H'] at h2
          have hz := Nat.odd_iff.mp (hHtOdd z)
          rw [Nat.odd_iff]
          by_cases hzu : z = u
          · rw [hzu] at h1 h2 hz ⊢
            simp only [↓reduceIte, huv_ne] at h1 h2; omega
          · by_cases hzv : z = v
            · rw [hzv] at h1 h2 hz ⊢
              simp only [huv_ne.symm, ↓reduceIte] at h1 h2; omega
            · simp only [hzu, hzv, ↓reduceIte] at h1 h2; omega
        have hcard1 : (graphOfBits n H').edgeSet.ncard + 1 = m t := by
          rw [hG_H']; exact toggleEdge_ncard_edgeSet_of_mem _ huv_ne
            ((graphOfBits_adj_iff hHt u v).mpr (huv_idx ▸ hHk))
        have hcard2 := toggleWalk_ncard_edgeSet_of_edges_subset (graphOfBits n H') p
          hp_path.isTrail.edges_nodup fun e he ↦ p.edges_subset_edgeSet he
        have hplen : 1 ≤ p.length := one_le_length_of_ne p huv_ne
        rw [← hGeq'] at hcard2
        dsimp only [m] at hm_le hcard1 ⊢
        refine ⟨by rw [hNext]; exact xorBits_adjMatrixPred hH' hP, hle_G, hodd_next,
          Or.inr (by omega)⟩
      · by_cases hB : findB (H t) < n * n
        · have hm_le := hStop.resolve_left fun h ↦ h.2 hB
          have hPB := findFirst_lt_true (fun _ ↦ n * n)
            (fun q ↦ chordPred q.1.1 q.1.2.1 q.1.2.2 q.2) (n, G_bits, H t) hB
          have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hB
          let k := findB (H t)
          let u : Fin n := ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hB⟩
          let v : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
          have huv_idx : u.1 * n + v.1 = k := by dsimp only [u, v]; rw [mul_comm, Nat.div_add_mod]
          change chordPred n G_bits (H t) k = true at hPB
          simp only [chordPred, Bool.and_eq_true, Bool.not_eq_true'] at hPB
          rcases hPB with ⟨⟨⟨huv_lt, hGk⟩, hnotHk⟩, hreach_k⟩
          have huv_lt' : u.1 < v.1 := of_decide_eq_true huv_lt
          have huv_ne : u ≠ v := ne_of_lt huv_lt'
          have hreach_uv : (reachBits n (H t)).getD (u.1 * n + v.1) false = true :=
            huv_idx.symm ▸ hreach_k
          obtain ⟨hP, _, p, hp_path, hp_edges⟩ :=
            extractPathBits_spec hHt ((reachBits_iff hHt u v).mp hreach_uv)
          have hNext : H (t + 1) =
              setEdgeBits n (xorBits n (H t) (extractPathBits n u.1 v.1 (H t))) u.1 v.1 true := by
            rw [hstep_eq]; dsimp only [pruneStep]; simp [findA, findB, hA, hB, u, v, k]
          let H_xor := xorBits n (H t) (extractPathBits n u.1 v.1 (H t))
          have hH_xor : adjMatrixPred n H_xor := xorBits_adjMatrixPred hHt hP
          have hGxor : graphOfBits n H_xor = toggleWalk (graphOfBits n (H t)) p :=
            graphOfBits_xorBits_eq_toggleWalk hHt hP p hp_path.isTrail.edges_nodup hp_edges
          have hnot_uv_H : ¬ (graphOfBits n (H t)).Adj u v := by
            rw [graphOfBits_adj_iff hHt u v, huv_idx, hnotHk]; exact Bool.false_ne_true
          have hnot_uv_xor : s(u, v) ∉ (graphOfBits n H_xor).edgeSet := by
            rw [SimpleGraph.mem_edgeSet, hGxor,
              toggleWalk_adj_iff_xor _ p hp_path.isTrail.edges_nodup]
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hnot_uv_H h
            · exact hnot_uv_H ((SimpleGraph.mem_edgeSet _).mp (p.edges_subset_edgeSet h))
          have hGeq' : graphOfBits n (H (t + 1)) = toggleEdge (graphOfBits n H_xor) u v := by
            rw [hNext]; ext x y
            rw [graphOfBits_setEdgeBits_iff hH_xor huv_ne true, toggleEdge_adj_iff _ huv_ne]
            have hnuv : ¬ (graphOfBits n H_xor).Adj u v := hnot_uv_xor
            have hnuv' : ¬ (graphOfBits n H_xor).Adj v u := fun h ↦ hnuv h.symm
            by_cases heq : s(x, y) = s(u, v)
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hnuv]
              · simp [hnuv']
            · simp [heq]
          have hGuv : (graphOfBits n G_bits).Adj u v :=
            (graphOfBits_adj_iff hG u v).mpr (huv_idx ▸ hGk)
          have hle_G : graphOfBits n (H (t + 1)) ≤ graphOfBits n G_bits := by
            rw [hGeq']; refine toggleEdge_le ?_ hGuv; rw [hGxor]; exact toggleWalk_le p hHtG hHtG
          have hodd_next : ∀ z : Fin n, Odd ((graphOfBits n (H (t + 1))).neighborSet z).ncard := by
            intro z
            classical
            have h1 := toggleEdge_ncard_neighborSet_mod_two (graphOfBits n H_xor) huv_ne z
            have h2 := toggleWalk_ncard_neighborSet_mod_two (graphOfBits n (H t)) p z
            rw [← hGeq'] at h1; rw [← hGxor] at h2
            have hz := Nat.odd_iff.mp (hHtOdd z)
            rw [Nat.odd_iff]
            by_cases hzu : z = u
            · rw [hzu] at h1 h2 hz ⊢
              simp only [↓reduceIte, huv_ne] at h1 h2; omega
            · by_cases hzv : z = v
              · rw [hzv] at h1 h2 hz ⊢
                simp only [huv_ne.symm, ↓reduceIte] at h1 h2; omega
              · simp only [hzu, hzv, ↓reduceIte] at h1 h2; omega
          have hcard1 := toggleWalk_ncard_edgeSet_of_edges_subset (graphOfBits n (H t)) p
            hp_path.isTrail.edges_nodup fun e he ↦ p.edges_subset_edgeSet he
          have hcard2 :=
            toggleEdge_ncard_edgeSet_of_notMem (graphOfBits n H_xor) huv_ne hnot_uv_xor
          have hplen : 2 ≤ p.length := two_le_length_of_not_adj p huv_ne hnot_uv_H
          rw [← hGxor] at hcard1; rw [← hGeq'] at hcard2
          dsimp only [m] at hm_le ⊢
          refine ⟨by rw [hNext]; exact setEdgeBits_adjMatrixPred hH_xor u.1 v.1 true,
            hle_G, hodd_next, Or.inr (by omega)⟩
        · have hEq : H (t + 1) = H t := by
            rw [hstep_eq]; dsimp only [pruneStep]; simp [findA, findB, hA, hB]
          rw [hEq]; exact ⟨hHt, hHtG, hHtOdd, Or.inl ⟨hA, hB⟩⟩
  obtain ⟨hHn, hHnG, hHnOdd, hStop⟩ := hinv (n * n)
  change IsPerfectForest I.2 (graphOfBits n (H (n * n)))
  have hm0_lt : m 0 < n * n := by
    classical
    have hn_pos : 0 < n := by simpa [n] using Fintype.card_pos_iff.mpr hconn.nonempty
    have hsub : (graphOfBits n (H 0)).edgeFinset ⊆
        Finset.univ.offDiag.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
      intro e he; rcases e with ⟨a, b⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _,
          (graphOfBits n (H 0)).ne_of_adj (by simpa using he)⟩, rfl⟩
    have hcard_e : m 0 = (graphOfBits n (H 0)).edgeFinset.card := by
      simp only [m, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hoff : (Finset.univ : Finset (Fin n)).offDiag.card = n * n - n := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hsub_lt : n * n - n < n * n := Nat.sub_lt (Nat.mul_pos hn_pos hn_pos) hn_pos
    rw [hoff] at hle; omega
  have hIdle := hStop.resolve_right (by omega)
  have hNoA := findFirst_eq_bound_imp (fun _ ↦ n * n) (fun q ↦ cyclePred q.1.1 q.1.2 q.2)
    (n, H (n * n)) hIdle.1
  have hNoB := findFirst_eq_bound_imp (fun _ ↦ n * n)
    (fun q ↦ chordPred q.1.1 q.1.2.1 q.1.2.2 q.2) (n, G_bits, H (n * n)) hIdle.2
  rw [← hGeq]; refine isPerfectForest_iff.mpr ⟨hHnG, ?_, ?_, hHnOdd⟩
  · rw [SimpleGraph.IsAcyclic]; intro x c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ y _ hadj q =>
      obtain ⟨a, b, hab, hsab⟩ := orderedPair_of_ne hadj.ne
      have hidx : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
      have hnodup := hc.edges_nodup
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hreach_q : (graphOfBits n (setEdgeBits n (H (n * n)) a.1 b.1 false)).Reachable y x :=
        walk_transfer_of_edges q fun c d hcd ↦ by
          rw [graphOfBits_setEdgeBits_iff hHn (ne_of_lt hab) false]
          split_ifs with heq
          · exact False.elim (hnodup.1 (hsab ▸ heq ▸ hcd))
          · exact q.edges_subset_edgeSet hcd
      have hreach_ab : (graphOfBits n (setEdgeBits n (H (n * n)) a.1 b.1 false)).Reachable a b := by
        rcases Sym2.eq_iff.mp hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_q.symm
        · exact hreach_q
      have hH_idx : (H (n * n)).getD (a.1 * n + b.1) false = true := by
        rw [← graphOfBits_adj_iff hHn a b, ← SimpleGraph.mem_edgeSet, hsab]; exact hadj
      have hrc := (reachBits_iff (setEdgeBits_adjMatrixPred hHn a.1 b.1 false) a b).mpr hreach_ab
      have hb_lt : b.1 < n := b.2
      have htr : cyclePred n (H (n * n)) (a.1 * n + b.1) = true := by
        dsimp only [cyclePred]
        simp only [div_mul_add hb_lt, mod_mul_add hb_lt, hH_idx, hrc]
        simp [hab]
      have hf := hNoA (a.1 * n + b.1) hidx
      rw [hf] at htr; cases htr
  · intro u v hreach hadjG; by_contra hnotH
    obtain ⟨a, b, hab, hsab⟩ := orderedPair_of_ne ((graphOfBits n G_bits).ne_of_adj hadjG)
    have hidx : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
    have hG_idx : G_bits.getD (a.1 * n + b.1) false = true := by
      rw [← graphOfBits_adj_iff hG a b, ← SimpleGraph.mem_edgeSet, hsab]; exact hadjG
    have hH_idx : (H (n * n)).getD (a.1 * n + b.1) false = false := by
      rw [Bool.eq_false_iff, ne_eq, ← graphOfBits_adj_iff hHn a b, ← SimpleGraph.mem_edgeSet, hsab]
      exact hnotH
    have hreach_ab : (graphOfBits n (H (n * n))).Reachable a b := by
      rcases Sym2.eq_iff.mp hsab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach
      · exact hreach.symm
    have hrc := (reachBits_iff hHn a b).mpr hreach_ab
    have hb_lt : b.1 < n := b.2
    have htr : chordPred n G_bits (H (n * n)) (a.1 * n + b.1) = true := by
      dsimp only [chordPred]
      simp only [div_mul_add hb_lt, mod_mul_add hb_lt, hG_idx, hH_idx, hrc]
      simp [hab]
    have hf := hNoB (a.1 * n + b.1) hidx
    rw [hf] at htr; cases htr

/-- **Perfect Forest Theorem (algorithmic form)**: there exists a deterministic polynomial-time
function `computePerfectForest : SimpleGraph.FinGraph → SimpleGraph.FinGraph` under
`SimpleGraph.encodeFinGraph` that preserves vertex counts and outputs a spanning perfect forest for
every connected finite graph of even order. -/
theorem exists_computableInPolyTime_perfectForest :
    ∃ computePerfectForest : SimpleGraph.FinGraph → SimpleGraph.FinGraph,
      Computability.ComputableInPolyTime
        SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph computePerfectForest ∧
      ∀ I : SimpleGraph.FinGraph, ∃ h : (computePerfectForest I).1 = I.1,
        I.2.Connected → Even I.1 →
          IsPerfectForest I.2 (h ▸ (computePerfectForest I).2) := by
  let f : FinGraph → FinGraph :=
    fun I ↦ ⟨I.1, graphOfBits I.1 (pruneForestBits I.1 (encodeFinGraph I))⟩
  have hcard : ComputableInPolyTime encodeFinGraph unaryUnit (fun I : FinGraph ↦ I.1) :=
    ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
      fun I ↦ by dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]
  have hid : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  refine ⟨f, of_encode_eq ?_, fun I ↦ ⟨rfl, fun hc he ↦ pruneForestBits_isPerfectForest I hc he⟩⟩
  exact ((hcard.prodMk hid).comp pruneForestBits_poly).of_eq fun I ↦
    (encodeFinGraph_graphOfBits (pruneForestBits_adjMatrixPred I)).symm

/-- Uncast graph-valued variant of `exists_computableInPolyTime_perfectForest`. -/
theorem exists_computableInPolyTime_perfectForest_graph :
    ∃ computePerfectForest : (I : SimpleGraph.FinGraph) → SimpleGraph (Fin I.1),
      Computability.ComputableInPolyTime
        SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
        (fun I ↦ ⟨I.1, computePerfectForest I⟩) ∧
      ∀ I : SimpleGraph.FinGraph, I.2.Connected → Even I.1 →
        IsPerfectForest I.2 (computePerfectForest I) := by
  let f : (I : FinGraph) → SimpleGraph (Fin I.1) :=
    fun I ↦ graphOfBits I.1 (pruneForestBits I.1 (encodeFinGraph I))
  have hcard : ComputableInPolyTime encodeFinGraph unaryUnit (fun I : FinGraph ↦ I.1) :=
    ((computableInPolyTime_length encodeFinGraph).comp computableInPolyTime_isqrt_unary).of_eq
      fun I ↦ by dsimp only [Function.comp_apply]; rw [length_encodeFinGraph, Nat.sqrt_eq]
  have hid : ComputableInPolyTime encodeFinGraph (id : List Bool → List Bool) encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  refine ⟨f, of_encode_eq ?_, fun I hc he ↦ pruneForestBits_isPerfectForest I hc he⟩
  exact ((hcard.prodMk hid).comp pruneForestBits_poly).of_eq fun I ↦
    (encodeFinGraph_graphOfBits (pruneForestBits_adjMatrixPred I)).symm

end PerfectForestAlgorithm

end Papers.arxiv_2510_00149
