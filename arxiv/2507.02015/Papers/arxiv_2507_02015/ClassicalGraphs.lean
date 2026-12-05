module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02015.ExtremalGraphs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Classical Graph Families: Pairwise Procedure, Paths, Cycles, Stars, Wheels, and Petersen

This module formalizes Section 3 (*On certain classical graphs*, L370--486) of Johan Kok,
*Marcello's completion of graphs* (`arXiv:2507.02015`,
`Rev5-Marcello_s_completion_of_Graph_Revised.tex`): the pairwise summation `\mathcal{P}`-procedure
Claim (`\label{clm5}`, L402--409), Lemma 1 (`\label{lem1}`, `P_2..P_7`), Corollary 4
(`\label{cor4}`, pearled complete graphs), Proposition 4 (`\label{prop4}`, general path upper
bound via `P_6`-pearling) and the spanning-path remark (`L456`), Lemma 2 (`\label{lem2}`,
`C_3..C_7`), and the four-part Claim (`L468--486`) on Hamiltonian graphs, stars, wheels, and the
Petersen graph.

## Main declarations

* `pairwiseReduceStep`, `pairwiseReduceIter`, `exists_dyadic_bracket`, `claim_pairwise_procedure`:
  pairwise `\mathcal{P}`-procedure braced-iteration count (`\label{clm5}`, L402--409).
* `lemma1_pathGraph`: Lemma 1 (`\label{lem1}`, L412--421) for `P_2..P_7`.
* `corollary4_pearled_complete`: Corollary 4 (`\label{cor4}`, L425--430).
* `proposition4_pathGraph`, `proposition4_pathGraph_sharp`, `remark_hamiltonian_path`:
  Proposition 4 (`\label{prop4}`, L440--455) and spanning-path bound (`L456`).
* `lemma2_cycleGraph`: Lemma 2 (`\label{lem2}`, L461--466) for `C_3..C_7`.
* `claim_hamiltonian`, `claim_starGraph`, `claim_wheelGraph`, `claim_petersenGraph`: Claim
  (`L468--486`) for Hamiltonian graphs, stars, wheels, and the Petersen graph.

## Formalization Notes

None in this module (in Proposition 4, L443 prints `\lfloor n/6 \rfloor + (n - \lfloor n/6
\rfloor) = 2^{ex} + k` with `\ell = n` so `ex + 2 = \lceil \log_2 n \rceil + 1`; we prove both
this bound `proposition4_pathGraph` and the sharper `\lceil \log_2 \lceil n/6 \rceil \rceil + 1`
bound `proposition4_pathGraph_sharp` from the `\lceil n/6 \rceil`-block pearling construction).
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph
open scoped Papers.arxiv_2507_02015

section PairwiseProcedure

/-- One braced iteration of the pairwise `\mathcal{P}`-procedure on a list: adjacent pairs are
summed from left to right, leaving an odd trailing element unchanged. -/
def pairwiseReduceStep {α : Type*} [Add α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => (x + y) :: pairwiseReduceStep xs

/-- `t` braced iterations of the pairwise `\mathcal{P}`-procedure. -/
def pairwiseReduceIter {α : Type*} [Add α] : ℕ → List α → List α
  | 0, xs => xs
  | t + 1, xs => pairwiseReduceIter t (pairwiseReduceStep xs)

/-- One braced iteration preserves the total sum of the list. -/
theorem pairwiseReduceStep_sum {α : Type*} [AddMonoid α] (xs : List α) :
    (pairwiseReduceStep xs).sum = xs.sum := by
  induction xs using pairwiseReduceStep.induct with
  | case1 => rfl
  | case2 x => simp [pairwiseReduceStep]
  | case3 x y xs ih => simp [pairwiseReduceStep, ih, add_assoc]

/-- `t` braced iterations preserve the total sum of the list. -/
theorem pairwiseReduceIter_sum {α : Type*} [AddMonoid α] (t : ℕ) (xs : List α) :
    (pairwiseReduceIter t xs).sum = xs.sum := by
  induction t generalizing xs with
  | zero => rfl
  | succ t ih => simp [pairwiseReduceIter, ih, pairwiseReduceStep_sum]

/-- Length after one braced iteration is `(xs.length + 1) / 2`. -/
theorem pairwiseReduceStep_length {α : Type*} [Add α] (xs : List α) :
    (pairwiseReduceStep xs).length = (xs.length + 1) / 2 := by
  induction xs using pairwiseReduceStep.induct with
  | case1 => simp [pairwiseReduceStep]
  | case2 x => simp [pairwiseReduceStep]
  | case3 x y xs ih =>
    simp only [pairwiseReduceStep, List.length_cons, ih]
    omega

/-- Length after `t` braced iterations is `(xs.length + 2^t - 1) / 2^t`. -/
theorem pairwiseReduceIter_length {α : Type*} [Add α] (t : ℕ) (xs : List α) :
    (pairwiseReduceIter t xs).length = (xs.length + 2 ^ t - 1) / 2 ^ t := by
  induction t generalizing xs with
  | zero => simp [pairwiseReduceIter]
  | succ t ih =>
    rw [pairwiseReduceIter, ih, pairwiseReduceStep_length]
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    have hdiv : ((xs.length + 1) / 2 + 2 ^ t - 1) / 2 ^ t =
        (xs.length + 1 + 2 * (2 ^ t - 1)) / (2 * 2 ^ t) := by
      rw [← Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hdiv, show 2 ^ (t + 1) = 2 * 2 ^ t by ring]
    congr 1
    omega

/-- Existence and minimality of the dyadic bracket (`\label{clm5}`, L402--404): every integer
`\ell ≥ 2` admits a unique exponent `ex` and integer `k ≥ 1` with `2^{ex} + k = \ell` and
`\ell ≤ 2^{ex + 1}`, where `ex` is minimal. -/
theorem exists_dyadic_bracket {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (ex k : ℕ), 1 ≤ k ∧ 2 ^ ex + k = ℓ ∧ ℓ ≤ 2 ^ (ex + 1) ∧
      ∀ ex' < ex, ¬ ℓ ≤ 2 ^ (ex' + 1) := by
  refine ⟨Nat.log 2 (ℓ - 1), ℓ - 2 ^ Nat.log 2 (ℓ - 1), ?_, ?_, ?_, ?_⟩
  · have hpow : 2 ^ Nat.log 2 (ℓ - 1) ≤ ℓ - 1 :=
      Nat.pow_log_le_self 2 (by omega : ℓ - 1 ≠ 0)
    omega
  · have hpow : 2 ^ Nat.log 2 (ℓ - 1) ≤ ℓ - 1 :=
      Nat.pow_log_le_self 2 (by omega : ℓ - 1 ≠ 0)
    omega
  · have hlt : ℓ - 1 < 2 ^ (Nat.log 2 (ℓ - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ℓ - 1)
    omega
  · intro ex' hex' hle
    have hpow : 2 ^ Nat.log 2 (ℓ - 1) ≤ ℓ - 1 :=
      Nat.pow_log_le_self 2 (by omega : ℓ - 1 ≠ 0)
    have hmono : 2 ^ (ex' + 1) ≤ 2 ^ Nat.log 2 (ℓ - 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega

/-- Pairwise `\mathcal{P}`-procedure Claim (`\label{clm5}`, L402--409): for a list of length
`\ell` bounded by `2^{ex} + 1 ≤ \ell ≤ 2^{ex + 1}`, `t = ex + 1` braced iterations are both
sufficient and necessary to reduce the list to a single element equal to `xs.sum`. -/
theorem claim_pairwise_procedure {α : Type*} [AddMonoid α] (xs : List α)
    (ex : ℕ) (hlow : 2 ^ ex + 1 ≤ xs.length) (hhigh : xs.length ≤ 2 ^ (ex + 1)) :
    (pairwiseReduceIter (ex + 1) xs).length = 1 ∧
      pairwiseReduceIter (ex + 1) xs = [xs.sum] ∧
      ∀ t ≤ ex, 2 ≤ (pairwiseReduceIter t xs).length := by
  have hlen : (pairwiseReduceIter (ex + 1) xs).length = 1 := by
    rw [pairwiseReduceIter_length]
    have hp : 0 < 2 ^ (ex + 1) := Nat.two_pow_pos (ex + 1)
    have hpow : 2 ^ (ex + 1) = 2 * 2 ^ ex := by ring
    have hlo : 1 ≤ (xs.length + 2 ^ (ex + 1) - 1) / 2 ^ (ex + 1) :=
      Nat.le_div_iff_mul_le hp |>.mpr (by omega)
    have hhi : (xs.length + 2 ^ (ex + 1) - 1) / 2 ^ (ex + 1) < 2 :=
      Nat.div_lt_iff_lt_mul hp |>.mpr (by omega)
    omega
  refine ⟨hlen, ?_, ?_⟩
  · rcases List.length_eq_one_iff.mp hlen with ⟨s, hs⟩
    have hsum := pairwiseReduceIter_sum (ex + 1) xs
    rw [hs, List.sum_singleton] at hsum
    rw [hs, hsum]
  · intro t ht
    rw [pairwiseReduceIter_length]
    have hp : 0 < 2 ^ t := Nat.two_pow_pos t
    have hmono : 2 ^ t ≤ 2 ^ ex := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht
    exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

end PairwiseProcedure

section PathsAndPearls

private lemma marcelloNumber_pathGraph_three : marcelloNumber (pathGraph 3) = 1 := by
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
  · have h1 : MarcelloGlobalStep (pathGraph 3) ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with | 0 => {2} | _ => ∅) ?_ ?_ ?_
      · rintro v ⟨w, hw⟩; fin_cases v <;> simp at hw; decide
      · intro v; fin_cases v <;> decide
      · intro x y hne; fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have hadj : (pathGraph 3).Adj 0 2 := h ▸ (by decide : (0 : Fin 3) ≠ 2)
    exact absurd hadj (by decide)

private lemma marcelloNumber_pathGraph_four : marcelloNumber (pathGraph 4) = 1 := by
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
  · have h1 : MarcelloGlobalStep (pathGraph 4) ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with | 0 => {2} | 1 => {3} | 2 => {0} | 3 => {0}) ?_ ?_ ?_
      · intro v _; fin_cases v <;> decide
      · intro v; fin_cases v <;> decide
      · intro x y hne; fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have hadj : (pathGraph 4).Adj 0 2 := h ▸ (by decide : (0 : Fin 4) ≠ 2)
    exact absurd hadj (by decide)

private lemma marcelloNumber_pathGraph_five : marcelloNumber (pathGraph 5) = 1 := by
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
  · have h1 : MarcelloGlobalStep (pathGraph 5) ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ match v with
          | 0 => {2}
          | 1 => {3, 4}
          | 2 => {4}
          | 3 => {0}
          | 4 => {0}) ?_ ?_ ?_
      · intro v _; fin_cases v <;> decide
      · intro v; fin_cases v <;> decide
      · intro x y hne; fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have hadj : (pathGraph 5).Adj 0 2 := h ▸ (by decide : (0 : Fin 5) ≠ 2)
    exact absurd hadj (by decide)

private lemma marcelloNumber_pathGraph_seven : marcelloNumber (pathGraph 7) = 2 := by
  refine le_antisymm ?_ ?_
  · let e : pathGraph 6 ⊕g (⊤ : SimpleGraph (Fin 1)) ≃g
        (pathGraph 7).deleteEdges {s((5 : Fin 7), (6 : Fin 7))} :=
      { toFun := fun x ↦ match x with
          | .inl i => i.castSucc
          | .inr _ => 6
        invFun := fun y ↦ if hy : y.1 < 6 then .inl ⟨y.1, hy⟩ else .inr 0
        left_inv := fun x ↦ by
          rcases x with i | j
          · simp
          · obtain rfl := Subsingleton.elim j 0; simp
        right_inv := fun y ↦ by
          dsimp only
          split_ifs with hlt
          · ext; rfl
          · ext; dsimp only; omega
        map_rel_iff' := by
          intro x y
          rcases x with i | j <;> rcases y with i' | j'
          · simp only [SimpleGraph.sum_adj_inl, pathGraph_adj, SimpleGraph.deleteEdges_adj,
              Equiv.coe_fn_mk, Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc]
            change (i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1) ∧
              ¬((i.1 = 5 ∧ i'.1 = 6) ∨ (i.1 = 6 ∧ i'.1 = 5)) ↔ i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1
            omega
          · obtain rfl := Subsingleton.elim j' 0
            simp [SimpleGraph.deleteEdges_adj, pathGraph_adj, Fin.ext_iff]
            omega
          · obtain rfl := Subsingleton.elim j 0
            simp [SimpleGraph.deleteEdges_adj, pathGraph_adj, Fin.ext_iff]
            omega
          · obtain rfl := Subsingleton.elim j 0
            obtain rfl := Subsingleton.elim j' 0
            simp }
    have hsub : (pathGraph 7).deleteEdges {s((5 : Fin 7), (6 : Fin 7))} ≤ pathGraph 7 :=
      SimpleGraph.deleteEdges_le _
    have hle_sum : marcelloNumber (pathGraph 7) ≤
        marcelloNumber (pathGraph 6 ⊕g (⊤ : SimpleGraph (Fin 1))) := by
      rw [Iso.marcelloNumber_eq e]
      exact marcelloNumber_mono hsub
    have hcor := corollary2_sum (pathGraph 6) (⊤ : SimpleGraph (Fin 1))
      (by rw [Nat.card_sum, Nat.card_fin 6, Nat.card_fin 1]; decide)
    rw [fig1_pathGraph_six_marcelloNumber, marcelloNumber_top] at hcor
    have h2 : (1 : ℕ∞) + 1 = 2 := by norm_num
    exact hle_sum.trans (h2 ▸ hcor)
  · refine corollary1_two_le_of_lt ?_
    have hnonuniv : ∀ v : Fin 7, (pathGraph 7).degree v < Fintype.card (Fin 7) - 1 := fun v ↦ by
      fin_cases v <;> decide
    rw [obs_three_times_edges hnonuniv]
    have he : (pathGraph 7).edgeFinset.card = 6 := by
      have hs := (pathGraph 7).sum_degrees_eq_twice_card_edges
      have h12 : (∑ v : Fin 7, (pathGraph 7).degree v) = 12 := by decide
      omega
    have hc : Fintype.card (Fin 7) * (Fintype.card (Fin 7) - 1) / 2 = 21 := by decide
    omega

/-- Lemma 1 (`\label{lem1}`, L412--421): `\varpi(P_2) = 0`, `\varpi(P_i) = 1` for
`i = 3, 4, 5, 6`, and `\varpi(P_7) = 2`. -/
theorem lemma1_pathGraph :
    marcelloNumber (pathGraph 2) = 0 ∧
    marcelloNumber (pathGraph 3) = 1 ∧
    marcelloNumber (pathGraph 4) = 1 ∧
    marcelloNumber (pathGraph 5) = 1 ∧
    marcelloNumber (pathGraph 6) = 1 ∧
    marcelloNumber (pathGraph 7) = 2 :=
  ⟨by rw [SimpleGraph.pathGraph_two_eq_top, marcelloNumber_top],
   marcelloNumber_pathGraph_three,
   marcelloNumber_pathGraph_four,
   marcelloNumber_pathGraph_five,
   fig1_pathGraph_six_marcelloNumber,
   marcelloNumber_pathGraph_seven⟩

/-- Corollary 4 (`\label{cor4}`, L425--430): any graph `G` on `V ⊕ W` obtained by pearling
`K_V` and `K_W` (`(⊤ ⊕g ⊤) ≤ G` and `G ≠ ⊤`) has `\varpi(G) = 1`. -/
theorem corollary4_pearled_complete {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph (V ⊕ W)} (hpearled : (⊤ : SimpleGraph V) ⊕g (⊤ : SimpleGraph W) ≤ G)
    (hne_top : G ≠ ⊤) (h1 : 1 ≤ Nat.card V) (h2 : 1 ≤ Nat.card W)
    (h3 : 3 ≤ Nat.card V + Nat.card W) :
    marcelloNumber G = 1 :=
  le_antisymm ((marcelloNumber_mono hpearled).trans_eq (theorem2_top_sum_top h1 h2 h3))
    (one_le_marcelloNumber_of_ne_top hne_top)

private lemma marcelloNumber_pathGraph_le_six (k : ℕ) (hk : k ≤ 6) :
    marcelloNumber (pathGraph k) ≤ 1 := by
  interval_cases k
  · have htop : pathGraph 0 = ⊤ := by ext x; exact x.elim0
    rw [htop, marcelloNumber_top]; exact zero_le
  · have htop : pathGraph 1 = ⊤ := by ext x y; fin_cases x; fin_cases y; simp
    rw [htop, marcelloNumber_top]; exact zero_le
  · rw [SimpleGraph.pathGraph_two_eq_top, marcelloNumber_top]; exact zero_le
  · rw [marcelloNumber_pathGraph_three]
  · rw [marcelloNumber_pathGraph_four]
  · rw [marcelloNumber_pathGraph_five]
  · rw [fig1_pathGraph_six_marcelloNumber]

private lemma marcelloNumber_pathGraph_split {a b : ℕ} :
    marcelloNumber (pathGraph (a + b)) ≤
      max (marcelloNumber (pathGraph a)) (marcelloNumber (pathGraph b)) + 1 := by
  by_cases hab3 : 3 ≤ a + b
  · let del : Set (Sym2 (Fin (a + b))) :=
      if h : 0 < a ∧ 0 < b then {s((⟨a - 1, by omega⟩ : Fin (a + b)), ⟨a, by omega⟩)} else ∅
    let e : pathGraph a ⊕g pathGraph b ≃g (pathGraph (a + b)).deleteEdges del :=
      { toFun := fun x ↦ match x with
          | .inl i => ⟨i.1, by omega⟩
          | .inr j => ⟨a + j.1, by omega⟩
        invFun := fun y ↦ if hy : y.1 < a then .inl ⟨y.1, hy⟩ else .inr ⟨y.1 - a, by omega⟩
        left_inv := fun x ↦ by
          rcases x with i | j
          · simp
          · have hlt : ¬(a + j.1 < a) := by omega
            simp [hlt]
        right_inv := fun y ↦ by
          dsimp only
          split_ifs with hlt
          · ext; rfl
          · ext; dsimp only; omega
        map_rel_iff' := by
          intro x y
          rcases x with i | j <;> rcases y with i' | j'
          · simp only [SimpleGraph.sum_adj_inl, pathGraph_adj, SimpleGraph.deleteEdges_adj,
              Equiv.coe_fn_mk, del]
            by_cases hpos : 0 < a ∧ 0 < b
            · rw [dite_eq_left hpos]
              simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
              omega
            · rw [dite_eq_right hpos]
              simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true]
          · simp only [SimpleGraph.not_adj_sum_inl_inr, SimpleGraph.deleteEdges_adj,
              pathGraph_adj, Equiv.coe_fn_mk, del]
            by_cases hpos : 0 < a ∧ 0 < b
            · rw [dite_eq_left hpos]
              simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
              rcases hpos with ⟨ha, _⟩; have hi := i.isLt; have hj := j'.isLt
              exact ⟨fun ⟨h1, h2⟩ ↦ by simp only [not_or, not_and] at h2; omega, False.elim⟩
            · rcases Nat.eq_zero_or_pos a with rfl | ha
              · exact i.elim0
              · rcases Nat.eq_zero_or_pos b with rfl | hb
                · exact j'.elim0
                · exact absurd ⟨ha, hb⟩ hpos
          · rw [SimpleGraph.adj_comm (G := pathGraph a ⊕g pathGraph b),
              SimpleGraph.adj_comm (G := (pathGraph (a + b)).deleteEdges del)]
            simp only [SimpleGraph.not_adj_sum_inl_inr, SimpleGraph.deleteEdges_adj,
              pathGraph_adj, Equiv.coe_fn_mk, del]
            by_cases hpos : 0 < a ∧ 0 < b
            · rw [dite_eq_left hpos]
              simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
              rcases hpos with ⟨ha, _⟩; have hi := i'.isLt; have hj := j.isLt
              exact ⟨fun ⟨h1, h2⟩ ↦ by simp only [not_or, not_and] at h2; omega, False.elim⟩
            · rcases Nat.eq_zero_or_pos a with rfl | ha
              · exact i'.elim0
              · rcases Nat.eq_zero_or_pos b with rfl | hb
                · exact j.elim0
                · exact absurd ⟨ha, hb⟩ hpos
          · simp only [SimpleGraph.sum_adj_inr, pathGraph_adj, SimpleGraph.deleteEdges_adj,
              Equiv.coe_fn_mk, del]
            by_cases hpos : 0 < a ∧ 0 < b
            · rw [dite_eq_left hpos]
              simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
              omega
            · rw [dite_eq_right hpos]
              simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true]
              omega }
    have hle_sum : marcelloNumber (pathGraph (a + b)) ≤
        marcelloNumber (pathGraph a ⊕g pathGraph b) := by
      rw [Iso.marcelloNumber_eq e]
      exact marcelloNumber_mono (SimpleGraph.deleteEdges_le _)
    have hcor := corollary2_sum (pathGraph a) (pathGraph b)
      (by rw [Nat.card_sum, Nat.card_fin a, Nat.card_fin b]; omega)
    have hmax : max (marcelloNumber (pathGraph a) + 1) (marcelloNumber (pathGraph b) + 1) =
        max (marcelloNumber (pathGraph a)) (marcelloNumber (pathGraph b)) + 1 := by
      rcases le_total (marcelloNumber (pathGraph a)) (marcelloNumber (pathGraph b)) with h | h
      · rw [max_eq_right h, max_eq_right (by gcongr)]
      · rw [max_eq_left h, max_eq_left (by gcongr)]
    exact hle_sum.trans (hmax ▸ hcor)
  · have h0 : marcelloNumber (pathGraph (a + b)) = 0 := by
      have hle2 : a + b ≤ 2 := by omega
      interval_cases (a + b)
      · have htop : pathGraph 0 = ⊤ := by ext x; exact x.elim0
        rw [htop, marcelloNumber_top]
      · have htop : pathGraph 1 = ⊤ := by ext x y; fin_cases x; fin_cases y; simp
        rw [htop, marcelloNumber_top]
      · rw [SimpleGraph.pathGraph_two_eq_top, marcelloNumber_top]
    rw [h0]
    exact zero_le

private lemma marcelloNumber_pathGraph_le_six_mul_pow (t : ℕ) :
    ∀ n : ℕ, n ≤ 6 * 2 ^ t → marcelloNumber (pathGraph n) ≤ ((t + 1 : ℕ) : ℕ∞) := by
  induction t with
  | zero =>
    intro n hn
    simpa using marcelloNumber_pathGraph_le_six n (by simpa using hn)
  | succ t ih =>
    intro n hn
    by_cases hle_half : n ≤ 6 * 2 ^ t
    · exact (ih n hle_half).trans (by norm_cast; omega)
    · have hsplit : n = 6 * 2 ^ t + (n - 6 * 2 ^ t) := by omega
      have hrem : n - 6 * 2 ^ t ≤ 6 * 2 ^ t := by
        have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
        omega
      rw [hsplit]
      refine marcelloNumber_pathGraph_split.trans ?_
      have h1 := ih (6 * 2 ^ t) le_rfl
      have h2 := ih (n - 6 * 2 ^ t) hrem
      have hmax : max (marcelloNumber (pathGraph (6 * 2 ^ t)))
          (marcelloNumber (pathGraph (n - 6 * 2 ^ t))) ≤ ((t + 1 : ℕ) : ℕ∞) :=
        max_le h1 h2
      calc max (marcelloNumber (pathGraph (6 * 2 ^ t)))
            (marcelloNumber (pathGraph (n - 6 * 2 ^ t))) + 1
          ≤ ((t + 1 : ℕ) : ℕ∞) + 1 := by gcongr
        _ = ((t + 1 + 1 : ℕ) : ℕ∞) := by norm_cast

/-- Sharper `P_6`-pearling bound for Proposition 4: for every `n ≥ 1`,
`\varpi(P_n) ≤ \lceil \log_2 \lceil n / 6 \rceil \rceil + 1`. -/
theorem proposition4_pathGraph_sharp (n : ℕ) :
    marcelloNumber (pathGraph n) ≤ ((Nat.clog 2 ((n + 5) / 6) + 1 : ℕ) : ℕ∞) := by
  refine marcelloNumber_pathGraph_le_six_mul_pow (Nat.clog 2 ((n + 5) / 6)) n ?_
  have hclog := Nat.le_pow_clog (show 1 < 2 by decide) ((n + 5) / 6)
  omega

/-- Proposition 4 (`\label{prop4}`, L440--455): for `2^{ex} + k = n` with `1 ≤ k ≤ 2^{ex}`,
`\varpi(P_n) ≤ ex + 2`. -/
theorem proposition4_pathGraph {n ex k : ℕ} (hpow : 2 ^ ex + k = n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ ex) :
    marcelloNumber (pathGraph n) ≤ ((ex + 2 : ℕ) : ℕ∞) := by
  refine (proposition4_pathGraph_sharp n).trans ?_
  norm_cast
  have hhigh : n ≤ 2 ^ (ex + 1) := by
    have hp : 2 ^ (ex + 1) = 2 ^ ex + 2 ^ ex := by ring
    omega
  have hle_n : (n + 5) / 6 ≤ n := by omega
  have hclog_mono : Nat.clog 2 ((n + 5) / 6) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hle_n
  have hclog_le : Nat.clog 2 n ≤ ex + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hhigh
  omega

/-- Spanning-path remark (`L456`): if `G` on `V` contains a Hamiltonian path `P_n`
(`pathGraph (Fintype.card V) ⊑ G`), then `\varpi(G) ≤ \varpi(P_n)`. -/
theorem remark_hamiltonian_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpath : pathGraph (Fintype.card V) ⊑ G) :
    marcelloNumber G ≤ marcelloNumber (pathGraph (Fintype.card V)) := by
  obtain ⟨f⟩ := hpath
  let e : V ≃ Fin (Fintype.card V) := (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩)).symm
  let H : SimpleGraph V := (pathGraph (Fintype.card V)).comap e
  have hle : H ≤ G := by
    intro u v huv
    have huv' : G.Adj (f (e u)) (f (e v)) := f.toHom.map_adj huv
    have hfe : ∀ w : V, f (e w) = w := fun w ↦
      (Equiv.ofBijective f _).apply_symm_apply w
    rwa [hfe u, hfe v] at huv'
  have hiso : H ≃g pathGraph (Fintype.card V) := ⟨e, Iff.rfl⟩
  rw [← Iso.marcelloNumber_eq hiso]
  exact marcelloNumber_mono hle

end PathsAndPearls

section CyclesAndSpecialGraphs

private lemma marcelloNumber_cycleGraph_le_pathGraph (n : ℕ) :
    marcelloNumber (cycleGraph n) ≤ marcelloNumber (pathGraph n) :=
  marcelloNumber_mono SimpleGraph.pathGraph_le_cycleGraph

private lemma marcelloNumber_cycleGraph_seven : marcelloNumber (cycleGraph 7) = 1 := by
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
  · have h1 : MarcelloGlobalStep (cycleGraph 7) ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap
        (fun v ↦ {v + 2, v + 3}) ?_ ?_ ?_
      · intro v _
        rw [SimpleGraph.cycleGraph_degree_three_le]
        decide
      · intro v
        rw [SimpleGraph.cycleGraph_degree_three_le]
        exact (Finset.card_insert_le _ _).trans (by simp)
      · intro x y hne
        fin_cases x <;> fin_cases y <;>
          first | exact absurd rfl hne | decide
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have hadj : (cycleGraph 7).Adj 0 2 := h ▸ (by decide : (0 : Fin 7) ≠ 2)
    exact absurd hadj (by decide)

/-- Lemma 2 (`\label{lem2}`, L461--466): `\varpi(C_3) = 0` and `\varpi(C_i) = 1` for
`i = 4, 5, 6, 7`. -/
theorem lemma2_cycleGraph :
    marcelloNumber (cycleGraph 3) = 0 ∧
    marcelloNumber (cycleGraph 4) = 1 ∧
    marcelloNumber (cycleGraph 5) = 1 ∧
    marcelloNumber (cycleGraph 6) = 1 ∧
    marcelloNumber (cycleGraph 7) = 1 := by
  refine ⟨by rw [SimpleGraph.cycleGraph_three_eq_top, marcelloNumber_top],
    ?_, ?_, ?_, marcelloNumber_cycleGraph_seven⟩
  · refine le_antisymm ((marcelloNumber_cycleGraph_le_pathGraph 4).trans_eq
      marcelloNumber_pathGraph_four) (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
    have hadj : (cycleGraph 4).Adj 0 2 := h ▸ (by decide : (0 : Fin 4) ≠ 2)
    exact absurd hadj (by decide)
  · refine le_antisymm ((marcelloNumber_cycleGraph_le_pathGraph 5).trans_eq
      marcelloNumber_pathGraph_five) (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
    have hadj : (cycleGraph 5).Adj 0 2 := h ▸ (by decide : (0 : Fin 5) ≠ 2)
    exact absurd hadj (by decide)
  · refine le_antisymm ((marcelloNumber_cycleGraph_le_pathGraph 6).trans_eq
      fig1_pathGraph_six_marcelloNumber) (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
    have hadj : (cycleGraph 6).Adj 0 2 := h ▸ (by decide : (0 : Fin 6) ≠ 2)
    exact absurd hadj (by decide)

/-- Claim part (a) (`L469, L479`): a Hamiltonian graph `G` on `n ≥ 3` vertices satisfies
`\varpi(G) ≤ \varpi(C_n)`. -/
theorem claim_hamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) (hham : G.IsHamiltonian) :
    marcelloNumber G ≤ marcelloNumber (cycleGraph (Fintype.card V)) := by
  obtain ⟨f⟩ := (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3).mp hham
  let e : V ≃ Fin (Fintype.card V) := (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩)).symm
  let H : SimpleGraph V := (cycleGraph (Fintype.card V)).comap e
  have hle : H ≤ G := by
    intro u v huv
    have huv' : G.Adj (f (e u)) (f (e v)) := f.toHom.map_adj huv
    have hfe : ∀ w : V, f (e w) = w := fun w ↦
      (Equiv.ofBijective f _).apply_symm_apply w
    rwa [hfe u, hfe v] at huv'
  have hiso : H ≃g cycleGraph (Fintype.card V) := ⟨e, Iff.rfl⟩
  rw [← Iso.marcelloNumber_eq hiso]
  exact marcelloNumber_mono hle

/-- Claim part (c) (`L473, L481`): the wheel graph `W_{1,n} = wheelGraph n` satisfies
`\varpi(W_{1,n}) ≤ \varpi(C_n)`. -/
theorem claim_wheelGraph (n : ℕ) :
    marcelloNumber (wheelGraph n) ≤ marcelloNumber (cycleGraph n) := by
  let e : wheelGraph n ≃g (⊤ : SimpleGraph Unit).join (cycleGraph n) :=
    { toFun := fun x ↦ match x with | none => .inl () | some i => .inr i
      invFun := fun y ↦ match y with | .inl () => none | .inr i => some i
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨⟩ | i <;> rfl
      map_rel_iff' := by
        intro x y
        cases x <;> cases y <;> simp }
  rw [Iso.marcelloNumber_eq e]
  refine (corollary3_join (⊤ : SimpleGraph Unit) (cycleGraph n)).trans ?_
  rw [marcelloNumber_top]
  exact max_le zero_le le_rfl

private lemma fin_eq_add_one_of_sub_mod {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i j : Fin n}
    (h : (i - j).val = 1) : i = j + 1 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub] at h
  ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  by_cases hlt : i.val < j.val
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    have hj1 : j.val + 1 = n := by omega
    rw [hj1, Nat.mod_self]
    omega
  · have heq : n - j.val + i.val = (i.val - j.val) + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Claim part (b) (`L471, L481`): the star graph `S_{1,n} = starGraph (none : Option (Fin n))`
satisfies `\varpi(S_{1,n}) ≤ \varpi(C_n) + 1`. -/
theorem claim_starGraph (n : ℕ) :
    marcelloNumber (starGraph (none : Option (Fin n))) ≤ marcelloNumber (cycleGraph n) + 1 := by
  by_cases hn3 : 3 ≤ n
  · classical
    have : NeZero n := ⟨by omega⟩
    let G : SimpleGraph (Option (Fin n)) := starGraph none
    let f : Option (Fin n) → Set (Option (Fin n)) := fun x ↦
      match x with
      | none => ∅
      | some i => {some (i + 1)}
    have hf_mem : ∀ x, (f x).Nonempty → x ∈ activeVertices G := by
      rintro (i | i) hx
      · simp [f] at hx
      · rw [mem_activeVertices_iff_degree]
        have hdeg : G.degree (some i) = 1 :=
          SimpleGraph.degree_starGraph_of_ne_center (by simp)
        rw [hdeg, Fintype.card_option, Fintype.card_fin]
        omega
    have hf_card : ∀ x, (f x).ncard ≤ (G.neighborSet x).ncard := by
      rintro (i | i)
      · simp [f]
      · simp only [f, Set.ncard_singleton, SimpleGraph.ncard_neighborSet]
        have hdeg : G.degree (some i) = 1 :=
          SimpleGraph.degree_starGraph_of_ne_center (by simp)
        omega
    obtain ⟨G₁, hG₁_step, hG₁_le⟩ := exists_marcelloGlobalStep_of_edgeMap G f hf_mem hf_card
    have hw_le : wheelGraph n ≤ G₁ := by
      refine le_trans ?_ hG₁_le
      rintro (i | i) (j | j) hadj
      · exact absurd hadj (by simp)
      · exact Or.inl (SimpleGraph.starGraph_center_adj (by simp))
      · exact Or.inl (SimpleGraph.starGraph_center_adj' (by simp))
      · rw [SimpleGraph.wheelGraph_adj_some_some, SimpleGraph.cycleGraph_adj'] at hadj
        have hne : (some i : Option (Fin n)) ≠ some j := by
          intro h; cases h; simp at hadj
        refine Or.inr ⟨hne, ?_⟩
        rcases hadj with h1 | h2
        · have hij := fin_eq_add_one_of_sub_mod hn3 h1
          subst hij
          exact Or.inr (by simp [f])
        · have hji := fin_eq_add_one_of_sub_mod hn3 h2
          subst hji
          exact Or.inl (by simp [f])
    have hG₁_le_cyc : marcelloNumber G₁ ≤ marcelloNumber (cycleGraph n) :=
      (marcelloNumber_mono hw_le).trans (claim_wheelGraph n)
    exact (marcelloNumber_le_of_globalStep hG₁_step).trans (by gcongr)
  · interval_cases n
    · have htop : starGraph (none : Option (Fin 0)) = ⊤ :=
        Subsingleton.elim _ _
      rw [htop, marcelloNumber_top]; exact zero_le
    · have htop : starGraph (none : Option (Fin 1)) = ⊤ := by
        ext (i | i) (j | j) <;> simp [Fin.eq_zero]
      rw [htop, marcelloNumber_top]; exact zero_le
    · have h1 : MarcelloGlobalStep (starGraph (none : Option (Fin 2))) ⊤ := by
        refine marcelloGlobalStep_top_of_finsetMap
          (fun x ↦ match x with | some 0 => {some 1} | _ => ∅) ?_ ?_ ?_
        · rintro (i | i) hx
          · simp at hx
          · fin_cases i <;> decide
        · rintro (i | i)
          · simp
          · fin_cases i <;> decide
        · rintro (i | i) (j | j) hne
          · exact absurd rfl hne
          · exact Or.inl (SimpleGraph.starGraph_center_adj (by simp))
          · exact Or.inl (SimpleGraph.starGraph_center_adj' (by simp))
          · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
      calc marcelloNumber (starGraph (none : Option (Fin 2)))
          ≤ 1 := marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
        _ ≤ marcelloNumber (cycleGraph 2) + 1 := by simp

private def petersenStepMap (x : Fin 5 × Bool) : Finset (Fin 5 × Bool) :=
  match x with
  | (i, false) => {(i + 2, false), (i + 1, true), (i + 2, true)}
  | (i, true) => {(i + 1, true), (i + 1, false), (i + 2, false)}

/-- Claim part (d) (`L475, L482--486`): the Petersen graph `\mathcal{P}` has
`\varpi(\mathcal{P}) = 1`. -/
theorem claim_petersenGraph : marcelloNumber petersenGraph = 1 := by
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top fun h ↦ ?_)
  · have h1 : MarcelloGlobalStep petersenGraph ⊤ := by
      refine marcelloGlobalStep_top_of_finsetMap petersenStepMap ?_ ?_ ?_
      · rintro ⟨i, b⟩ _
        fin_cases i <;> cases b <;> decide
      · rintro ⟨i, b⟩
        fin_cases i <;> cases b <;> decide
      · rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hne
        fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;>
          first | exact absurd rfl hne | decide
    exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)
  · have hadj : petersenGraph.Adj (0, false) (2, false) :=
      h ▸ (by decide : (⊤ : SimpleGraph (Fin 5 × Bool)).Adj (0, false) (2, false))
    exact absurd hadj (by decide)

end CyclesAndSpecialGraphs

end Papers.arxiv_2507_02015
