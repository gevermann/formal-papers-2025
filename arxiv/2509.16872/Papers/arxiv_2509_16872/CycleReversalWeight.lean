module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.MotzkinParityBalance

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Cycle Case and Cycle-Reversal Weight-Change Theorem

Establishes the cycle-case orientation size and inversion differences (`lemma:cycleCase`) and the
general cycle-reversal weight-change theorem (`thm:InvoChangeWeight`) for square totally Petrie
matrices.

## Main declarations

* `cycleCaseFirst`, `cycleCaseSecond`, `cycleCase_goodOrientations`, `cycleCase_size_sub`,
  `cycleCase_invCount_sub`.
* `isCycleEdgeSet_of_petrieGraphOfEndpoints_isCycle`, `isCycleEdgeSet_of_petrieGraph_isCycle`,
  `invoChangeWeight_of_monotone_endpoints`, `invoChangeWeight_size_and_invCount`,
  `invoChangeWeight_abs_size_and_invCount`, `invoChangeWeight_walk`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{lemma:cycleCase}` (§6.1): `cycleCaseFirst`, `cycleCaseSecond`,
  `cycleCase_goodOrientations`, `cycleCase_size_sub`, `cycleCase_invCount_sub`.
* `\label{thm:InvoChangeWeight}` (§6): `isCycleEdgeSet_of_petrieGraphOfEndpoints_isCycle`,
  `isCycleEdgeSet_of_petrieGraph_isCycle`, `invoChangeWeight_of_monotone_endpoints`,
  `invoChangeWeight_size_and_invCount`, `invoChangeWeight_abs_size_and_invCount`,
  `invoChangeWeight_walk`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset Combinatorics
open scoped Graph

private theorem isCycleEdgeSet_of_isCyclePetrie {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin n) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    IsCycleEdgeSet (petrieMatrixEndpoints (appendZeroCol A)) Finset.univ :=
  ((isCyclePetrieMatrix_iff A).mp hA).2

private theorem nxt_inj {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun r : Fin k ↦ (⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k)) := by
  intro r₁ r₂ h; have hv := congrArg Fin.val h; dsimp only at hv; apply Fin.ext
  rcases Nat.lt_or_eq_of_le (show r₁.1 + 1 ≤ k from r₁.2) with h1 | h1 <;>
    rcases Nat.lt_or_eq_of_le (show r₂.1 + 1 ≤ k from r₂.2) with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hv; omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
  · omega

private theorem walk_isLink_getElem {α β : Type*} {G : Graph α β} {a b : α}
    (q : G.Walk a b) (i : ℕ) (hi : i < q.length) :
    G.IsLink (q.edges[i]'(by rw [q.length_edges]; exact hi))
      (q.support[i]'(by rw [q.length_support]; omega))
      (q.support[i + 1]'(by rw [q.length_support]; omega)) := by
  induction q generalizing i with
  | nil => simp at hi
  | @cons x y z e h p ih =>
    cases i with
    | zero =>
      have hy : p.support[0]'(by simp) = y := by
        rw [← List.head_eq_getElem (Graph.Walk.support_ne_nil p), Graph.Walk.head_support]
      simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons, hy] using h
    | succ j =>
      rw [Graph.Walk.length_cons] at hi
      simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons] using ih j (by omega)

private theorem isCycleEdgeSet_of_walk_isCycle {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {u : Fin (n + 1)} {p : (petrieGraphOfEndpoints ep).Walk u u} (hp : p.IsCycle)
    (hlast : Fin.last n ∉ p.support) : IsCycleEdgeSet ep p.edges.toFinset := by
  rw [isCycleEdgeSet_iff]
  have hk : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hp.not_nil (Graph.Walk.length_eq_zero_iff.mp h)
  let es : Fin p.length → Fin n := fun r ↦ p.edges[r.1]'(by rw [p.length_edges]; exact r.2)
  let vs : Fin p.length → Fin (n + 1) :=
    fun r ↦ p.support[r.1]'(by rw [p.length_support]; omega)
  have htr : p.edges.Nodup := (Graph.Walk.isTrail_def p).mp hp.isTrail
  have hes : Function.Injective es := fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff htr).mp h)
  have hdrop : p.support.dropLast.Nodup :=
    (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_tail_nodup
  have hvs : Function.Injective vs := fun r₁ r₂ h ↦ by
    have h1 : p.support.dropLast[r₁.1]'(by rw [List.length_dropLast, p.length_support]; omega) =
        vs r₁ := List.getElem_dropLast _
    have h2 : p.support.dropLast[r₂.1]'(by rw [List.length_dropLast, p.length_support]; omega) =
        vs r₂ := List.getElem_dropLast _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hdrop).mp (h1.trans (h.trans h2.symm)))
  refine ⟨p.length, hk, es, vs, hes, hvs, fun r hr ↦ hlast (hr ▸ List.getElem_mem _), fun i ↦ ?_,
    fun r ↦ ?_⟩
  · rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨r, hr, hre⟩ ↦ ⟨⟨r, p.length_edges ▸ hr⟩, hre⟩,
      fun ⟨r, hr⟩ ↦ ⟨r.1, by rw [p.length_edges]; exact r.2, hr⟩⟩
  · have hstep := walk_isLink_getElem p r.1 r.2
    by_cases hlt : r.1 + 1 < p.length
    · simpa [es, vs, Nat.mod_eq_of_lt hlt] using hstep
    · have heq : r.1 + 1 = p.length := by omega
      have hlast_eq : p.support[r.1 + 1]'(by rw [p.length_support]; omega) =
          p.support[0]'(by simp) := by
        have hgl := List.getLast_eq_getElem (Graph.Walk.support_ne_nil p)
        have hhd := List.head_eq_getElem (Graph.Walk.support_ne_nil p)
        rw [Graph.Walk.getLast_support] at hgl; rw [Graph.Walk.head_support] at hhd
        simp only [Graph.Walk.length_support, Nat.add_sub_cancel] at hgl
        simpa [heq, hhd] using hgl.symm
      simpa [es, vs, show (r.1 + 1) % p.length = 0 by rw [heq, Nat.mod_self], hlast_eq] using hstep

private theorem cycle_tail_dichotomy {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    {C : Finset (Fin n)} {k : ℕ} (hk : 0 < k) (es : Fin k → Fin n) (vs : Fin k → Fin (n + 1))
    (hes : Function.Injective es) (hC : ∀ i : Fin n, i ∈ C ↔ i ∈ Set.range es)
    (hlink : ∀ r : Fin k, (petrieGraphOfEndpoints ep).IsLink (es r) (vs r)
      (vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) (σ : GoodOrientation ep) :
    (∀ i ∉ C, orientTail (ep i) (σ.1 i) ∉ Set.range vs) ∧
      ((∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r) ∨
        (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) =
          vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩)) := by
  have hσ_inj := ((isGoodOrientation_iff ep σ.1).mp σ.2).2
  let nxt (r : Fin k) : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩
  have hmem_ends : ∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r ∨
      orientTail (ep (es r)) (σ.1 (es r)) = vs (nxt r) := fun r ↦ by
    have hl := (isLink_petrieGraphOfEndpoints_iff ep (es r) (vs r) (vs (nxt r))).mp (hlink r)
    cases hσ : σ.1 (es r) <;> rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hdich : (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r) ∨
      (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs (nxt r)) := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · left; intro r; rcases hmem_ends r with h | h <;> simpa [Fin.eq_zero r, nxt] using h
    · have hne_nxt : ∀ r : Fin k, r ≠ nxt r := fun r h ↦ by
        have := congrArg Fin.val h; dsimp [nxt] at this
        rcases Nat.lt_or_eq_of_le (show r.1 + 1 ≤ k from r.2) with h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at this; omega
        · rw [h1, Nat.mod_self] at this; omega
      have hiter_g : ∀ d r, orientTail (ep (es r)) (σ.1 (es r)) = vs (nxt r) →
          orientTail (ep (es (nxt^[d] r))) (σ.1 (es (nxt^[d] r))) = vs (nxt (nxt^[d] r)) :=
        fun d r h0 ↦ by
        induction d with
        | zero => exact h0
        | succ d ih =>
          rw [Function.iterate_succ_apply']
          rcases hmem_ends (nxt (nxt^[d] r)) with h1 | h1
          · exact (hne_nxt (nxt^[d] r) (hes (hσ_inj (ih.trans h1.symm)))).elim
          · exact h1
      have hiter_val : ∀ d (r : Fin k), (nxt^[d] r).1 = (r.1 + d) % k := fun d r ↦ by
        induction d with
        | zero => simp [Nat.mod_eq_of_lt r.2]
        | succ d ih =>
          rw [Function.iterate_succ_apply',
            show (nxt _).1 = ((nxt^[d] r).1 + 1) % k from rfl, ih, Nat.mod_add_mod, Nat.add_assoc]
      by_cases hex : ∃ r₀, orientTail (ep (es r₀)) (σ.1 (es r₀)) = vs (nxt r₀)
      · obtain ⟨r₀, hr₀⟩ := hex; right; intro r
        have heq : nxt^[k - r₀.1 + r.1] r₀ = r := Fin.ext (by
          rw [hiter_val, show r₀.1 + (k - r₀.1 + r.1) = k + r.1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt r.2])
        simpa [heq] using hiter_g (k - r₀.1 + r.1) r₀ hr₀
      · push Not at hex; left; intro r; exact (hmem_ends r).resolve_right (hex r)
  refine ⟨fun i hi ⟨s, hs⟩ ↦ hi ((hC i).mpr ?_), hdich⟩
  rcases hdich with hl | hr
  · exact ⟨s, hσ_inj ((hl s).trans hs)⟩
  · let r₀ : Fin k := ⟨(s.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
    have hnxt_r0 : nxt r₀ = s := Fin.ext (by
      dsimp [nxt, r₀]; rw [Nat.mod_add_mod, show s.1 + (k - 1) + 1 = s.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt s.2])
    exact ⟨r₀, hσ_inj ((hr r₀).trans (hnxt_r0 ▸ hs))⟩

section CycleCase
/-! ### 2. The Cycle Case (`lemma:cycleCase`) -/

private theorem sum_stepVec_orientTail_eq_one {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (b₀ : Bool) :
    let σ : Fin (m + 2) → Bool := fun i ↦ xor b₀ (decide (Odd (i : ℕ)))
    ∀ v : Fin (m + 2),
      #(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (σ i) = v) = 1 := by
  intro σ v
  have hsum0 := sum_neg_one_pow_smul_row_eq_zero hA
  have hrow : ∀ i : Fin (m + 2),
      A i = intervalVec (petrieMatrixEndpoints A i).1 (petrieMatrixEndpoints A i).2 :=
    fun i ↦ (hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i).symm
  have hdeg2 : ∀ w : Fin (m + 2),
      #(univ.filter fun i : Fin (m + 2) ↦ (petrieMatrixEndpoints A i).1 = w) +
        #(univ.filter fun i : Fin (m + 2) ↦ (petrieMatrixEndpoints A i).2 = w) = 2 := fun w ↦ by
    obtain ⟨k, hk, es, vs, hes, hvs, hlast, hcov, hlink⟩ :=
      (isCycleEdgeSet_iff (petrieMatrixEndpoints (appendZeroCol A)) univ).mp
        (isCycleEdgeSet_of_isCyclePetrie hA)
    have hbij_es : Function.Bijective es := ⟨hes, fun x ↦ (hcov x).mp (mem_univ x)⟩
    have hkeq : k = m + 2 := by simpa using Fintype.card_congr (Equiv.ofBijective es hbij_es)
    subst hkeq
    let vs' : Fin (m + 2) → Fin (m + 2) := fun r ↦
      ⟨(vs r).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (vs r).2) fun h ↦ hlast r (Fin.ext h)⟩
    have hvs'_inj : Function.Injective vs' := fun r₁ r₂ h ↦
      hvs (Fin.ext (by simpa [vs'] using congrArg Fin.val h))
    obtain ⟨r₀, rfl⟩ := ((Finite.injective_iff_bijective).mp hvs'_inj).2 w
    let prv : Fin (m + 2) := ⟨(r₀.1 + (m + 1)) % (m + 2), Nat.mod_lt _ (by omega)⟩
    have hprv_val : prv.1 = if r₀.1 = 0 then m + 1 else r₀.1 - 1 := by
      dsimp [prv]; split_ifs with h0
      · simp [h0]
      · rw [show r₀.1 + (m + 1) = (r₀.1 - 1) + (m + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hprv_nxt : (⟨(prv.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = r₀ := by
      apply Fin.ext; dsimp; rw [hprv_val]; split_ifs with h0
      · rw [h0]; simp
      · rw [show r₀.1 - 1 + 1 = r₀.1 by omega, Nat.mod_eq_of_lt r₀.2]
    have hne_rp : r₀ ≠ prv := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hprv_val] at hv; split_ifs at hv <;> omega
    have hend_iff : ∀ r : Fin (m + 2),
        ((petrieMatrixEndpoints A (es r)).1 = vs' r₀ ∨
          (petrieMatrixEndpoints A (es r)).2 = vs' r₀) ↔ (r = r₀ ∨ r = prv) := fun r ↦ by
      have hl := hlink r
      rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol] at hl
      have hcast : ∀ s, vs s = (vs' s).castSucc := fun _ ↦ Fin.ext rfl
      simp only [hcast, Fin.castSucc_inj] at hl; constructor
      · have hni := nxt_inj (by omega : 0 < m + 2)
        intro hor; rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hor with ha | hb
        · exact Or.inl (hvs'_inj (h1.trans ha))
        · exact Or.inr (hni ((hvs'_inj (h2.trans hb)).trans hprv_nxt.symm))
        · exact Or.inr (hni ((hvs'_inj (h2.trans ha)).trans hprv_nxt.symm))
        · exact Or.inl (hvs'_inj (h1.trans hb))
      · rintro (rfl | rfl)
        · rcases hl with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [Or.inl h1.symm, Or.inr h1.symm]
        · rw [hprv_nxt] at hl
          rcases hl with ⟨_, h2⟩ | ⟨_, h2⟩; exacts [Or.inr h2.symm, Or.inl h2.symm]
    have hdisj_ab : Disjoint
        (univ.filter fun i : Fin (m + 2) ↦ (petrieMatrixEndpoints A i).1 = vs' r₀)
        (univ.filter fun i : Fin (m + 2) ↦ (petrieMatrixEndpoints A i).2 = vs' r₀) := by
      rw [disjoint_filter]; intro i _ ha hb
      exact (hA.row_lt (Nat.succ_pos m) i).ne (ha.trans hb.symm)
    rw [← card_union_of_disjoint hdisj_ab]
    have hunion_eq : (univ.filter fun i : Fin (m + 2) ↦ (petrieMatrixEndpoints A i).1 = vs' r₀) ∪
        (univ.filter fun i : Fin (m + 2) ↦ (petrieMatrixEndpoints A i).2 = vs' r₀) =
        {es r₀, es prv} := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      obtain ⟨r, rfl⟩ := ((Finite.injective_iff_bijective).mp hes).2 i
      rw [hend_iff r]; exact ⟨fun h ↦ h.imp (congrArg es) (congrArg es),
        fun h ↦ h.imp (fun hr ↦ hes hr) (fun hr ↦ hes hr)⟩
    rw [hunion_eq, card_pair (fun h ↦ hne_rp (hes h))]
  let D : Fin (m + 2) → ℤ := fun w ↦
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) *
      ((if (petrieMatrixEndpoints A i).1 = w then 1 else 0) -
       (if (petrieMatrixEndpoints A i).2 = w then 1 else 0))
  have hD_pref : ∀ j : Fin (m + 1),
      ∑ w ∈ univ.filter (fun w : Fin (m + 2) ↦ (w : ℕ) ≤ (j : ℕ)), D w = 0 := fun j ↦ by
    have hj0 := congrFun hsum0 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
    rw [← hj0]; dsimp only [D]; rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum]; congr 1
    have hle_i := (hA.row_lt (Nat.succ_pos m) i).le
    rw [hrow i, intervalVec_of_le hle_i, sum_sub_distrib]
    have hsum_ite : ∀ a : Fin (m + 2),
        (∑ x ∈ univ.filter (fun w : Fin (m + 2) ↦ (w : ℕ) ≤ (j : ℕ)),
          if a = x then (1 : ℤ) else 0) = if (a : ℕ) ≤ (j : ℕ) then 1 else 0 := fun a ↦ by
      rw [sum_ite_eq]; simp
    rw [hsum_ite, hsum_ite]
    split_ifs <;> omega
  have hD_sum0 : ∑ w : Fin (m + 2), D w = 0 := by
    dsimp only [D]; rw [Finset.sum_comm]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq]; simp
  have hD_zero : ∀ w : Fin (m + 2), D w = 0 := by
    have hpref_ind : ∀ u : ℕ, u ≤ m → ∀ w : Fin (m + 2), (w : ℕ) ≤ u → D w = 0 := by
      intro u; induction u with
      | zero =>
        intro _ w hw
        have hw0 : w = 0 := Fin.ext (Nat.eq_zero_of_le_zero hw)
        have h0 := hD_pref ⟨0, Nat.succ_pos m⟩
        have hset0 : univ.filter (fun x : Fin (m + 2) ↦ (x : ℕ) ≤ 0) = {0} := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
            Fin.val_zero]; omega
        dsimp only at h0; rw [hset0, sum_singleton] at h0; rwa [hw0]
      | succ u ih =>
        intro hu w hw
        rcases Nat.lt_or_eq_of_le hw with hlt | heq
        · exact ih (by omega) w (Nat.lt_succ_iff.mp hlt)
        · have hs := hD_pref ⟨u + 1, by omega⟩
          let wu : Fin (m + 2) := ⟨u + 1, by omega⟩
          have hw_eq : w = wu := Fin.ext heq
          have hset : univ.filter (fun x : Fin (m + 2) ↦ (x : ℕ) ≤ u + 1) =
              insert wu (univ.filter fun x : Fin (m + 2) ↦ (x : ℕ) ≤ u) := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, wu]; omega
          dsimp only at hs
          rw [hset, sum_insert (by simp [wu]),
            sum_eq_zero (fun x hx ↦ ih (by omega) x (mem_filter.mp hx).2), add_zero] at hs
          rwa [hw_eq]
    intro w
    refine Fin.lastCases ?_
      (fun u ↦ hpref_ind u.1 (Nat.lt_succ_iff.mp u.2) u.castSucc le_rfl) w
    rw [Fin.sum_univ_castSucc, sum_eq_zero (fun u _ ↦
      hpref_ind u.1 (Nat.lt_succ_iff.mp u.2) u.castSucc le_rfl), zero_add] at hD_sum0
    exact hD_sum0
  have hfib_eq :
      (#(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ))) = v) : ℤ) =
      (#(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (decide (Even (i : ℕ))) = v) : ℤ) := by
    have hDv := hD_zero v
    have h1 : (#(univ.filter fun i : Fin (m + 2) ↦
        orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ))) = v) : ℤ) =
        ∑ i : Fin (m + 2), (if Even (i : ℕ) then
          (if (petrieMatrixEndpoints A i).1 = v then (1 : ℤ) else 0)
        else (if (petrieMatrixEndpoints A i).2 = v then 1 else 0)) := by
      rw [card_filter, Nat.cast_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he, Nat.not_odd_iff_even.mpr he]
      · simp [ho, Nat.not_even_iff_odd.mpr ho]
    have h2 : (#(univ.filter fun i : Fin (m + 2) ↦
        orientTail (petrieMatrixEndpoints A i) (decide (Even (i : ℕ))) = v) : ℤ) =
        ∑ i : Fin (m + 2), (if Even (i : ℕ) then
          (if (petrieMatrixEndpoints A i).2 = v then (1 : ℤ) else 0)
        else (if (petrieMatrixEndpoints A i).1 = v then 1 else 0)) := by
      rw [card_filter, Nat.cast_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he]
      · simp [Nat.not_even_iff_odd.mpr ho]
    have hsub : (#(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ))) = v) : ℤ) -
        (#(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (decide (Even (i : ℕ))) = v) : ℤ) = D v := by
      rw [h1, h2, ← sum_sub_distrib]; dsimp only [D]
      refine sum_congr rfl fun i _ ↦ ?_
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he, he.neg_one_pow]
      · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]
    linarith
  have hfib_sum :
      #(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ))) = v) +
      #(univ.filter fun i : Fin (m + 2) ↦
          orientTail (petrieMatrixEndpoints A i) (decide (Even (i : ℕ))) = v) = 2 := by
    refine Eq.trans ?_ (hdeg2 v)
    have hsplit_i : ∀ i : Fin (m + 2),
        (if orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ))) = v then 1 else 0) +
        (if orientTail (petrieMatrixEndpoints A i) (decide (Even (i : ℕ))) = v then 1 else 0) =
        (if (petrieMatrixEndpoints A i).1 = v then 1 else 0) +
        (if (petrieMatrixEndpoints A i).2 = v then 1 else 0) := fun i ↦ by
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he, Nat.not_odd_iff_even.mpr he]
      · simp [ho, Nat.not_even_iff_odd.mpr ho, add_comm]
    simp only [card_filter]; rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ hsplit_i i
  have h1_odd : #(univ.filter fun i : Fin (m + 2) ↦
      orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ))) = v) = 1 := by omega
  have h1_even : #(univ.filter fun i : Fin (m + 2) ↦
      orientTail (petrieMatrixEndpoints A i) (decide (Even (i : ℕ))) = v) = 1 := by omega
  cases b₀
  · simpa [σ] using h1_odd
  · have hxor : ∀ i : Fin (m + 2), σ i = decide (Even (i : ℕ)) := fun i ↦ by
      dsimp [σ]
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he, Nat.not_odd_iff_even.mpr he]
      · simp [ho, Nat.not_even_iff_odd.mpr ho]
    simpa [hxor] using h1_even

/-- The first good orientation `σ₁` (`σ₁ 0 = false`, reversing odd-indexed rows) of a cycle Petrie
matrix `A` with an appended zero column. -/
def cycleCaseFirst {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)) :=
  ⟨fun i ↦ decide (Odd (i : ℕ)), by
    rw [isGoodOrientation_iff]
    have htail : ∀ i : Fin (m + 2),
        orientTail (petrieMatrixEndpoints (appendZeroCol A) i) (decide (Odd (i : ℕ))) =
          (orientTail (petrieMatrixEndpoints A i) (decide (Odd (i : ℕ)))).castSucc := fun i ↦ by
      rw [petrieMatrixEndpoints_appendZeroCol]; cases decide (Odd (i : ℕ)) <;> simp
    refine ⟨fun i ↦ by rw [htail i]; exact Fin.castSucc_ne_last _, fun i₁ i₂ heq ↦ ?_⟩
    dsimp only at heq; rw [htail i₁, htail i₂] at heq
    have hv := Fin.castSucc_injective _ heq
    have hcard := sum_stepVec_orientTail_eq_one hA false
      (orientTail (petrieMatrixEndpoints A i₁) (decide (Odd (i₁ : ℕ))))
    dsimp only at hcard; simp only [Bool.false_xor] at hcard
    rw [card_eq_one] at hcard; obtain ⟨a, ha⟩ := hcard
    have hi₁ : i₁ ∈ ({a} : Finset (Fin (m + 2))) := ha ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hi₂ : i₂ ∈ ({a} : Finset (Fin (m + 2))) := ha ▸ mem_filter.mpr ⟨mem_univ _, hv.symm⟩
    exact (mem_singleton.mp hi₁).trans (mem_singleton.mp hi₂).symm⟩

/-- The second good orientation `σ₂` (`σ₂ 0 = true`, reversing even-indexed rows) of a cycle
Petrie matrix `A` with an appended zero column. -/
def cycleCaseSecond {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)) :=
  GoodOrientation.reverseCycle (isCycleEdgeSet_of_isCyclePetrie hA) (cycleCaseFirst hA)

/-- Entrywise characterization of `cycleCaseSecond`: reverses even-indexed rows. -/
@[simp]
theorem cycleCaseSecond_apply {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (i : Fin (m + 2)) :
    (cycleCaseSecond hA).1 i = decide (Even (i : ℕ)) := by
  rw [cycleCaseSecond, GoodOrientation.reverseCycle_apply, ite_eq_left (mem_univ i)]
  dsimp [cycleCaseFirst]
  rcases Nat.even_or_odd (i : ℕ) with he | ho
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · simp [ho, Nat.not_even_iff_odd.mpr ho]

/-- `cycleCaseFirst` and `cycleCaseSecond` are the unique two good orientations of
`appendZeroCol A`, determined by their value at row `0`. -/
theorem cycleCase_goodOrientations {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    (cycleCaseFirst hA).1 0 = false ∧ (cycleCaseSecond hA).1 0 = true ∧
      ∀ σ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)),
        σ = cycleCaseFirst hA ∨ σ = cycleCaseSecond hA := by
  refine ⟨by simp [cycleCaseFirst], by simp [cycleCaseSecond_apply], fun σ ↦ ?_⟩
  obtain ⟨k, hk, es, vs, hes, _, _, hcov, hlink⟩ :=
    (isCycleEdgeSet_iff (petrieMatrixEndpoints (appendZeroCol A)) univ).mp
      (isCycleEdgeSet_of_isCyclePetrie hA)
  obtain ⟨_, hdich⟩ := cycle_tail_dichotomy hk es vs hes hcov hlink σ
  obtain ⟨_, hdich₁⟩ := cycle_tail_dichotomy hk es vs hes hcov hlink (cycleCaseFirst hA)
  obtain ⟨_, hdich₂⟩ := cycle_tail_dichotomy hk es vs hes hcov hlink (cycleCaseSecond hA)
  have hneq12 : cycleCaseFirst hA ≠ cycleCaseSecond hA := fun h ↦ by
    have := congrArg (fun τ : GoodOrientation _ ↦ τ.1 0) h
    simp [cycleCaseFirst] at this
  have heq_of_tails : ∀ τ₁ τ₂ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)),
      (∀ r : Fin k, orientTail (petrieMatrixEndpoints (appendZeroCol A) (es r)) (τ₁.1 (es r)) =
        orientTail (petrieMatrixEndpoints (appendZeroCol A) (es r)) (τ₂.1 (es r))) →
      τ₁ = τ₂ := fun τ₁ τ₂ htails ↦ by
    ext i
    obtain ⟨r, rfl⟩ := (hcov i).mp (mem_univ i)
    have ht := htails r
    rw [petrieMatrixEndpoints_appendZeroCol] at ht
    have hlt := hA.row_lt (Nat.succ_pos m) (es r)
    cases b₁ : τ₁.1 (es r) <;> cases b₂ : τ₂.1 (es r)
    · rfl
    · rw [b₁, b₂] at ht; simp only [orientTail_false, orientTail_true, Fin.castSucc_inj] at ht
      exact (hlt.ne ht).elim
    · rw [b₁, b₂] at ht; simp only [orientTail_false, orientTail_true, Fin.castSucc_inj] at ht
      exact (hlt.ne ht.symm).elim
    · rfl
  rcases hdich with hσ | hσ
  · rcases hdich₁ with h1 | h1
    · exact Or.inl (heq_of_tails σ (cycleCaseFirst hA) fun r ↦ (hσ r).trans (h1 r).symm)
    · rcases hdich₂ with h2 | h2
      · exact Or.inr (heq_of_tails σ (cycleCaseSecond hA) fun r ↦ (hσ r).trans (h2 r).symm)
      · exact (hneq12 (heq_of_tails _ _ fun r ↦ (h1 r).trans (h2 r).symm)).elim
  · rcases hdich₁ with h1 | h1
    · rcases hdich₂ with h2 | h2
      · exact (hneq12 (heq_of_tails _ _ fun r ↦ (h1 r).trans (h2 r).symm)).elim
      · exact Or.inr (heq_of_tails σ (cycleCaseSecond hA) fun r ↦ (hσ r).trans (h2 r).symm)
    · exact Or.inl (heq_of_tails σ (cycleCaseFirst hA) fun r ↦ (hσ r).trans (h1 r).symm)

/-- **Proposition (`lemma:cycleCase`, size formula)**: reversing the cycle from `σ₁` to `σ₂`
changes the size by `[2 ∤ (m + 2)]`. -/
theorem cycleCase_size_sub {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    ((cycleCaseSecond hA).size : ℤ) - ((cycleCaseFirst hA).size : ℤ) =
      if Odd (m + 2) then 1 else 0 := by
  have hbij_par : ∀ (P : Fin (m + 2) → Prop) [DecidablePred P] (K : ℕ) (f : ℕ → ℕ),
      (∀ i : Fin (m + 2), P i ↔ ∃ q, (i : ℕ) = f q) →
      (∀ q, q < K → f q < m + 2) → (∀ i : Fin (m + 2), (∃ q, (i : ℕ) = f q) → (i : ℕ) / 2 < K) →
      (∀ q, f q / 2 = q) →
      (∀ i₁ i₂ : ℕ, i₁ / 2 = i₂ / 2 → (∃ q, i₁ = f q) → (∃ q, i₂ = f q) → i₁ = i₂) →
      #(univ.filter P) = K := by
    intro P _ K f hP hf_lt hf_div hf_id hf_inj
    rw [← card_range K]
    refine card_bij (fun i _ ↦ (i : ℕ) / 2)
      (fun i hi ↦ mem_range.mpr (hf_div i ((hP i).mp (mem_filter.mp hi).2)))
      (fun i₁ h₁ i₂ h₂ heq ↦ Fin.ext (hf_inj i₁ i₂ heq
        ((hP i₁).mp (mem_filter.mp h₁).2) ((hP i₂).mp (mem_filter.mp h₂).2)))
      (fun k hk ↦ ⟨⟨f k, hf_lt k (mem_range.mp hk)⟩,
        mem_filter.mpr ⟨mem_univ _, (hP _).mpr ⟨k, rfl⟩⟩, hf_id k⟩)
  have hs1 : (cycleCaseFirst hA).size = (m + 2) / 2 := by
    rw [GoodOrientation.size_def]
    exact hbij_par _ ((m + 2) / 2) (fun q ↦ 2 * q + 1)
      (fun i ↦ by simp only [cycleCaseFirst, decide_eq_true_eq]; exact Iff.rfl)
      (fun q hq ↦ by omega) (fun i ⟨q, hq⟩ ↦ by omega) (fun q ↦ by omega)
      (fun _ _ heq ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ by rw [h₁, h₂] at heq ⊢; omega)
  have hs2 : (cycleCaseSecond hA).size = (m + 3) / 2 := by
    rw [GoodOrientation.size_def]
    exact hbij_par _ ((m + 3) / 2) (fun q ↦ 2 * q)
      (fun i ↦ by
        simp only [cycleCaseSecond_apply, decide_eq_true_eq]
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q, by omega⟩⟩)
      (fun q hq ↦ by omega) (fun i ⟨q, hq⟩ ↦ by omega) (fun q ↦ by omega)
      (fun _ _ heq ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ by rw [h₁, h₂] at heq ⊢; omega)
  rw [hs1, hs2]
  rcases Nat.even_or_odd (m + 2) with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]; obtain ⟨q, hq⟩ := he; omega
  · rw [ite_eq_left ho]; obtain ⟨q, hq⟩ := ho; omega

private theorem inversions_eq_sum_of_monotone_partition {N : ℕ} (τ : Equiv.Perm (Fin N))
    (S : Finset (Fin N))
    (hge : ∀ i ∈ S, i ≤ τ i) (hle : ∀ i ∉ S, τ i ≤ i)
    (hmonoS : ∀ ⦃i₁ i₂ : Fin N⦄, i₁ ∈ S → i₂ ∈ S → i₁ ≤ i₂ → τ i₁ ≤ τ i₂)
    (hmonoC : ∀ ⦃i₁ i₂ : Fin N⦄, i₁ ∉ S → i₂ ∉ S → i₁ ≤ i₂ → τ i₁ ≤ τ i₂) :
    #(univ.inversions τ) = ∑ i ∈ S, ((τ i : ℕ) - (i : ℕ)) := by
  have hpart : univ.inversions τ =
      univ.biUnion fun i : Fin N ↦
        (univ.filter fun j : Fin N ↦ i < j ∧ τ j < τ i).image fun j ↦ (i, j) := by
    ext ⟨i, j⟩
    simp only [mem_inversions, mem_univ, true_and, mem_biUnion, mem_image, mem_filter,
      Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨i, j, h, rfl, rfl⟩, fun ⟨_, _, h, rfl, rfl⟩ ↦ h⟩
  rw [hpart, card_biUnion]
  · have hterm : ∀ i : Fin N,
        #((univ.filter fun j : Fin N ↦ i < j ∧ τ j < τ i).image fun j ↦ (i, j)) =
          if i ∈ S then (τ i : ℕ) - (i : ℕ) else 0 := fun i ↦ by
      rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        have hprev_lt : ∀ k : Fin N, k < i → τ k < τ i := fun k hki ↦ by
          by_cases hk : k ∈ S
          · exact lt_of_le_of_ne (hmonoS hk hi hki.le) fun heq ↦ hki.ne (τ.injective heq)
          · exact lt_of_le_of_lt (hle k hk) (lt_of_lt_of_le hki (hge i hi))
        have hbij_set : #(univ.filter fun j : Fin N ↦ τ j < τ i) = (τ i : ℕ) := by
          rw [← Fin.card_Iio (τ i)]
          exact card_bij (fun j _ ↦ τ j)
            (fun j hj ↦ mem_Iio.mpr (mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ τ.injective h)
            (fun y hy ↦ ⟨τ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using mem_Iio.mp hy⟩,
              τ.apply_symm_apply y⟩)
        have hsub : (univ.filter fun j : Fin N ↦ j < i) ⊆
            (univ.filter fun j : Fin N ↦ τ j < τ i) := fun j hj ↦
          mem_filter.mpr ⟨mem_univ _, hprev_lt j (mem_filter.mp hj).2⟩
        have hsdiff : (univ.filter fun j : Fin N ↦ τ j < τ i) \
            (univ.filter fun j : Fin N ↦ j < i) =
            (univ.filter fun j : Fin N ↦ i < j ∧ τ j < τ i) := by
          ext j; simp only [mem_sdiff, mem_filter, mem_univ, true_and, not_lt]
          exact ⟨fun ⟨ht, hge'⟩ ↦ ⟨lt_of_le_of_ne hge' fun heq ↦ by subst heq; exact ht.ne rfl,
              ht⟩,
            fun ⟨hlt, ht⟩ ↦ ⟨ht, hlt.le⟩⟩
        have hcard_i : #(univ.filter fun j : Fin N ↦ j < i) = (i : ℕ) := by
          have heq : (univ.filter fun j : Fin N ↦ j < i) = Iio i := by ext; simp
          rw [heq, Fin.card_Iio]
        have hadd := card_sdiff_add_card_eq_card hsub
        rw [hsdiff, hbij_set, hcard_i] at hadd; omega
      · rw [ite_eq_right hi, card_eq_zero, filter_eq_empty_iff]
        intro j _ ⟨hij, hτ⟩
        by_cases hj : j ∈ S
        · have : i < τ j := lt_of_lt_of_le hij (hge j hj); have : τ i ≤ i := hle i hi; omega
        · have : τ i ≤ τ j := hmonoC hi hj hij.le; omega
    simp_rw [hterm, sum_ite_mem, univ_inter]
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _; rw [disjoint_left]; intro pt h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, heq⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj heq).1.symm

private theorem row_endpoints_bounds_of_isCyclePetrie {m : ℕ}
    {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ} (hA : IsCyclePetrieMatrix A) :
    (∀ i : Fin (m + 1),
      ((petrieMatrixEndpoints A i.castSucc).1 : ℕ) ≤ (i : ℕ) ∧
        (i : ℕ) + 1 ≤ ((petrieMatrixEndpoints A i.castSucc).2 : ℕ)) ∧
    ((petrieMatrixEndpoints A (Fin.last (m + 1))).1 : ℕ) ≤ m ∧
    ((petrieMatrixEndpoints A (Fin.last (m + 1))).2 : ℕ) = m + 1 := by
  have hdiag : ∀ j : Fin (m + 1), A j.castSucc j = 1 ∧ A j.succ j = 1 := fun j ↦ by
    have hle := colStart_le_val hA j
    have hge := val_add_two_le_colEnd hA j
    have hlt := colStart_lt_colEnd hA j
    have hc1 := congrFun (col_eq_intervalVec hA j) j.castSucc
    have hc2 := congrFun (col_eq_intervalVec hA j) j.succ
    rw [hc1, hc2, intervalVec_of_le hlt.le, intervalVec_of_le hlt.le]
    exact ⟨ite_eq_left ⟨by simp [hle], by simp; omega⟩,
      ite_eq_left ⟨by simp; omega, by simp; omega⟩⟩
  have hlast_bound :
      ((petrieMatrixEndpoints A (Fin.last (m + 1))).1 : ℕ) ≤ m ∧
        ((petrieMatrixEndpoints A (Fin.last (m + 1))).2 : ℕ) = m + 1 := by
    have h2 := (hdiag (Fin.last m)).2
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hsucc_last] at h2
    have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints (Fin.last (m + 1))
    have hlt := hA.row_lt (Nat.succ_pos m) (Fin.last (m + 1))
    rw [← congrFun hrow (Fin.last m), intervalVec_of_le hlt.le] at h2
    have hle_top := Nat.lt_succ_iff.mp (petrieMatrixEndpoints A (Fin.last (m + 1))).2.isLt
    split_ifs at h2 with hm
    · simp only [Fin.val_last] at hm; exact ⟨hm.1, le_antisymm hle_top (Nat.succ_le_of_lt hm.2)⟩
    · simp at h2
  refine ⟨fun j ↦ ?_, hlast_bound.1, hlast_bound.2⟩
  have h1 := (hdiag j).1
  have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints j.castSucc
  have hlt := hA.row_lt (Nat.succ_pos m) j.castSucc
  rw [← congrFun hrow j, intervalVec_of_le hlt.le] at h1
  split_ifs at h1 with hm; · exact ⟨hm.1, Nat.succ_le_of_lt hm.2⟩
  · simp at h1

/-- **Proposition (`lemma:cycleCase`, inversion formula)**: reversing the cycle from `σ₁` to `σ₂`
changes the inversion count by `[2 ∣ (m + 2)]`. -/
theorem cycleCase_invCount_sub {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) :
    ((cycleCaseSecond hA).invCount : ℤ) - ((cycleCaseFirst hA).invCount : ℤ) =
      if Even (m + 2) then 1 else 0 := by
  obtain ⟨hmid, halast, hblast⟩ := row_endpoints_bounds_of_isCyclePetrie hA
  have ha_le : ∀ i : Fin (m + 2), ((petrieMatrixEndpoints A i).1 : ℕ) ≤ (i : ℕ) :=
    Fin.lastCases (by simpa using Nat.le_succ_of_le halast) fun j ↦ (hmid j).1
  have hb_ge : ∀ i : Fin (m + 2), (i : ℕ) ≤ ((petrieMatrixEndpoints A i).2 : ℕ) :=
    Fin.lastCases (by simp [hblast]) fun j ↦ le_trans (Nat.le_succ _) (hmid j).2
  have ha_mono := hA.rowStart_mono (Nat.succ_pos m)
  have hb_mono := hA.rowEnd_mono (Nat.succ_pos m)
  let S₁ : Finset (Fin (m + 2)) := univ.filter fun i ↦ Odd (i : ℕ)
  let S₂ : Finset (Fin (m + 2)) := univ.filter fun i ↦ Even (i : ℕ)
  have hinv_sum : ∀ (τ : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)))
      (S : Finset (Fin (m + 2))),
      (∀ i, (τ.perm i : ℕ) = if i ∈ S then ((petrieMatrixEndpoints A i).2 : ℕ)
        else ((petrieMatrixEndpoints A i).1 : ℕ)) →
      τ.invCount = ∑ i ∈ S, (((petrieMatrixEndpoints A i).2 : ℕ) - (i : ℕ)) := by
    intro τ S hperm
    rw [GoodOrientation.invCount_eq_inversions_perm,
      inversions_eq_sum_of_monotone_partition τ.perm S
        (fun i hi ↦ Fin.le_def.mpr (by rw [hperm i, ite_eq_left hi]; exact hb_ge i))
        (fun i hi ↦ Fin.le_def.mpr (by rw [hperm i, ite_eq_right hi]; exact ha_le i))
        (fun _ _ h1 h2 hle ↦ Fin.le_def.mpr (by
          rw [hperm _, hperm _, ite_eq_left h1, ite_eq_left h2]; exact hb_mono hle))
        (fun _ _ h1 h2 hle ↦ Fin.le_def.mpr (by
          rw [hperm _, hperm _, ite_eq_right h1, ite_eq_right h2]; exact ha_mono hle))]
    exact sum_congr rfl fun i hi ↦ by rw [hperm i, ite_eq_left hi]
  have hinv₁ := hinv_sum (cycleCaseFirst hA) S₁ fun i ↦ by
    rw [GoodOrientation.coe_perm_apply, petrieMatrixEndpoints_appendZeroCol]
    by_cases hi : Odd (i : ℕ) <;> simp [cycleCaseFirst, S₁, hi]
  have hinv₂ := hinv_sum (cycleCaseSecond hA) S₂ fun i ↦ by
    rw [GoodOrientation.coe_perm_apply, petrieMatrixEndpoints_appendZeroCol]
    by_cases hi : Even (i : ℕ) <;> simp [cycleCaseSecond_apply, S₂, hi]
  have hdiff_full : ((cycleCaseSecond hA).invCount : ℤ) - ((cycleCaseFirst hA).invCount : ℤ) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) *
        (((petrieMatrixEndpoints A i).2 : ℤ) - (i : ℤ)) := by
    rw [hinv₁, hinv₂, Nat.cast_sum, Nat.cast_sum]
    have hdisj : Disjoint S₂ S₁ := by
      rw [disjoint_filter]; intro i _ he ho; exact Nat.not_odd_iff_even.mpr he ho
    have hunion : S₂ ∪ S₁ = univ := by
      ext i; simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact Nat.even_or_odd (i : ℕ)
    conv_rhs => rw [← hunion, sum_union hdisj]
    have hs2 : ∑ i ∈ S₂, (-1 : ℤ) ^ (i : ℕ) * (((petrieMatrixEndpoints A i).2 : ℤ) - (i : ℤ)) =
        ∑ i ∈ S₂, ((((petrieMatrixEndpoints A i).2 : ℕ) - (i : ℕ) : ℕ) : ℤ) :=
      sum_congr rfl fun i hi ↦ by
        rw [((mem_filter.mp hi).2).neg_one_pow, one_mul, Int.ofNat_sub (hb_ge i)]
    have hs1 : ∑ i ∈ S₁, (-1 : ℤ) ^ (i : ℕ) * (((petrieMatrixEndpoints A i).2 : ℤ) - (i : ℤ)) =
        -(∑ i ∈ S₁, ((((petrieMatrixEndpoints A i).2 : ℕ) - (i : ℕ) : ℕ) : ℤ)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi ↦ by
        rw [((mem_filter.mp hi).2).neg_one_pow, Int.ofNat_sub (hb_ge i)]; ring
    rw [hs2, hs1]; ring
  have hupper_bal : ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) *
      (((petrieMatrixEndpoints A i.castSucc).2 : ℤ) - ((i : ℤ) + 1)) = 0 := by
    let U : Finset (Fin (m + 1) × Fin (m + 1)) :=
      univ.filter fun p ↦ (p.1 : ℕ) < (p.2 : ℕ) ∧ A p.1.castSucc p.2 = 1
    let ω := cyclePetrieMotzkinPath hA
    have hRB := card_even_latticePointsBelow_eq_card_odd (isRedBlue_cyclePetrieMotzkinPath hA)
    have hheight_j : ∀ j : Fin (m + 1), ω.height j = (j : ℕ) - (colStart A j : ℕ) := fun j ↦ by
      rw [cyclePetrieMotzkinPath_height]
      have hs := colStart_add_colEnd hA j
      have hle := colStart_le_val hA j; omega
    have hmemU_col : ∀ i j : Fin (m + 1),
        (i, j) ∈ U ↔ (colStart A j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (j : ℕ) := fun i j ↦ by
      simp only [U, mem_filter, mem_univ, true_and]
      rw [congrFun (col_eq_intervalVec hA j) i.castSucc,
        intervalVec_of_le (colStart_lt_colEnd hA j).le]
      have hge := val_add_two_le_colEnd hA j
      split_ifs with hm
      · simp only [Fin.val_castSucc] at hm; exact ⟨fun h ↦ ⟨hm.1, h.1⟩, fun h ↦ ⟨h.2, rfl⟩⟩
      · simp only [Fin.val_castSucc] at hm
        exact ⟨fun h ↦ by simp at h, fun h ↦ (hm ⟨h.1, by omega⟩).elim⟩
    have hbij_par (P : ℕ → Prop) (Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
        (hPQ : ∀ i j : ℕ, i < j → (P i ↔ Q (j + (j - 1 - i)))) :
        #(U.filter fun p ↦ P (p.1 : ℕ)) =
          #((latticePointsBelow ω).filter fun pt ↦ Q ((pt.1 : ℕ) + pt.2)) := by
      refine card_bij (fun p _ ↦ (p.2, (p.2 : ℕ) - 1 - (p.1 : ℕ)))
        (fun ⟨i, j⟩ hp ↦ ?_) (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq ↦ ?_) (fun ⟨j, y⟩ hpt ↦ ?_)
      · obtain ⟨hpU, hPi⟩ := mem_filter.mp hp
        obtain ⟨hcs, hij⟩ := (hmemU_col i j).mp hpU
        refine mem_filter.mpr ⟨(mem_latticePointsBelow ω _).mpr ?_, (hPQ i.1 j.1 hij).mp hPi⟩
        rw [hheight_j j]; dsimp; omega
      · obtain ⟨h1U, _⟩ := mem_filter.mp h₁; obtain ⟨h2U, _⟩ := mem_filter.mp h₂
        have hij₁ : (i₁ : ℕ) < (j₁ : ℕ) := ((hmemU_col i₁ j₁).mp h1U).2
        have hij₂ : (i₂ : ℕ) < (j₂ : ℕ) := ((hmemU_col i₂ j₂).mp h2U).2
        dsimp only at heq; obtain ⟨hj_eq, hy_eq⟩ := Prod.mk.inj heq
        have hjv : (j₁ : ℕ) = (j₂ : ℕ) := congrArg Fin.val hj_eq
        have hy_nat : ((j₁ : ℕ) - 1 - (i₁ : ℕ)) = ((j₂ : ℕ) - 1 - (i₂ : ℕ)) := hy_eq
        have hi_eq : (i₁ : ℕ) = (i₂ : ℕ) := by
          zify [show (i₁ : ℕ) + 1 ≤ (j₁ : ℕ) from hij₁,
            show (i₂ : ℕ) + 1 ≤ (j₂ : ℕ) from hij₂,
            show 1 ≤ (j₁ : ℕ) from by omega, show 1 ≤ (j₂ : ℕ) from by omega] at hy_nat hjv ⊢
          omega
        exact Prod.ext (Fin.ext hi_eq) hj_eq
      · obtain ⟨hptL, hQ⟩ := mem_filter.mp hpt
        have hy := (mem_latticePointsBelow ω (j, y)).mp hptL
        rw [hheight_j j] at hy; dsimp at hy
        have hle_j := colStart_le_val hA j
        let i : Fin (m + 1) := ⟨(j : ℕ) - 1 - y, by have := j.isLt; omega⟩
        have hij : (i : ℕ) < (j : ℕ) := by dsimp [i]; omega
        have hiU : (i, j) ∈ U := (hmemU_col i j).mpr ⟨by dsimp [i]; omega, hij⟩
        have hy_inv : (j : ℕ) - 1 - (i : ℕ) = y := by dsimp [i]; omega
        exact ⟨(i, j), mem_filter.mpr ⟨hiU, (hPQ i.1 j.1 hij).mpr (by rwa [hy_inv])⟩,
          Prod.ext rfl hy_inv⟩
    have hcard_ev_od : #(U.filter fun p ↦ Even (p.1 : ℕ)) =
        #(U.filter fun p ↦ Odd (p.1 : ℕ)) := by
      have h1 := hbij_par Even Odd fun i j _ ↦
        ⟨fun ⟨q, hq⟩ ↦ ⟨j - 1 - q, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨j - 1 - q, by omega⟩⟩
      have h2 := hbij_par Odd Even fun i j _ ↦
        ⟨fun ⟨q, hq⟩ ↦ ⟨j - 1 - q, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨j - 1 - q, by omega⟩⟩
      rw [h1, h2]; exact hRB.symm
    have hrow_count : ∀ i : Fin (m + 1),
        #(univ.filter fun j : Fin (m + 1) ↦ (i, j) ∈ U) =
          ((petrieMatrixEndpoints A i.castSucc).2 : ℕ) - ((i : ℕ) + 1) := fun i ↦ by
      have hlt := hA.row_lt (Nat.succ_pos m) i.castSucc
      have hrow := hA.isPetrieMatrix.intervalVec_petrieMatrixEndpoints i.castSucc
      have hb_top := Nat.lt_succ_iff.mp (petrieMatrixEndpoints A i.castSucc).2.isLt
      rw [← Nat.card_Ico ((i : ℕ) + 1) ((petrieMatrixEndpoints A i.castSucc).2 : ℕ)]
      refine card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ?_)
      · obtain ⟨hij, hA1⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
        rw [← congrFun hrow j, intervalVec_of_le hlt.le] at hA1
        split_ifs at hA1 with hm
        · exact mem_Ico.mpr ⟨Nat.succ_le_of_lt hij, hm.2⟩
        · simp at hA1
      · obtain ⟨hx1, hx2⟩ := mem_Ico.mp hx
        let j : Fin (m + 1) := ⟨x, lt_of_lt_of_le hx2 hb_top⟩
        refine ⟨j, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hx1, ?_⟩⟩, rfl⟩
        rw [← congrFun hrow j, intervalVec_of_le hlt.le]
        exact ite_eq_left ⟨le_trans (hmid i).1 (by dsimp [j]; omega), hx2⟩
    have hsum_U : ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) *
        (((petrieMatrixEndpoints A i.castSucc).2 : ℤ) - ((i : ℤ) + 1)) =
        (#(U.filter fun p ↦ Even (p.1 : ℕ)) : ℤ) -
          (#(U.filter fun p ↦ Odd (p.1 : ℕ)) : ℤ) := by
      have hcast_i : ∀ i : Fin (m + 1),
          (((petrieMatrixEndpoints A i.castSucc).2 : ℤ) - ((i : ℤ) + 1)) =
            (#(univ.filter fun j : Fin (m + 1) ↦ (i, j) ∈ U) : ℤ) := fun i ↦ by
        rw [hrow_count i, Int.ofNat_sub (hmid i).2, Nat.cast_add, Nat.cast_one]
      simp_rw [hcast_i]
      have hpart_par (P : ℕ → Prop) [DecidablePred P] :
          (#(U.filter fun p ↦ P (p.1 : ℕ)) : ℤ) =
            ∑ i : Fin (m + 1), if P (i : ℕ) then
              (#(univ.filter fun j : Fin (m + 1) ↦ (i, j) ∈ U) : ℤ) else 0 := by
        have hbi : U.filter (fun p ↦ P (p.1 : ℕ)) =
            (univ.filter fun i : Fin (m + 1) ↦ P (i : ℕ)).biUnion fun i ↦
              (univ.filter fun j : Fin (m + 1) ↦ (i, j) ∈ U).image fun j ↦ (i, j) := by
          ext ⟨i, j⟩
          simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨hU, hP⟩ ↦ ⟨i, hP, j, hU, rfl, rfl⟩,
            fun ⟨_, hP, _, hU, rfl, rfl⟩ ↦ ⟨hU, hP⟩⟩
        rw [hbi, card_biUnion]
        · rw [Nat.cast_sum, sum_filter]
          refine sum_congr rfl fun i _ ↦ ?_
          split_ifs with hP
          · rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
          · rfl
        · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [disjoint_left]; intro pt h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (Prod.mk.inj heq).1.symm
      rw [hpart_par Even, hpart_par Odd, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simp [he, Nat.not_odd_iff_even.mpr he, he.neg_one_pow]
      · simp [ho, Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]
    rw [hsum_U, hcard_ev_od, sub_self]
  rw [hdiff_full, Fin.sum_univ_castSucc]
  have hlast_term : (-1 : ℤ) ^ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) *
      (((petrieMatrixEndpoints A (Fin.last (m + 1))).2 : ℤ) - ((Fin.last (m + 1) : ℕ) : ℤ)) =
      0 := by
    simp [hblast]
  rw [hlast_term, add_zero]
  have hsplit_one : ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i.castSucc : ℕ) *
      (((petrieMatrixEndpoints A i.castSucc).2 : ℤ) - (i.castSucc : ℤ)) =
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) *
        (((petrieMatrixEndpoints A i.castSucc).2 : ℤ) - ((i : ℤ) + 1))) +
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by simp only [Fin.val_castSucc]; ring
  rw [hsplit_one, hupper_bal, zero_add]
  have haltsum : ∀ K : ℕ, ∑ i : Fin K, (-1 : ℤ) ^ (i : ℕ) = if Odd K then 1 else 0 := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      rcases Nat.even_or_odd K with he | ho
      · simp [Nat.not_odd_iff_even.mpr he, he.add_one, he.neg_one_pow]
      · simp [ho, Nat.not_odd_iff_even.mpr (ho.add_odd odd_one), ho.neg_one_pow]
  rw [haltsum (m + 1)]
  rcases Nat.even_or_odd (m + 2) with he | ho
  · obtain ⟨q, hq⟩ := he
    simp [show Even (m + 2) from ⟨q, hq⟩, show Odd (m + 1) from ⟨q - 1, by omega⟩]
  · obtain ⟨q, hq⟩ := ho
    simp [Nat.not_even_iff_odd.mpr ⟨q, hq⟩,
      Nat.not_odd_iff_even.mpr (show Even (m + 1) from ⟨q, by omega⟩)]

end CycleCase

section InvoChangeWeight
/-! ### 3. Cycle-Reversal Weight-Change Theorem (`thm:InvoChangeWeight`) -/

/-- When `GoodOrientation ep` is nonempty, every cycle `c` of `petrieGraphOfEndpoints ep` avoids
`Fin.last n` and defines an `IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_of_petrieGraphOfEndpoints_isCycle {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)} (hne : Nonempty (GoodOrientation ep))
    {u : Fin (n + 1)} {c : (petrieGraphOfEndpoints ep).Walk u u} (hc : c.IsCycle) :
    Fin.last n ∉ c.support ∧ IsCycleEdgeSet ep c.edges.toFinset := by
  have hcard_ne : Fintype.card (GoodOrientation ep) ≠ 0 := Fintype.card_ne_zero
  obtain ⟨hTree, -, -⟩ := card_goodOrientation_ne_zero_spec ep hcard_ne
  let G := petrieGraphOfEndpoints ep
  have hlast : Fin.last n ∉ c.support := by
    intro hmem
    let Cr := G.connectedComponentOf (Fin.last n)
      (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n))
    obtain ⟨_, r, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp hmem
    have hv_sub : ∀ x ∈ c.support, x ∈ V(Cr.1) := fun x hx ↦ by
      obtain ⟨q₁, _, _⟩ := Graph.Walk.mem_support_iff_exists_append.mp hx
      exact (G.mem_vertexSet_connectedComponentOf_iff _).mpr
        ((r.append q₁).reachable (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)))
    have he_sub : ∀ e, e ∈ c.edges → e ∈ E(Cr.1) := fun e he ↦ by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
      have hlt : idx < c.length := by rwa [← c.length_edges]
      have hlk := walk_isLink_getElem c idx hlt
      exact Cr.property.isClosedSubgraph.closed hlk.inc_left
        (hv_sub _ (List.getElem_mem _))
    have hcCr := (Graph.Walk.isCycle_transfer Cr.property.le c he_sub).mpr hc
    exact (Graph.isForest_def.mp hTree.isForest) (c.transfer Cr.property.le he_sub) hcCr
  exact ⟨hlast, isCycleEdgeSet_of_walk_isCycle hc hlast⟩

/-- When `GoodOrientation (petrieMatrixEndpoints P)` is nonempty, every cycle `c` of
`petrieGraph P` avoids `Fin.last n` and defines an `IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_of_petrieGraph_isCycle {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hne : Nonempty (GoodOrientation (petrieMatrixEndpoints P)))
    {u : Fin (n + 1)} {c : (petrieGraph P).Walk u u} (hc : c.IsCycle) :
    Fin.last n ∉ c.support ∧ IsCycleEdgeSet (petrieMatrixEndpoints P) c.edges.toFinset := by
  generalize hG : petrieGraph P = G at c hc
  rw [petrieGraph_def P] at hG; subst hG
  exact isCycleEdgeSet_of_petrieGraphOfEndpoints_isCycle hne hc

private theorem cycle_cut_balance {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hle : ∀ i, (ep i).1 ≤ (ep i).2) {C : Finset (Fin n)} {k : ℕ} (hk : 0 < k)
    (es : Fin k → Fin n) (vs : Fin k → Fin (n + 1)) (hes : Function.Injective es)
    (hCmem : ∀ i, i ∈ C ↔ i ∈ Set.range es)
    (hlink : ∀ r : Fin k, (petrieGraphOfEndpoints ep).IsLink (es r) (vs r)
      (vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩))
    (σ : GoodOrientation ep)
    (hdich : (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs r) ∨
      (∀ r : Fin k, orientTail (ep (es r)) (σ.1 (es r)) = vs ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩))
    (w : Fin (n + 1)) (hw : w ∉ univ.image vs) :
    #(C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = true) =
      #(C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = false) := by
  let nxt (r : Fin k) : Fin k := ⟨(r.1 + 1) % k, Nat.mod_lt _ hk⟩
  have hnxt_bij : Function.Bijective nxt := (Finite.injective_iff_bijective).mp (nxt_inj hk)
  let ind (r : Fin k) : ℤ := if vs r < w then 1 else 0
  have hvs_ne : ∀ r : Fin k, vs r ≠ w := fun r hr ↦ hw (hr ▸ mem_image_of_mem _ (mem_univ r))
  have htel : ∑ r : Fin k, (ind (nxt r) - ind r) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]; exact Equiv.sum_comp (Equiv.ofBijective nxt hnxt_bij) ind
  have hC_es : C = univ.image es := by ext i; simp [hCmem]
  have hcount : ∀ b : Bool, (#(C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = b) : ℤ) =
      ∑ r : Fin k, if (ep (es r)).1 < w ∧ w < (ep (es r)).2 ∧ σ.1 (es r) = b then 1 else 0 :=
    fun b ↦ by
      rw [hC_es, filter_image, card_image_of_injective _ hes, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  have hzero : (#(C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = true) : ℤ) -
      (#(C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = false) : ℤ) = 0 := by
    rw [hcount true, hcount false, ← sum_sub_distrib]
    have hstep : ∀ (r : Fin k) (b : Bool),
        orientTail (ep (es r)) (σ.1 (es r)) = (if b then vs (nxt r) else vs r) →
        ((if (ep (es r)).1 < w ∧ w < (ep (es r)).2 ∧ σ.1 (es r) = true then (1 : ℤ) else 0) -
          (if (ep (es r)).1 < w ∧ w < (ep (es r)).2 ∧ σ.1 (es r) = false then 1 else 0)) =
        (if b then ind r - ind (nxt r) else ind (nxt r) - ind r) := by
      intro r b htail
      have hlk := (isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r)
      dsimp only [ind]
      rcases (hle (es r)).eq_or_lt with heq | hlt
      · have hv : vs r = vs (nxt r) := by
          rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, heq]
        have hne_f : ¬ ((ep (es r)).1 < w ∧ w < (ep (es r)).2) := by rw [heq]; omega
        have hif : ∀ b₀ : Bool,
            (if (ep (es r)).1 < w ∧ w < (ep (es r)).2 ∧ σ.1 (es r) = b₀ then (1 : ℤ) else 0) =
              0 :=
          fun b₀ ↦ ite_eq_right fun h ↦ hne_f ⟨h.1, h.2.1⟩
        rw [hif true, hif false, hv]; cases b <;> simp
      · have hcut_id : ∀ {u v : Fin (n + 1)} (s : Bool), u < v → u ≠ w → v ≠ w →
            ((if u < w ∧ w < v ∧ s = true then (1 : ℤ) else 0) -
              (if u < w ∧ w < v ∧ s = false then 1 else 0)) =
            (if s then -1 else 1) *
              ((if v < w then (1 : ℤ) else 0) - (if u < w then 1 else 0)) := by
          intro u v s huv hu hv
          rcases hu.lt_or_gt with huw | huw <;> rcases hv.lt_or_gt with hvw | hvw
          · cases s <;> simp [huw, not_lt_of_gt hvw, hvw]
          · cases s <;> simp [huw, hvw, not_lt_of_gt hvw]
          · exact False.elim (not_lt_of_gt (lt_trans huw huv) hvw)
          · cases s <;> simp [not_lt_of_gt huw, not_lt_of_gt hvw]
        rcases hlk with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · have hs_eq : σ.1 (es r) = b := by
            cases b <;> cases hb : σ.1 (es r) <;> simp only [hb, Bool.false_eq_true, ite_true,
              ite_false, orientTail_true, orientTail_false, ← he1, ← he2] at htail
            · rfl
            · exact ((he1 ▸ he2 ▸ hlt).ne htail.symm).elim
            · exact ((he1 ▸ he2 ▸ hlt).ne htail).elim
            · rfl
          have h := hcut_id b (he1 ▸ he2 ▸ hlt) (hvs_ne r) (hvs_ne (nxt r))
          rw [hs_eq, ← he1, ← he2]; cases b <;> simpa [neg_sub] using h
        · have hs_eq : σ.1 (es r) = !b := by
            cases b <;> cases hb : σ.1 (es r) <;> simp only [hb, Bool.false_eq_true, ite_true,
              ite_false, orientTail_true, orientTail_false, ← he1, ← he2] at htail
            · exact ((he2 ▸ he1 ▸ hlt).ne htail).elim
            · rfl
            · rfl
            · exact ((he2 ▸ he1 ▸ hlt).ne htail.symm).elim
          have h := hcut_id (!b) (he2 ▸ he1 ▸ hlt) (hvs_ne (nxt r)) (hvs_ne r)
          rw [hs_eq, ← he1, ← he2]; cases b <;> simpa [neg_sub] using h
    rcases hdich with hl | hr
    · exact (sum_congr rfl fun r _ ↦ hstep r false (hl r)).trans htel
    · have hneg : ∑ r : Fin k, (ind r - ind (nxt r)) = 0 := by
        rw [sum_sub_distrib, sub_eq_zero]
        exact (Equiv.sum_comp (Equiv.ofBijective nxt hnxt_bij) ind).symm
      exact (sum_congr rfl fun r _ ↦ hstep r true (hr r)).trans hneg
  omega

private theorem invCount_decomp_cycle {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1))
    (C : Finset (Fin n)) (τ : GoodOrientation ep) :
    let tailOf : Fin n → Fin (n + 1) := fun i ↦ orientTail (ep i) (τ.1 i)
    τ.invCount =
      #((univ.inversions tailOf).filter fun p ↦ p.1 ∈ C ∧ p.2 ∈ C) +
      #((univ.inversions tailOf).filter fun p ↦ p.1 ∉ C ∧ p.2 ∉ C) +
      ∑ j ∈ univ \ C,
        #(C.filter fun i ↦ (i < j ∧ tailOf j < tailOf i) ∨
          (j < i ∧ tailOf i < tailOf j)) := by
  intro tailOf
  let I := univ.inversions tailOf
  let I_in := I.filter fun p ↦ p.1 ∈ C ∧ p.2 ∈ C
  let I_out := I.filter fun p ↦ p.1 ∉ C ∧ p.2 ∉ C
  let I_cr := I.filter fun p ↦ (p.1 ∈ C ∧ p.2 ∉ C) ∨ (p.1 ∉ C ∧ p.2 ∈ C)
  have hpartI : I = (I_in ∪ I_out) ∪ I_cr := by
    ext ⟨x, y⟩; simp only [I_in, I_out, I_cr, mem_union, mem_filter]
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> tauto
  have hdisj1 : Disjoint I_in I_out := by
    rw [disjoint_filter]; intro _ _ h1 h2; exact h2.1 h1.1
  have hdisj2 : Disjoint (I_in ∪ I_out) I_cr := by
    rw [disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [I_in, I_out, I_cr, mem_union, mem_filter] at h1 h2; tauto
  have hcr_card : #I_cr = ∑ j ∈ univ \ C,
      #(C.filter fun i ↦ (i < j ∧ tailOf j < tailOf i) ∨ (j < i ∧ tailOf i < tailOf j)) := by
    rw [← card_sigma]
    refine card_bij (fun p _ ↦ if p.1 ∈ C then ⟨p.2, p.1⟩ else ⟨p.1, p.2⟩)
      (fun ⟨x, y⟩ hp ↦ ?_) (fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq ↦ ?_) (fun ⟨j, i⟩ hji ↦ ?_)
    · obtain ⟨hinv, hcr⟩ := mem_filter.mp hp
      obtain ⟨_, _, hxy, htyx⟩ := Finset.mem_inversions.mp hinv
      by_cases hx : x ∈ C
      · have hy : y ∉ C := (hcr.resolve_right fun h ↦ h.1 hx).2
        rw [ite_eq_left hx]
        simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_filter]
        exact ⟨hy, hx, Or.inl ⟨hxy, htyx⟩⟩
      · have hy : y ∈ C := (hcr.resolve_left fun h ↦ hx h.1).2
        rw [ite_eq_right hx]
        simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_filter]
        exact ⟨hx, hy, Or.inr ⟨hxy, htyx⟩⟩
    · obtain ⟨hinv₁, _⟩ := mem_filter.mp h₁; obtain ⟨hinv₂, _⟩ := mem_filter.mp h₂
      have hxy₁ := (Finset.mem_inversions.mp hinv₁).2.2.1
      have hxy₂ := (Finset.mem_inversions.mp hinv₂).2.2.1
      dsimp only at heq
      by_cases hx₁ : x₁ ∈ C <;> by_cases hx₂ : x₂ ∈ C <;>
        simp only [hx₁, hx₂, ite_true, ite_false, Sigma.mk.injEq, heq_eq_eq] at heq
      · exact Prod.ext heq.2 heq.1
      · exfalso; rw [heq.1, heq.2] at hxy₁; exact lt_asymm hxy₁ hxy₂
      · exfalso; rw [heq.1, heq.2] at hxy₁; exact lt_asymm hxy₁ hxy₂
      · exact Prod.ext heq.1 heq.2
    · simp only [mem_sigma, mem_sdiff, mem_univ, true_and, mem_filter] at hji
      obtain ⟨hjC, hiC, hor⟩ := hji
      by_cases hij : i < j
      · have hwt : tailOf j < tailOf i := (hor.resolve_right fun h ↦ lt_asymm hij h.1).2
        refine ⟨(i, j), mem_filter.mpr ⟨Finset.mem_inversions.mpr
          ⟨mem_univ _, mem_univ _, hij, hwt⟩, Or.inl ⟨hiC, hjC⟩⟩, ?_⟩
        simp [hiC]
      · obtain ⟨hji_lt, htw⟩ := hor.resolve_left fun h ↦ hij h.1
        refine ⟨(j, i), mem_filter.mpr ⟨Finset.mem_inversions.mpr
          ⟨mem_univ _, mem_univ _, hji_lt, htw⟩, Or.inr ⟨hjC, hiC⟩⟩, ?_⟩
        simp [hjC]
  rw [GoodOrientation.invCount_def]
  change #I = _
  rw [hpartI, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hcr_card]

private theorem invoChangeWeight_aux {n : ℕ} {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hle : ∀ i, (ep i).1 ≤ (ep i).2)
    (hmono : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ ≤ i₂ → (ep i₁).1 < (ep i₁).2 → (ep i₂).1 < (ep i₂).2 →
      (ep i₁).1 ≤ (ep i₂).1 ∧ (ep i₁).2 ≤ (ep i₂).2)
    (hloop : ∀ j : Fin n, (ep j).1 = (ep j).2 →
      ep j = (0, 0) ∨ ((∀ i ≤ j, (ep i).2 ≤ (ep j).2) ∧ (∀ i ≥ j, (ep j).1 ≤ (ep i).1)))
    (σ : GoodOrientation ep) {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C)
    (hC_ne : C.Nonempty) :
    let i₀ := C.min' hC_ne
    let s : ℤ := if σ.1 i₀ = false then 1 else -1
    (((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
        s * (if Odd C.card then 1 else 0)) ∧
      (((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
        s * (if Even C.card then 1 else 0)) := by
  intro i₀ s
  have hσ_inj := ((isGoodOrientation_iff ep σ.1).mp σ.2).2
  let σ' := GoodOrientation.reverseCycle hC σ
  have hsize_split : (σ'.size : ℤ) - (σ.size : ℤ) =
      (#(C.filter fun i ↦ σ'.1 i = true) : ℤ) - (#(C.filter fun i ↦ σ.1 i = true) : ℤ) := by
    have hpart (τ : GoodOrientation ep) :
        (τ.size : ℤ) = (#(C.filter fun i ↦ τ.1 i = true) : ℤ) +
          (#((univ \ C).filter fun i ↦ τ.1 i = true) : ℤ) := by
      rw [GoodOrientation.size_def, ← Nat.cast_add, ← card_union_of_disjoint
        (disjoint_filter_filter disjoint_sdiff_self_right), ← filter_union,
        union_sdiff_of_subset (subset_univ C)]
    have hout : (univ \ C).filter (fun i ↦ σ'.1 i = true) =
        (univ \ C).filter (fun i ↦ σ.1 i = true) := by
      ext i; simp only [mem_filter, mem_sdiff, mem_univ, true_and, σ',
        GoodOrientation.reverseCycle_apply]
      exact and_congr_right fun hi ↦ by rw [ite_eq_right hi]
    rw [hpart σ', hpart σ, hout]; ring
  obtain ⟨k, hk, es, vs, hes, hvs, hlast, hCmem, hlink⟩ := (isCycleEdgeSet_iff ep C).mp hC
  have hCcard : C.card = k := by
    have hCeq : C = univ.image es := by ext i; simp [hCmem]
    rw [hCeq, card_image_of_injective _ hes, card_fin]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hC_sing : C = {i₀} := card_eq_one.mp hCcard |>.elim fun a ha ↦ by
      have hi₀_mem : i₀ ∈ C := C.min'_mem hC_ne
      rw [ha] at hi₀_mem ⊢; rw [mem_singleton.mp hi₀_mem]
    have hi₀_es : es 0 = i₀ := by
      have hm : es 0 ∈ C := (hCmem _).mpr ⟨0, rfl⟩
      rwa [hC_sing, mem_singleton] at hm
    have hl0 := hlink 0
    simp only [Nat.mod_one, Fin.mk_zero, isLink_petrieGraphOfEndpoints_iff] at hl0
    rw [hi₀_es] at hl0
    have hep_eq : (ep i₀).1 = (ep i₀).2 := by
      rcases hl0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1.symm.trans h2; exact h2.symm.trans h1]
    have hperm_eq : σ'.perm = σ.perm := by
      ext i; rw [σ'.coe_perm_apply, σ.coe_perm_apply]
      by_cases hi : i ∈ C
      · have hii₀ : i = i₀ := mem_singleton.mp (hC_sing ▸ hi)
        subst hii₀
        rw [GoodOrientation.reverseCycle_apply, ite_eq_left (hC_sing ▸ mem_singleton_self i₀)]
        cases σ.1 i₀ <;> simp [hep_eq]
      · rw [GoodOrientation.reverseCycle_apply, ite_eq_right hi]
    have hinv_eq : σ'.invCount = σ.invCount := by
      rw [σ'.invCount_eq_inversions_perm, σ.invCount_eq_inversions_perm, hperm_eq]
    rw [hCcard, hinv_eq, sub_self, hsize_split, hC_sing]
    refine ⟨?_, by simp⟩
    have hσ'0 : σ'.1 i₀ = !σ.1 i₀ := by
      simp [σ', GoodOrientation.reverseCycle_apply, hC_sing]
    rw [filter_singleton, filter_singleton, hσ'0]
    cases hb : σ.1 i₀ <;> simp [s, hb]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    let V : Finset (Fin (n + 1)) := univ.image vs
    have hVcard : V.card = m + 2 := by rw [card_image_of_injective _ hvs, card_fin]
    let eEmb : Fin (m + 2) ↪o Fin n := C.orderEmbOfFin hCcard
    let vEmb : Fin (m + 2) ↪o Fin (n + 1) := V.orderEmbOfFin hVcard
    have heEmb_zero : eEmb 0 = i₀ := C.orderEmbOfFin_zero hCcard (by omega)
    have heEmb_mem : ∀ r : Fin (m + 2), eEmb r ∈ C := fun r ↦ orderEmbOfFin_mem C hCcard r
    have hends_in_V : ∀ i ∈ C,
        (ep i).1 ∈ V ∧ (ep i).2 ∈ V ∧ (ep i).1 < (ep i).2 := fun i hi ↦ by
      obtain ⟨r, rfl⟩ := (hCmem i).mp hi
      have hl := (isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r)
      have hne_nxt : vs r ≠ vs ⟨(r.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
        have hv := congrArg Fin.val (hvs h); dsimp at hv
        rcases Nat.lt_or_eq_of_le (show r.1 + 1 ≤ m + 2 from r.2) with h1 | h1
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [h1, Nat.mod_self] at hv; omega
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ mem_image_of_mem _ (mem_univ _), h2 ▸ mem_image_of_mem _ (mem_univ _),
          lt_of_le_of_ne (hle (es r)) (h1 ▸ h2 ▸ hne_nxt)⟩
      · exact ⟨h2 ▸ mem_image_of_mem _ (mem_univ _), h1 ▸ mem_image_of_mem _ (mem_univ _),
          lt_of_le_of_ne (hle (es r)) (h2 ▸ h1 ▸ hne_nxt.symm)⟩
    have hvEmb_surj : ∀ v ∈ V, ∃ r : Fin (m + 2), vEmb r = v := fun v hv ↦ by
      have hmem : v ∈ (V : Set (Fin (n + 1))) := hv
      rwa [← range_orderEmbOfFin V hVcard] at hmem
    have heEmb_surj : ∀ i ∈ C, ∃ r : Fin (m + 2), eEmb r = i := fun i hi ↦ by
      have hmem : i ∈ (C : Set (Fin n)) := hi
      rwa [← range_orderEmbOfFin C hCcard] at hmem
    let ra (r : Fin (m + 2)) : Fin (m + 2) :=
      (hvEmb_surj (ep (eEmb r)).1 (hends_in_V (eEmb r) (heEmb_mem r)).1).choose
    let rb (r : Fin (m + 2)) : Fin (m + 2) :=
      (hvEmb_surj (ep (eEmb r)).2 (hends_in_V (eEmb r) (heEmb_mem r)).2.1).choose
    have hra : ∀ r, vEmb (ra r) = (ep (eEmb r)).1 := fun r ↦
      (hvEmb_surj _ (hends_in_V (eEmb r) (heEmb_mem r)).1).choose_spec
    have hrb : ∀ r, vEmb (rb r) = (ep (eEmb r)).2 := fun r ↦
      (hvEmb_surj _ (hends_in_V (eEmb r) (heEmb_mem r)).2.1).choose_spec
    have hrab : ∀ r, ra r < rb r := fun r ↦
      vEmb.lt_iff_lt.mp ((hra r).symm ▸ (hrb r).symm ▸ (hends_in_V (eEmb r) (heEmb_mem r)).2.2)
    have hra_mono : Monotone ra := fun r₁ r₂ hr ↦
      vEmb.le_iff_le.mp ((hra r₁).symm ▸ (hra r₂).symm ▸
        (hmono (eEmb.monotone hr) (hends_in_V _ (heEmb_mem r₁)).2.2
          (hends_in_V _ (heEmb_mem r₂)).2.2).1)
    have hrb_mono : Monotone rb := fun r₁ r₂ hr ↦
      vEmb.le_iff_le.mp ((hrb r₁).symm ▸ (hrb r₂).symm ▸
        (hmono (eEmb.monotone hr) (hends_in_V _ (heEmb_mem r₁)).2.2
          (hends_in_V _ (heEmb_mem r₂)).2.2).2)
    let A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ :=
      Matrix.of fun r j ↦ intervalVec (ra r) (rb r) j
    have hA_TP : IsTotallyPetrie A :=
      isTotallyPetrie_of_monotone_intervalVec ra rb hra_mono hrb_mono fun r ↦ (hrab r).le
    have hA_endpoints : ∀ r : Fin (m + 2),
        vEmb (petrieMatrixEndpoints A r).1 = (ep (eEmb r)).1 ∧
        vEmb (petrieMatrixEndpoints A r).2 = (ep (eEmb r)).2 := fun r ↦ by
      have hep_eq := petrieMatrixEndpoints_eq_of_lt A r (hrab r) (funext fun _ ↦ rfl)
      rw [hep_eq]; exact ⟨hra r, hrb r⟩
    have hA_cyc : IsCyclePetrieMatrix A := by
      rw [isCyclePetrieMatrix_iff]; refine ⟨hA_TP, ?_⟩
      rw [isCycleEdgeSet_iff]
      let esA : Fin (m + 2) → Fin (m + 2) := fun r ↦
        (heEmb_surj (es r) ((hCmem _).mpr ⟨r, rfl⟩)).choose
      have hesA_eq : ∀ r, eEmb (esA r) = es r := fun r ↦
        (heEmb_surj (es r) ((hCmem _).mpr ⟨r, rfl⟩)).choose_spec
      let vsA : Fin (m + 2) → Fin (m + 3) := fun r ↦
        ((hvEmb_surj (vs r) (mem_image_of_mem _ (mem_univ r))).choose).castSucc
      have hvsA_eq : ∀ r, vEmb ((hvEmb_surj (vs r) (mem_image_of_mem _ (mem_univ r))).choose) =
          vs r := fun r ↦ (hvEmb_surj (vs r) (mem_image_of_mem _ (mem_univ r))).choose_spec
      have hesA_inj : Function.Injective esA := fun r₁ r₂ h ↦
        hes ((hesA_eq r₁).symm.trans ((congrArg eEmb h).trans (hesA_eq r₂)))
      have hvsA_inj : Function.Injective vsA := fun r₁ r₂ h ↦
        hvs ((hvsA_eq r₁).symm.trans
          ((congrArg vEmb (Fin.castSucc_injective _ h)).trans (hvsA_eq r₂)))
      refine ⟨m + 2, by omega, esA, vsA, hesA_inj, hvsA_inj,
        fun _ ↦ Fin.castSucc_ne_last _,
        fun r ↦ ⟨fun _ ↦ ((Finite.injective_iff_bijective).mp hesA_inj).2 r, fun _ ↦ mem_univ r⟩,
        fun r ↦ ?_⟩
      rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol]
      simp only [vsA, Fin.castSucc_inj]
      rw [← vEmb.injective.eq_iff, ← vEmb.injective.eq_iff, ← vEmb.injective.eq_iff,
        ← vEmb.injective.eq_iff, (hA_endpoints (esA r)).1, (hA_endpoints (esA r)).2,
        hesA_eq r, hvsA_eq r, hvsA_eq _]
      exact (isLink_petrieGraphOfEndpoints_iff _ _ _ _).mp (hlink r)
    obtain ⟨hout_σ, hdich_σ⟩ := cycle_tail_dichotomy (by omega) es vs hes hCmem hlink σ
    let σA : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A)) :=
      ⟨fun r ↦ σ.1 (eEmb r), by
        rw [isGoodOrientation_iff]
        have htail_lift : ∀ r : Fin (m + 2),
            vEmb ⟨(orientTail (petrieMatrixEndpoints (appendZeroCol A) r) (σ.1 (eEmb r))).1, by
              rw [petrieMatrixEndpoints_appendZeroCol]
              cases σ.1 (eEmb r) <;> simp⟩ =
              orientTail (ep (eEmb r)) (σ.1 (eEmb r)) := fun r ↦ by
          have hl := petrieMatrixEndpoints_appendZeroCol A r
          cases hσr : σ.1 (eEmb r)
          · simp only [orientTail_false, congrArg Prod.fst hl, Fin.val_castSucc, Fin.eta]
            exact (hA_endpoints r).1
          · simp only [orientTail_true, congrArg Prod.snd hl, Fin.val_castSucc, Fin.eta]
            exact (hA_endpoints r).2
        refine ⟨fun r ↦ by
            rw [petrieMatrixEndpoints_appendZeroCol]; cases σ.1 (eEmb r) <;> simp,
          fun r₁ r₂ heq ↦ ?_⟩
        dsimp only at heq
        have hveq : orientTail (ep (eEmb r₁)) (σ.1 (eEmb r₁)) =
            orientTail (ep (eEmb r₂)) (σ.1 (eEmb r₂)) := by
          rw [← htail_lift r₁, ← htail_lift r₂]; congr 2; exact congrArg Fin.val heq
        exact eEmb.injective (hσ_inj hveq)⟩
    let σA' := GoodOrientation.reverseCycle (isCycleEdgeSet_of_isCyclePetrie hA_cyc) σA
    have hσA'_apply : ∀ r : Fin (m + 2), σA'.1 r = σ'.1 (eEmb r) := fun r ↦ by
      simp [σA', σA, σ', GoodOrientation.reverseCycle_apply, heEmb_mem r]
    have hsize_red : (σ'.size : ℤ) - (σ.size : ℤ) = (σA'.size : ℤ) - (σA.size : ℤ) := by
      rw [hsize_split, GoodOrientation.size_def, GoodOrientation.size_def]
      have hcard_eq : ∀ f : Fin n → Bool,
          #(C.filter fun i ↦ f i = true) =
            #(univ.filter fun r : Fin (m + 2) ↦ f (eEmb r) = true) :=
        fun f ↦ card_bij (fun i hi ↦ (heEmb_surj i (mem_filter.mp hi).1).choose)
          (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, by
            rw [(heEmb_surj i (mem_filter.mp hi).1).choose_spec]; exact (mem_filter.mp hi).2⟩)
          (fun i₁ h₁ i₂ h₂ heq ↦ by
            rw [← (heEmb_surj i₁ (mem_filter.mp h₁).1).choose_spec,
              ← (heEmb_surj i₂ (mem_filter.mp h₂).1).choose_spec, heq])
          (fun r hr ↦ ⟨eEmb r, mem_filter.mpr ⟨heEmb_mem r, (mem_filter.mp hr).2⟩,
            eEmb.injective (heEmb_surj _ (heEmb_mem r)).choose_spec⟩)
      rw [hcard_eq σ'.1, hcard_eq σ.1]
      congr 2; congr 1; ext r; simp [hσA'_apply]
    have hcross_eq : σ'.invCount + σA.invCount = σ.invCount + σA'.invCount := by
      let tailOf (τ : GoodOrientation ep) (i : Fin n) : Fin (n + 1) :=
        orientTail (ep i) (τ.1 i)
      have hconv : ∀ (τ : GoodOrientation ep) r,
          vEmb (orientTail (petrieMatrixEndpoints A r) (τ.1 (eEmb r))) = tailOf τ (eEmb r) :=
        fun τ r ↦ by
          dsimp [tailOf]
          cases τ.1 (eEmb r) <;> [simpa using (hA_endpoints r).1; simpa using (hA_endpoints r).2]
      have hin_C_equiv : ∀ (τ : GoodOrientation ep)
          (τA : GoodOrientation (petrieMatrixEndpoints (appendZeroCol A))),
          (∀ r, τA.1 r = τ.1 (eEmb r)) →
          #((univ.inversions (tailOf τ)).filter fun p ↦ p.1 ∈ C ∧ p.2 ∈ C) = τA.invCount :=
        fun τ τA hτA ↦ by
          rw [GoodOrientation.invCount_def]
          refine card_bij
            (fun p hp ↦ ((heEmb_surj p.1 (mem_filter.mp hp).2.1).choose,
              (heEmb_surj p.2 (mem_filter.mp hp).2.2).choose))
            (fun ⟨i₁, i₂⟩ hp ↦ ?_) (fun ⟨i₁, i₂⟩ h₁ ⟨j₁, j₂⟩ h₂ heq ↦ ?_)
            (fun ⟨r₁, r₂⟩ hr ↦ ?_)
          · obtain ⟨hinv, hi₁, hi₂⟩ := mem_filter.mp hp
            obtain ⟨_, _, hij, htail_lt⟩ := Finset.mem_inversions.mp hinv
            let r₁ := (heEmb_surj i₁ hi₁).choose; let r₂ := (heEmb_surj i₂ hi₂).choose
            have hr₁ : eEmb r₁ = i₁ := (heEmb_surj i₁ hi₁).choose_spec
            have hr₂ : eEmb r₂ = i₂ := (heEmb_surj i₂ hi₂).choose_spec
            refine Finset.mem_inversions.mpr ⟨mem_univ _, mem_univ _,
              eEmb.lt_iff_lt.mp (by rw [hr₁, hr₂]; exact hij), ?_⟩
            rw [petrieMatrixEndpoints_appendZeroCol, petrieMatrixEndpoints_appendZeroCol,
              hτA r₁, hτA r₂]
            have hvlt : orientTail (petrieMatrixEndpoints A r₂) (τ.1 (eEmb r₂)) <
                orientTail (petrieMatrixEndpoints A r₁) (τ.1 (eEmb r₁)) :=
              vEmb.lt_iff_lt.mp (by rw [hconv τ r₁, hconv τ r₂, hr₁, hr₂]; exact htail_lt)
            have hcast_lt : ∀ r₁ r₂ b₁ b₂,
                orientTail (petrieMatrixEndpoints A r₂) b₂ <
                  orientTail (petrieMatrixEndpoints A r₁) b₁ →
                orientTail ((petrieMatrixEndpoints A r₂).1.castSucc,
                    (petrieMatrixEndpoints A r₂).2.castSucc) b₂ <
                  orientTail ((petrieMatrixEndpoints A r₁).1.castSucc,
                    (petrieMatrixEndpoints A r₁).2.castSucc) b₁ := fun _ _ b₁ b₂ h ↦ by
              cases b₁ <;> cases b₂ <;> simpa using h
            exact hcast_lt _ _ _ _ hvlt
          · obtain ⟨_, hi₁, hi₂⟩ := mem_filter.mp h₁; obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp h₂
            obtain ⟨eq1, eq2⟩ := Prod.mk.inj heq
            exact Prod.ext
              ((heEmb_surj i₁ hi₁).choose_spec.symm.trans
                ((congrArg eEmb eq1).trans (heEmb_surj j₁ hj₁).choose_spec))
              ((heEmb_surj i₂ hi₂).choose_spec.symm.trans
                ((congrArg eEmb eq2).trans (heEmb_surj j₂ hj₂).choose_spec))
          · obtain ⟨_, _, hr12, htail_lt⟩ := Finset.mem_inversions.mp hr
            refine ⟨(eEmb r₁, eEmb r₂), mem_filter.mpr ⟨Finset.mem_inversions.mpr
              ⟨mem_univ _, mem_univ _, eEmb.strictMono hr12, ?_⟩, heEmb_mem r₁, heEmb_mem r₂⟩,
              Prod.ext (eEmb.injective (heEmb_surj _ (heEmb_mem r₁)).choose_spec)
                (eEmb.injective (heEmb_surj _ (heEmb_mem r₂)).choose_spec)⟩
            rw [petrieMatrixEndpoints_appendZeroCol, petrieMatrixEndpoints_appendZeroCol,
              hτA r₁, hτA r₂] at htail_lt
            have hvlt : orientTail (petrieMatrixEndpoints A r₂) (τ.1 (eEmb r₂)) <
                orientTail (petrieMatrixEndpoints A r₁) (τ.1 (eEmb r₁)) := by
              have hcast_back : ∀ r₁ r₂ b₁ b₂,
                  orientTail ((petrieMatrixEndpoints A r₂).1.castSucc,
                      (petrieMatrixEndpoints A r₂).2.castSucc) b₂ <
                    orientTail ((petrieMatrixEndpoints A r₁).1.castSucc,
                      (petrieMatrixEndpoints A r₁).2.castSucc) b₁ →
                  orientTail (petrieMatrixEndpoints A r₂) b₂ <
                    orientTail (petrieMatrixEndpoints A r₁) b₁ := fun _ _ b₁ b₂ h ↦ by
                cases b₁ <;> cases b₂ <;> simpa using h
              exact hcast_back _ _ _ _ htail_lt
            rw [← hconv τ r₁, ← hconv τ r₂]; exact vEmb.strictMono hvlt
      have hout_out_eq :
          (univ.inversions (tailOf σ')).filter (fun p ↦ p.1 ∉ C ∧ p.2 ∉ C) =
            (univ.inversions (tailOf σ)).filter (fun p ↦ p.1 ∉ C ∧ p.2 ∉ C) := by
        ext ⟨i₁, i₂⟩
        simp only [mem_filter, mem_inversions, mem_univ, true_and, tailOf, σ',
          GoodOrientation.reverseCycle_apply]
        refine ⟨fun ⟨⟨h12, ht⟩, hn1, hn2⟩ ↦ ⟨⟨h12, ?_⟩, hn1, hn2⟩,
          fun ⟨⟨h12, ht⟩, hn1, hn2⟩ ↦ ⟨⟨h12, ?_⟩, hn1, hn2⟩⟩
        · rwa [ite_eq_right hn1, ite_eq_right hn2] at ht
        · rwa [ite_eq_right hn1, ite_eq_right hn2]
      have hcut_bal := cycle_cut_balance hle (by omega) es vs hes hCmem hlink σ hdich_σ
      have hcross_fixed : ∀ j ∉ C,
          #(C.filter fun i ↦ (i < j ∧ tailOf σ' j < tailOf σ' i) ∨
              (j < i ∧ tailOf σ' i < tailOf σ' j)) =
          #(C.filter fun i ↦ (i < j ∧ tailOf σ j < tailOf σ i) ∨
              (j < i ∧ tailOf σ i < tailOf σ j)) := fun j hj ↦ by
        let w := tailOf σ j
        have hw_eq : tailOf σ' j = w := by
          dsimp [tailOf, w, σ']; rw [GoodOrientation.reverseCycle_apply, ite_eq_right hj]
        rw [hw_eq]
        have hw_not_V : w ∉ V := fun hwV ↦ by
          obtain ⟨r, _, hr⟩ := mem_image.mp hwV; exact hout_σ j hj ⟨r, hr⟩
        rcases (hle j).eq_or_lt with heq_j | hlt_j
        · have hw_ep : w = (ep j).1 := by dsimp [w, tailOf]; cases σ.1 j <;> simp [heq_j]
          rcases hloop j heq_j with hz0 | ⟨hhi, hlo⟩
          · have hw0 : w = 0 := by rw [hw_ep, hz0]
            have hset_eq : ∀ τ : GoodOrientation ep,
                (C.filter fun i ↦ (i < j ∧ w < tailOf τ i) ∨ (j < i ∧ tailOf τ i < w)) =
                  C.filter fun i ↦ i < j := fun τ ↦ by
              rw [hw0]; ext i; simp only [mem_filter]; refine and_congr_right fun hiC ↦ ?_
              obtain ⟨haV, _, hab⟩ := hends_in_V i hiC
              have ha_pos : (0 : Fin (n + 1)) < (ep i).1 :=
                lt_of_le_of_ne (Fin.zero_le _) fun h0 ↦ hw_not_V (hw0 ▸ h0 ▸ haV)
              have h1 : (0 : Fin (n + 1)) < tailOf τ i := by
                dsimp [tailOf]; cases hτi : τ.1 i
                · simpa only [orientTail_false] using ha_pos
                · simpa only [orientTail_true] using lt_trans ha_pos hab
              exact ⟨fun h ↦ h.elim And.left fun ⟨_, hc⟩ ↦ ((not_lt_of_gt h1) hc).elim,
                fun hij ↦ Or.inl ⟨hij, h1⟩⟩
            rw [hset_eq σ', hset_eq σ]
          · have hemp : ∀ τ : GoodOrientation ep,
                (C.filter fun i ↦ (i < j ∧ w < tailOf τ i) ∨ (j < i ∧ tailOf τ i < w)) = ∅ :=
              fun τ ↦ filter_eq_empty_iff.mpr fun i _ hor ↦ by
                have ht_bd : (ep i).1 ≤ tailOf τ i ∧ tailOf τ i ≤ (ep i).2 := by
                  dsimp [tailOf]; cases τ.1 i
                  · exact ⟨orientTail_false _ ▸ le_rfl, orientTail_false _ ▸ hle i⟩
                  · exact ⟨orientTail_true _ ▸ hle i, orientTail_true _ ▸ le_rfl⟩
                rcases hor with ⟨hij, hwt⟩ | ⟨hji, htw⟩
                · exact (not_lt_of_ge (ht_bd.2.trans ((hhi i hij.le).trans
                    (heq_j.symm.trans hw_ep.symm).le))) hwt
                · exact (not_lt_of_ge ((hw_ep.le.trans (hlo i hji.le)).trans ht_bd.1)) htw
            rw [hemp σ', hemp σ]
        · cases hbj : σ.1 j
          · have hw_a : w = (ep j).1 := by simp [w, tailOf, hbj]
            have hfilt : ∀ τ : GoodOrientation ep,
                (C.filter fun i ↦ (i < j ∧ w < tailOf τ i) ∨ (j < i ∧ tailOf τ i < w)) =
                  C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ τ.1 i = true := fun τ ↦ by
              ext i; simp only [mem_filter]; refine and_congr_right fun hiC ↦ ?_
              obtain ⟨haV, _, hab⟩ := hends_in_V i hiC
              have hij_ne : i ≠ j := fun h ↦ hj (h ▸ hiC)
              have ha_ne : (ep i).1 ≠ w := fun h ↦ hw_not_V (h ▸ haV)
              constructor
              · rintro (⟨hij, hwt⟩ | ⟨hji, htw⟩)
                · have ha_lt : (ep i).1 < w :=
                    lt_of_le_of_ne (hw_a ▸ (hmono hij.le hab hlt_j).1) ha_ne
                  cases hτi : τ.1 i
                  · rw [show tailOf τ i = (ep i).1 by simp [tailOf, hτi]] at hwt
                    exact (not_lt_of_gt ha_lt hwt).elim
                  · rw [show tailOf τ i = (ep i).2 by simp [tailOf, hτi]] at hwt
                    exact ⟨ha_lt, hwt, rfl⟩
                · have hw_le : w ≤ (ep i).1 := hw_a ▸ (hmono hji.le hlt_j hab).1
                  have ht_ge : (ep i).1 ≤ tailOf τ i := by
                    dsimp [tailOf]; cases τ.1 i
                    · rw [orientTail_false]
                    · rw [orientTail_true]; exact hab.le
                  exact (not_lt_of_ge (hw_le.trans ht_ge) htw).elim
              · rintro ⟨ha_lt, hwb, hτi⟩
                have hij : i < j := by
                  rcases lt_or_gt_of_ne hij_ne with h | h
                  · exact h
                  · exact (not_lt_of_ge (hw_a ▸ (hmono h.le hlt_j hab).1) ha_lt).elim
                exact Or.inl ⟨hij, by simpa [tailOf, hτi] using hwb⟩
            rw [hfilt σ', hfilt σ]
            have hflip : (C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ'.1 i = true) =
                C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = false := by
              ext i; simp only [mem_filter]
              exact and_congr_right fun hiC ↦ by
                simp [σ', GoodOrientation.reverseCycle_apply, hiC]
            rw [hflip, hcut_bal w hw_not_V]
          · have hw_b : w = (ep j).2 := by simp [w, tailOf, hbj]
            have hfilt : ∀ τ : GoodOrientation ep,
                (C.filter fun i ↦ (i < j ∧ w < tailOf τ i) ∨ (j < i ∧ tailOf τ i < w)) =
                  C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ τ.1 i = false := fun τ ↦ by
              ext i; simp only [mem_filter]; refine and_congr_right fun hiC ↦ ?_
              obtain ⟨_, hbV, hab⟩ := hends_in_V i hiC
              have hij_ne : i ≠ j := fun h ↦ hj (h ▸ hiC)
              constructor
              · rintro (⟨hij, hwt⟩ | ⟨hji, htw⟩)
                · have hb_le : (ep i).2 ≤ w := hw_b ▸ (hmono hij.le hab hlt_j).2
                  have ht_le : tailOf τ i ≤ (ep i).2 := by
                    dsimp [tailOf]; cases τ.1 i
                    · rw [orientTail_false]; exact hab.le
                    · rw [orientTail_true]
                  exact (not_lt_of_ge (ht_le.trans hb_le) hwt).elim
                · have hwb_lt : w < (ep i).2 :=
                    lt_of_le_of_ne (hw_b ▸ (hmono hji.le hlt_j hab).2) fun h ↦ hw_not_V (h ▸ hbV)
                  cases hτi : τ.1 i
                  · rw [show tailOf τ i = (ep i).1 by simp [tailOf, hτi]] at htw
                    exact ⟨htw, hwb_lt, rfl⟩
                  · rw [show tailOf τ i = (ep i).2 by simp [tailOf, hτi]] at htw
                    exact (not_lt_of_gt hwb_lt htw).elim
              · rintro ⟨ha_lt, hwb, hτi⟩
                have hji : j < i := by
                  rcases lt_or_gt_of_ne hij_ne with h | h
                  · exact (not_lt_of_ge (hw_b ▸ (hmono h.le hab hlt_j).2) hwb).elim
                  · exact h
                exact Or.inr ⟨hji, by simpa [tailOf, hτi] using ha_lt⟩
            rw [hfilt σ', hfilt σ]
            have hflip : (C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ'.1 i = false) =
                C.filter fun i ↦ (ep i).1 < w ∧ w < (ep i).2 ∧ σ.1 i = true := by
              ext i; simp only [mem_filter]
              exact and_congr_right fun hiC ↦ by
                simp [σ', GoodOrientation.reverseCycle_apply, hiC]
            rw [hflip, (hcut_bal w hw_not_V).symm]
      have hd1 := invCount_decomp_cycle ep C σ'; dsimp only at hd1
      have hd2 := invCount_decomp_cycle ep C σ; dsimp only at hd2
      dsimp only [tailOf] at hout_out_eq hcross_fixed
      rw [hd1, hd2, hin_C_equiv σ' σA' hσA'_apply, hin_C_equiv σ σA (fun _ ↦ rfl), hout_out_eq,
        sum_congr rfl fun j hj ↦ hcross_fixed j (mem_sdiff.mp hj).2]
      omega
    have hinv_red : (σ'.invCount : ℤ) - (σ.invCount : ℤ) =
        (σA'.invCount : ℤ) - (σA.invCount : ℤ) := by omega
    rw [hsize_red, hinv_red, hCcard]
    obtain ⟨hf0, hs0, horA⟩ := cycleCase_goodOrientations hA_cyc
    have hσA0 : σA.1 0 = σ.1 i₀ := by change σ.1 (eEmb 0) = σ.1 i₀; rw [heEmb_zero]
    rcases horA σA with hσA_eq | hσA_eq
    · have hi0_false : σ.1 i₀ = false := by rw [← hσA0, hσA_eq, hf0]
      have hs_one : s = 1 := by simp [s, hi0_false]
      have hσA'_eq : σA' = cycleCaseSecond hA_cyc := by dsimp only [σA']; rw [hσA_eq]; rfl
      rw [hs_one, one_mul, one_mul, hσA_eq, hσA'_eq]
      exact ⟨cycleCase_size_sub hA_cyc, cycleCase_invCount_sub hA_cyc⟩
    · have hi0_true : σ.1 i₀ = true := by rw [← hσA0, hσA_eq, hs0]
      have hs_neg : s = -1 := by simp [s, hi0_true]
      have hσA'_eq : σA' = cycleCaseFirst hA_cyc := by
        dsimp only [σA']; rw [hσA_eq, cycleCaseSecond, GoodOrientation.reverseCycle_reverseCycle]
      rw [hs_neg, hσA_eq, hσA'_eq]
      have h1 := cycleCase_size_sub hA_cyc; have h2 := cycleCase_invCount_sub hA_cyc
      exact ⟨by linarith, by linarith⟩

/-- **Theorem (`thm:InvoChangeWeight`, monotone-endpoint form)**: for any ordered monotone endpoint
family `ep : Fin n → Fin (n + 1) × Fin (n + 1)` (`(ep i).1 ≤ (ep i).2`, both coordinates monotone
in `i`), good orientation `σ`, and nonempty avoid-last cycle `C` with `i₀ = C.min' hC_ne`,
reversing `C` changes `size` by `s * [Odd C.card]` and `invCount` by `s * [Even C.card]`. -/
theorem invoChangeWeight_of_monotone_endpoints {n : ℕ}
    {ep : Fin n → Fin (n + 1) × Fin (n + 1)}
    (hle : ∀ i, (ep i).1 ≤ (ep i).2)
    (ha : Monotone fun i ↦ (ep i).1) (hb : Monotone fun i ↦ (ep i).2)
    (σ : GoodOrientation ep) {C : Finset (Fin n)} (hC : IsCycleEdgeSet ep C)
    (hC_ne : C.Nonempty) :
    ((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
        (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Odd C.card then 1 else 0) ∧
      ((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
        (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Even C.card then 1 else 0) :=
  invoChangeWeight_aux hle (fun _ _ hi _ _ ↦ ⟨ha hi, hb hi⟩)
    (fun _ _ ↦ Or.inr ⟨fun _ hi ↦ hb hi, fun _ hi ↦ ha hi⟩) σ hC hC_ne

/-- **Theorem (`thm:InvoChangeWeight`)**: for any square totally Petrie matrix `P`, good
orientation `σ`, and nonempty avoid-last cycle edge set `C` with minimum row index
`i₀ = C.min' hC_ne`, reversing `C` changes `size` by `s * [Odd C.card]` and `invCount` by
`s * [Even C.card]`, where `s = +1` if `σ.1 i₀ = false` and `s = -1` if `σ.1 i₀ = true`. -/
theorem invoChangeWeight_size_and_invCount {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsTotallyPetrie P) (σ : GoodOrientation (petrieMatrixEndpoints P))
    {C : Finset (Fin n)} (hC : IsCycleEdgeSet (petrieMatrixEndpoints P) C)
    (hC_ne : C.Nonempty) :
    ((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
        (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Odd C.card then 1 else 0) ∧
      ((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
        (if σ.1 (C.min' hC_ne) = false then 1 else -1) * (if Even C.card then 1 else 0) :=
  invoChangeWeight_aux (petrieMatrixEndpoints_fst_le_snd P)
    (fun _ _ hi h₁ h₂ ↦ monotone_petrieMatrixEndpoints_of_isTotallyPetrie hP hi h₁ h₂)
    (fun j heq ↦ Or.inl <| by
      rw [petrieMatrixEndpoints_def] at heq ⊢; dsimp only at heq ⊢
      split_ifs at heq ⊢ with hS
      · exfalso; have hle := min'_le _ _ (max'_mem _ hS)
        have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
      · rfl)
    σ hC hC_ne

/-- Absolute-magnitude corollary of `invoChangeWeight_size_and_invCount`: cycle reversal changes
`size` by `±[Odd C.card]` and `invCount` by `±[Even C.card]`. -/
theorem invoChangeWeight_abs_size_and_invCount {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsTotallyPetrie P) (σ : GoodOrientation (petrieMatrixEndpoints P))
    {C : Finset (Fin n)} (hC : IsCycleEdgeSet (petrieMatrixEndpoints P) C) (hC_ne : C.Nonempty) :
    Int.natAbs (((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ)) =
        (if Odd C.card then 1 else 0) ∧
      Int.natAbs (((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ)) =
        (if Even C.card then 1 else 0) := by
  obtain ⟨h1, h2⟩ := invoChangeWeight_size_and_invCount hP σ hC hC_ne
  rw [h1, h2]; constructor <;> cases σ.1 (C.min' hC_ne) <;> split_ifs <;> rfl

/-- Graph-walk formulation of `thm:InvoChangeWeight` for any cycle `c` of `petrieGraph P`. -/
theorem invoChangeWeight_walk {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsTotallyPetrie P) (σ : GoodOrientation (petrieMatrixEndpoints P))
    {u : Fin (n + 1)} {c : (petrieGraph P).Walk u u} (hc : c.IsCycle) :
    let hC := (isCycleEdgeSet_of_petrieGraph_isCycle ⟨σ⟩ hc).2
    let hC_ne : c.edges.toFinset.Nonempty := by
      have hne_l : c.edges ≠ [] := fun h ↦ hc.not_nil (Graph.Walk.edges_eq_nil.mp h)
      exact ⟨c.edges.head hne_l, List.mem_toFinset.mpr (List.head_mem hne_l)⟩
    let s : ℤ := if σ.1 (c.edges.toFinset.min' hC_ne) = false then 1 else -1
    (((GoodOrientation.reverseCycle hC σ).size : ℤ) - (σ.size : ℤ) =
        s * (if Odd c.length then 1 else 0)) ∧
      (((GoodOrientation.reverseCycle hC σ).invCount : ℤ) - (σ.invCount : ℤ) =
        s * (if Even c.length then 1 else 0)) := by
  intro hC hC_ne s
  have htr : c.edges.Nodup := (Graph.Walk.isTrail_def c).mp hc.isTrail
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup htr, c.length_edges]
  dsimp only [s]
  simpa only [hcard] using invoChangeWeight_size_and_invCount hP σ hC hC_ne

end InvoChangeWeight
end Papers.arxiv_2509_16872
end
