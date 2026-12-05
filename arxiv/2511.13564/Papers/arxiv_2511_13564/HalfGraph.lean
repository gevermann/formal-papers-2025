module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import Papers.arxiv_2511_13564.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Edge Perturbation Lower Bound and Half-Graph Uniqueness

Formalizes the universal non-edge lower bound on the perturbation quotient and the half-graph
degree sequence $\mathbf{h}_k = (1, \ldots, k, k, k + 1, \ldots, 2k - 1)$ with its unique simple
graph realization from Section 3.1 of Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and
Lajos Soukup, *Any fully graphic region of degree sequences can be sampled rapidly*
(`arXiv:2511.13564v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.addEdge_mem_realizations`: adding a missing edge between distinct
  vertices `p` and `q` sends a realization of `d` to a realization of `perturbSeq d p q`.
* `Papers.arxiv_2511_13564.nonedge_bound_partialPPStrict`,
  `Papers.arxiv_2511_13564.nonedge_bound_partialPP`: universal non-edge lower bound
  $(n(n - 1) - \sum_i d_i) / 2 \le \partial^{++}_{\mathrm{strict}}(d) \le \partial^{++}(d)$
  for every graphical sequence $d$.
* `Papers.arxiv_2511_13564.halfGraphSeq`, `Papers.arxiv_2511_13564.halfGraph`,
  `Papers.arxiv_2511_13564.sum_halfGraphSeq`,
  `Papers.arxiv_2511_13564.realizations_halfGraphSeq_eq_singleton`,
  `Papers.arxiv_2511_13564.card_realizations_halfGraphSeq`: the half-graph degree sequence
  $\mathbf{h}_k$ on `Fin (2 * k)` and its unique simple-graph realization `halfGraph k`.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`, Section 3.1,
lines 1281–1284):
* Half-graph degree sequence $\mathbf{h}_{r/2}$ and unique realization: `halfGraphSeq`,
  `halfGraph`, `realizations_halfGraphSeq_eq_singleton`, `card_realizations_halfGraphSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Universal non-edge lower bound on the perturbation quotient -/

section NonEdgeBound

/-- Adding an absent edge `s(p, q)` with `p ≠ q` to a realization of `d` yields a realization of
`perturbSeq d p q`. -/
theorem addEdge_mem_realizations {n : ℕ} {d : Fin n → ℕ} {p q : Fin n} (hpq : p ≠ q)
    {H : SimpleGraph (Fin n)} (hH : H ∈ realizations d) (hnadj : ¬ H.Adj p q) :
    H ⊔ fromEdgeSet {s(p, q)} ∈ realizations (perturbSeq d p q) := by
  rw [mem_realizations_iff] at hH ⊢
  have hleft : ∀ {a b : Fin n} (hab : a ≠ b) (hn : ¬ H.Adj a b),
      ((H ⊔ fromEdgeSet {s(a, b)}).neighborSet a).ncard = d a + 1 := by
    intro a b hab hn
    have hset : (H ⊔ fromEdgeSet {s(a, b)}).neighborSet a = insert b (H.neighborSet a) := by
      ext w; simp only [mem_neighborSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
        Set.mem_insert_iff, Sym2.eq_iff]
      have hne := fun {x y : Fin n} (h : H.Adj x y) ↦ h.ne; grind
    rw [hset, Set.ncard_insert_of_notMem hn (Set.toFinite _), hH a]
  intro v
  by_cases hvp : v = p
  · subst hvp; rw [hleft hpq hnadj, perturbSeq_apply_left d hpq]
  · by_cases hvq : v = q
    · subst hvq
      rw [Sym2.eq_swap, hleft hpq.symm (fun h ↦ hnadj h.symm), perturbSeq_apply_right d hpq]
    · have hset : (H ⊔ fromEdgeSet {s(p, q)}).neighborSet v = H.neighborSet v := by
        ext w; simp only [mem_neighborSet, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]; grind
      rw [hset, hH v, perturbSeq_apply_of_ne d hvp hvq]

private lemma card_filter_not_adj_le_perturbSeq {n : ℕ} (d : Fin n → ℕ) {p q : Fin n}
    (hpq : p ≠ q) :
    by classical exact #((realizations d).filter fun H ↦ ¬ H.Adj p q) ≤
      #(realizations (perturbSeq d p q)) := by
  classical
  refine Finset.card_le_card_of_injOn (fun H ↦ H ⊔ fromEdgeSet {s(p, q)})
    (fun H hH ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hH
      exact Finset.mem_coe.mpr (addEdge_mem_realizations hpq hH.1 hH.2))
    (fun H₁ hH₁ H₂ hH₂ heq ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_filter] at hH₁ hH₂
  dsimp only at heq
  ext u v
  by_cases hs : s(u, v) = s(p, q)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hH₁.2, hH₂.2]
    · rw [adj_comm (G := H₁), adj_comm (G := H₂)]; simp [hH₁.2, hH₂.2]
  · have hiff : ∀ G : SimpleGraph (Fin n),
        (G ⊔ fromEdgeSet {s(p, q)}).Adj u v ↔ G.Adj u v := fun G ↦ by
      simp [sup_adj, fromEdgeSet_adj, hs]
    rw [← hiff H₁, ← hiff H₂, heq]

private lemma two_mul_card_nonedges_eq {n : ℕ} {d : Fin n → ℕ} {H : SimpleGraph (Fin n)}
    (hH : H ∈ realizations d) :
    by classical exact ∑ i, d i +
      2 * #(Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2 ∧ ¬ H.Adj pq.1 pq.2) =
      n * (n - 1) := by
  classical
  rw [mem_realizations_iff] at hH
  have hoff : #(Finset.univ : Finset (Fin n)).offDiag = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rcases n with _ | m; · rfl
    rw [Nat.mul_succ, Nat.add_sub_cancel]; rfl
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun pq ↦ H.Adj pq.1 pq.2
  let N : Finset (Fin n × Fin n) := Finset.univ.filter fun pq ↦ pq.1 ≠ pq.2 ∧ ¬ H.Adj pq.1 pq.2
  let NL : Finset (Fin n × Fin n) := Finset.univ.filter fun pq ↦ pq.1 < pq.2 ∧ ¬ H.Adj pq.1 pq.2
  let NG : Finset (Fin n × Fin n) := Finset.univ.filter fun pq ↦ pq.2 < pq.1 ∧ ¬ H.Adj pq.1 pq.2
  have hc1 : #(E ∪ N) = #E + #N := Finset.card_union_of_disjoint <| Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hp1 : E ∪ N = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨u, v⟩; simp only [E, N, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (·.ne) And.left,
      fun hne ↦ if ha : H.Adj u v then Or.inl ha else Or.inr ⟨hne, ha⟩⟩
  have hE : #E = ∑ i, d i := by
    rw [show #E = ∑ u : Fin n, #(Finset.univ.filter (H.Adj u)) by
      simp only [E, Finset.card_filter]; exact Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hH u, H.ncard_neighborSet u, ← card_neighborFinset_eq_degree]
    congr 1; ext v; simp [mem_neighborFinset]
  have hc2 : #(NL ∪ NG) = #NL + #NG := Finset.card_union_of_disjoint <| Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hp2 : NL ∪ NG = N := by
    ext ⟨u, v⟩; simp only [NL, NG, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.ne, h1.2⟩) (fun h2 ↦ ⟨h2.1.ne', h2.2⟩),
      fun ⟨hne, hn⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨h, hn⟩) (fun h ↦ Or.inr ⟨h, hn⟩)⟩
  have hsw : #NG = #NL := Finset.card_bij (fun pq _ ↦ (pq.2, pq.1))
    (fun ⟨u, v⟩ h ↦ by
      rcases (Finset.mem_filter.mp h).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun ha ↦ h2 ha.symm⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa [Prod.mk.injEq, and_comm] using h)
    (fun ⟨u, v⟩ h ↦ ⟨(v, u), by
      rcases (Finset.mem_filter.mp h).2 with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun ha ↦ h2 ha.symm⟩, rfl⟩)
  rw [hp1, hoff, hE] at hc1; rw [hp2, hsw] at hc2
  change ∑ i, d i + 2 * #NL = n * (n - 1); omega

/-- Every graphical degree sequence `d : Fin n → ℕ` has strict perturbation quotient at least
the number of non-edges `(n * (n - 1) - ∑ i, d i) / 2`. -/
theorem nonedge_bound_partialPPStrict {n : ℕ} {d : Fin n → ℕ} (hd : IsGraphical d) :
    ((n * (n - 1) - ∑ i, d i : ℕ) : ℝ) / 2 ≤ partialPPStrict d := by
  classical
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun pq ↦ pq.1 < pq.2
  have hpos : 0 < #(realizations d) := card_realizations_pos_of_isGraphical hd
  have hnat : #(realizations d) * (n * (n - 1) - ∑ i, d i) ≤
      2 * ∑ pq ∈ U, #(realizations (perturbSeq d pq.1 pq.2)) := by
    have h1 : ∀ H ∈ realizations d,
        n * (n - 1) - ∑ i, d i = 2 * #(U.filter fun pq ↦ ¬ H.Adj pq.1 pq.2) := fun H hH ↦ by
      have heq := two_mul_card_nonedges_eq hH
      have hf : (U.filter fun pq ↦ ¬ H.Adj pq.1 pq.2) =
          Finset.univ.filter (fun pq : Fin n × Fin n ↦ pq.1 < pq.2 ∧ ¬ H.Adj pq.1 pq.2) := by
        ext pq; simp [U]
      rw [hf]; omega
    calc #(realizations d) * (n * (n - 1) - ∑ i, d i)
        = ∑ H ∈ realizations d, 2 * #(U.filter fun pq ↦ ¬ H.Adj pq.1 pq.2) := by
            rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl h1
      _ = 2 * ∑ pq ∈ U, #((realizations d).filter fun H ↦ ¬ H.Adj pq.1 pq.2) := by
            rw [← Finset.mul_sum]; simp only [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ 2 * ∑ pq ∈ U, #(realizations (perturbSeq d pq.1 pq.2)) :=
            Nat.mul_le_mul_left 2 <| Finset.sum_le_sum fun pq hpq ↦
              card_filter_not_adj_le_perturbSeq d (Finset.mem_filter.mp hpq).2.ne
  have hsum_eq : partialPPStrict d =
      (∑ pq ∈ U, (#(realizations (perturbSeq d pq.1 pq.2)) : ℝ)) / (#(realizations d) : ℝ) := by
    rw [partialPPStrict_def]; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; congr 1
    simp only [U, Finset.sum_filter]
    exact (Fintype.sum_prod_type fun pq : Fin n × Fin n ↦
      if pq.1 < pq.2 then (#(realizations (perturbSeq d pq.1 pq.2)) : ℝ) else 0).symm
  rw [hsum_eq, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hpos)]
  have hcast : ((#(realizations d) * (n * (n - 1) - ∑ i, d i) : ℕ) : ℝ) ≤
      ((2 * ∑ pq ∈ U, #(realizations (perturbSeq d pq.1 pq.2)) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast; linarith

/-- Every graphical degree sequence `d : Fin n → ℕ` has perturbation quotient `partialPP d` at
least `(n * (n - 1) - ∑ i, d i) / 2`. -/
theorem nonedge_bound_partialPP {n : ℕ} {d : Fin n → ℕ} (hd : IsGraphical d) :
    ((n * (n - 1) - ∑ i, d i : ℕ) : ℝ) / 2 ≤ partialPP d :=
  (nonedge_bound_partialPPStrict hd).trans (partialPPStrict_le_partialPP d)

end NonEdgeBound

/-! ### Half-graphs and uniqueness of realizations -/

section HalfGraph

/-- The half-graph degree sequence `h_k = (1, ..., k, k, k + 1, ..., 2 * k - 1)` on
`Fin (2 * k)`. -/
def halfGraphSeq (k : ℕ) : Fin (2 * k) → ℕ :=
  fun i ↦ if i.1 < k then i.1 + 1 else i.1

/-- Definitional equation for `halfGraphSeq`. -/
theorem halfGraphSeq_def (k : ℕ) :
    halfGraphSeq k = fun i ↦ if i.1 < k then i.1 + 1 else i.1 := by rfl

/-- Evaluation of `halfGraphSeq k` at `i`. -/
@[simp, grind =]
theorem halfGraphSeq_apply (k : ℕ) (i : Fin (2 * k)) :
    halfGraphSeq k i = if i.1 < k then i.1 + 1 else i.1 := by rfl

/-- The coordinate sum of `halfGraphSeq k` equals `2 * k ^ 2`. -/
theorem sum_halfGraphSeq (k : ℕ) : ∑ i, halfGraphSeq k i = 2 * k ^ 2 := by
  have hsplit : ∀ i : Fin (2 * k), halfGraphSeq k i = i.1 + (if i.1 < k then 1 else 0) := by
    intro i; simp only [halfGraphSeq_apply]; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ m) (2 * k),
    Fin.sum_univ_eq_sum_range (fun m ↦ if m < k then 1 else 0) (2 * k), Finset.sum_range_id]
  have hfilt : ∑ x ∈ Finset.range (2 * k), (if x < k then 1 else 0) = k := by
    rw [← Finset.card_filter, show (Finset.range (2 * k)).filter (· < k) = Finset.range k by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  rw [hfilt]
  rcases k with _ | k; · simp
  have hdiv : (2 * (k + 1)) * (2 * (k + 1) - 1) / 2 = (k + 1) * (2 * k + 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, mul_assoc, Nat.mul_div_right _ (by omega)]
  rw [hdiv]; ring

/-- The half-graph on `Fin (2 * k)`: `{i | i < k}` is independent, `{j | k ≤ j}` is a clique,
and cross-edges join `i < k` to `j ≥ k` whenever `2 * k ≤ i + j + 1`. -/
def halfGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧ 2 * k ≤ u.1 + v.1 + 1
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency in `halfGraph k`. -/
@[simp, grind =]
theorem halfGraph_adj (k : ℕ) (u v : Fin (2 * k)) :
    (halfGraph k).Adj u v ↔ u ≠ v ∧ 2 * k ≤ u.1 + v.1 + 1 := by rfl

/-- `halfGraph k` realizes `halfGraphSeq k`. -/
theorem halfGraph_mem_realizations (k : ℕ) : halfGraph k ∈ realizations (halfGraphSeq k) := by
  rw [mem_realizations_iff]; intro u
  rcases k with _ | k; · exact Fin.elim0 u
  have hu_lt := u.2
  let F : Finset (Fin (2 * (k + 1))) :=
    Finset.univ.filter fun v : Fin (2 * (k + 1)) ↦ 2 * (k + 1) - 1 - u.1 ≤ v.1
  have hF_card : #F = u.1 + 1 :=
    (Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)).trans
      (by rw [Nat.card_Ico]; omega)
  by_cases hu : u.1 < k + 1
  · have hset : (halfGraph (k + 1)).neighborSet u = (F : Set (Fin (2 * (k + 1)))) := by
      ext v; have hv_lt := v.2
      simp only [F, mem_neighborSet, halfGraph_adj, Finset.coe_filter, Set.mem_ofPred_eq,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ by omega,
        fun h ↦ ⟨fun heq ↦ by have := congrArg Fin.val heq; omega, by omega⟩⟩
    rw [hset, Set.ncard_coe_finset, hF_card, halfGraphSeq_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
  · have hset : (halfGraph (k + 1)).neighborSet u = (F.erase u : Set (Fin (2 * (k + 1)))) := by
      ext v; have hv_lt := v.2
      simp only [F, mem_neighborSet, halfGraph_adj, Finset.coe_erase, Finset.coe_filter,
        Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨by omega, Ne.symm hne⟩, fun ⟨h, hne⟩ ↦ ⟨Ne.symm hne, by omega⟩⟩
    have hu_mem : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem hu_mem, hF_card,
      halfGraphSeq_apply, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]; omega

/-- Every `halfGraphSeq k` is graphical. -/
theorem isGraphical_halfGraphSeq (k : ℕ) : IsGraphical (halfGraphSeq k) :=
  nonempty_realizations_iff_isGraphical.mp ⟨halfGraph k, halfGraph_mem_realizations k⟩

private def embMid (k : ℕ) (i : Fin (2 * k)) : Fin (2 * (k + 1)) := ⟨i.1 + 1, by omega⟩

@[simp]
private lemma embMid_val (k : ℕ) (i : Fin (2 * k)) : (embMid k i).1 = i.1 + 1 := rfl

private lemma embMid_injective (k : ℕ) : Function.Injective (embMid k) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- `halfGraph k` is the unique realization of `halfGraphSeq k`. -/
theorem realizations_halfGraphSeq_eq_singleton (k : ℕ) :
    realizations (halfGraphSeq k) = {halfGraph k} := by
  induction k with
  | zero =>
    ext G; simp only [mem_realizations_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ by ext u; exact Fin.elim0 u, fun h ↦ by subst h; intro v; exact Fin.elim0 v⟩
  | succ k ih =>
    ext G; simp only [Finset.mem_singleton]
    refine ⟨fun hG ↦ ?_, fun h ↦ h ▸ halfGraph_mem_realizations (k + 1)⟩
    rw [mem_realizations_iff] at hG
    let bot : Fin (2 * (k + 1)) := ⟨0, by omega⟩
    let top : Fin (2 * (k + 1)) := ⟨2 * k + 1, by omega⟩
    have hbot_val : bot.1 = 0 := rfl
    have htop_val : top.1 = 2 * k + 1 := rfl
    have htop_eq : G.neighborSet top = ({top}ᶜ : Set (Fin (2 * (k + 1)))) := by
      refine Set.eq_of_subset_of_ncard_le (fun _ hv heq ↦ G.loopless.irrefl top (heq ▸ hv)) ?_
        (Set.toFinite _)
      rw [show ({top}ᶜ : Set (Fin (2 * (k + 1)))) = ↑(Finset.univ.erase top) by ext v; simp,
        Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, hG top, halfGraphSeq_apply, htop_val,
        ite_eq_right_iff.mpr (by omega)]; omega
    have htop_adj : ∀ v : Fin (2 * (k + 1)), v ≠ top → G.Adj top v := fun v hv ↦ by
      change v ∈ G.neighborSet top; rw [htop_eq]; exact hv
    have hbot_top : G.Adj bot top :=
      (htop_adj bot fun h ↦ by have := congrArg Fin.val h; omega).symm
    have hbot_eq : ({top} : Set (Fin (2 * (k + 1)))) = G.neighborSet bot :=
      Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hbot_top)
        (by rw [hG bot, halfGraphSeq_apply, hbot_val, ite_eq_left_iff.mpr (by omega),
          Set.ncard_singleton]) (Set.toFinite _)
    have hbot_adj : ∀ v : Fin (2 * (k + 1)), G.Adj bot v ↔ v = top := fun v ↦ by
      rw [← mem_neighborSet, ← hbot_eq, Set.mem_singleton_iff]
    have hmid_mem : G.comap (embMid k) ∈ realizations (halfGraphSeq k) := by
      rw [mem_realizations_iff]; intro i; have hi_lt := i.2
      have hset : G.neighborSet (embMid k i) =
          insert top (embMid k '' (G.comap (embMid k)).neighborSet i) := by
        ext w; have hw_lt := w.2
        simp only [mem_neighborSet, comap_adj, Set.mem_insert_iff, Set.mem_image]
        refine ⟨fun hw ↦ ?_, ?_⟩
        · by_cases hwt : w = top; · exact Or.inl hwt
          have h1 : w.1 ≠ 0 := fun h0 ↦ by
            have hw_bot : w = bot := Fin.ext h0
            have := congrArg Fin.val ((hbot_adj (embMid k i)).mp (hw_bot ▸ hw).symm)
            rw [embMid_val, htop_val] at this; omega
          have h2 : w.1 ≠ 2 * k + 1 := fun h ↦ hwt (Fin.ext h)
          refine Or.inr ⟨⟨w.1 - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          convert hw using 2; exact Fin.ext (by simp; omega)
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · refine (htop_adj _ fun h ↦ ?_).symm
            have := congrArg Fin.val h; simp [htop_val] at this; omega
          · exact hj
      have hnot : top ∉ embMid k '' (G.comap (embMid k)).neighborSet i := by
        rintro ⟨j, _, hj⟩; have := j.2; have := congrArg Fin.val hj; simp [htop_val] at this; omega
      have hc := hG (embMid k i)
      rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_image_of_injective _ (embMid_injective k), halfGraphSeq_apply, embMid_val] at hc
      rw [halfGraphSeq_apply]; split_ifs at hc ⊢ <;> omega
    have hcomap_eq : G.comap (embMid k) = halfGraph k :=
      Finset.mem_singleton.mp (ih ▸ hmid_mem)
    ext u v; have hu_lt := u.2; have hv_lt := v.2
    by_cases hut : u = top
    · subst hut
      exact ⟨fun h ↦ ⟨h.ne, by rw [htop_val]; omega⟩, fun ⟨hne, _⟩ ↦ htop_adj v hne.symm⟩
    · by_cases hvt : v = top
      · subst hvt
        exact ⟨fun h ↦ ⟨h.ne, by rw [htop_val]; omega⟩, fun ⟨hne, _⟩ ↦ (htop_adj u hne).symm⟩
      · by_cases hub : u = bot
        · subst hub
          simp only [hbot_adj, hvt, halfGraph_adj, hbot_val, zero_add, false_iff, not_and]
          exact fun _ hle ↦ hvt (Fin.ext (by rw [htop_val]; omega))
        · by_cases hvb : v = bot
          · subst hvb; rw [adj_comm, hbot_adj]
            simp only [hut, halfGraph_adj, hbot_val, add_zero, false_iff, not_and]
            exact fun _ hle ↦ hut (Fin.ext (by rw [htop_val]; omega))
          · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * k), embMid k i = u :=
              ⟨⟨u.1 - 1, by
                have : u.1 ≠ 0 := fun h ↦ hub (Fin.ext h)
                omega⟩, Fin.ext (by
                have : u.1 ≠ 0 := fun h ↦ hub (Fin.ext h)
                simp; omega)⟩
            obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * k), embMid k j = v :=
              ⟨⟨v.1 - 1, by
                have : v.1 ≠ 0 := fun h ↦ hvb (Fin.ext h)
                omega⟩, Fin.ext (by
                have : v.1 ≠ 0 := fun h ↦ hvb (Fin.ext h)
                simp; omega)⟩
            change (G.comap (embMid k)).Adj i j ↔
              (halfGraph (k + 1)).Adj (embMid k i) (embMid k j)
            rw [hcomap_eq]
            simp only [halfGraph_adj, (embMid_injective k).ne_iff, embMid_val]; omega

/-- The sequence `halfGraphSeq k` has realization count `1`. -/
theorem card_realizations_halfGraphSeq (k : ℕ) : (realizations (halfGraphSeq k)).card = 1 := by
  rw [realizations_halfGraphSeq_eq_singleton, Finset.card_singleton]

end HalfGraph

end Papers.arxiv_2511_13564
