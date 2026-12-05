module
/- Source paper attribution (adapted work):
   Adapted from: Ha Thi Thu Hien and Thanh Vu,
   "Associated primes of the second power of closed neighborhood ideals of graphs",
   arXiv:2507.08777 (v1), https://arxiv.org/abs/2507.08777v1
   (DOI: 10.1142/S0219498827501878, J. Algebra Appl.).
   Copyright (c) 2025 Ha Thi Thu Hien and Thanh Vu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors or licensors is implied. -/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Papers.arxiv_2507_08777.DavisDomke
public import Papers.arxiv_2507_08777.DiameterBound

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Cycle, Cubic Circulant, and Kneser Families for Squared Closed Neighborhood Ideals

This module classifies when the maximal homogeneous ideal `MvPolynomial.idealOfVars V k` is an
associated prime of `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` across three infinite
families of finite simple graphs (all declarations in `namespace Papers.arxiv_2507_08777`):

1. **Cycle graphs (`cycleGraph n`)**: for every `2 ≤ n` (in particular for all cycles `3 ≤ n`),
   `MvPolynomial.idealOfVars (Fin n) k` is an associated prime of
   `MvPolynomial (Fin n) k ⧸ (cycleGraph n).closedNeighborhoodIdeal k ^ 2` if and only if `n = 5`
   (while at the degenerate boundary values `n = 0` and `n = 1` it is also an associated prime).
2. **Cubic circulant graphs (`finCirculantGraph n S` and `circulantGraph`)**: building on the
   Davis–Domke classification in `Papers.arxiv_2507_08777.DavisDomke`, we show that for any cubic
   circulant graph `finCirculantGraph n S` with `3 ≤ n` and `S ⊆ Set.Icc 1 (n / 2)` (without
   assuming connectedness a priori), `MvPolynomial.idealOfVars (Fin n) k` is an associated prime of
   `MvPolynomial (Fin n) k ⧸ (finCirculantGraph n S).closedNeighborhoodIdeal k ^ 2` if and only if
   `finCirculantGraph n S` is isomorphic to $C_8(1, 4)$ (`finCirculantGraph 8 {1, 4}`), and deduce
   the corresponding characterization for Mathlib's `SimpleGraph.circulantGraph s` on `ZMod n`.
3. **Kneser graphs (`kneserGraph V r` and `kneserGraph (Fin n) r`)**: for `1 ≤ r`,
   `r < Fintype.card V`, and `3 * r - 1 ≤ Fintype.card V`, `MvPolynomial.idealOfVars _ k` is an
   associated prime of `MvPolynomial _ k ⧸ (kneserGraph V r).closedNeighborhoodIdeal k ^ 2` if and
   only if `2 ≤ r ∧ Fintype.card V = 3 * r - 1`. We also formulate the open connected Kneser graph
   conjecture `ConnectedKneserClosedNeighborhoodSqConjecture` and prove its equivalence to
   non-membership in the critical range `3 ≤ r` and `2 * r + 1 ≤ n ≤ 3 * r - 2`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2507_08777`:

- **Cycle graphs**:
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le`
  - `mem_associatedPrimes_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le`
- **Cubic circulant graphs**:
  - `isRegularOfDegree_three_finCirculantGraph_eight_one_four`
  - `isVertexDiamCritical_two_finCirculantGraph_eight_one_four`
  - `isAssociatedPrime_closedNeighborhoodIdeal_sq_finCirculantGraph_eight_one_four`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff`
- **Kneser graphs and open conjecture**:
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff`
  - `ConnectedKneserClosedNeighborhoodSqConjecture`,
    `connectedKneserClosedNeighborhoodSqConjecture_def`,
    `connectedKneserClosedNeighborhoodSqConjecture_iff_critical_range`

## Source correspondence

Corresponds to `associatedPrimes_closedNeighborhood.tex`
(`arXiv:2507.08777v1`), with all declarations in `namespace Papers.arxiv_2507_08777`:
- Unlabelled corollary on cycles $C_n$ (lines 452–460):
  `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff`,
  `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff`.
- Unlabelled proposition on cubic circulant graphs and $C_8(1, 4)$ (lines 464–476):
  `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff`,
  `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff`,
  `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff`,
  `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff`.
- `\label{prop_Kneser}` (lines 538–556) and Kneser conjecture with critical-range reduction
  (lines 558–562):
  `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff`,
  `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff`,
  `ConnectedKneserClosedNeighborhoodSqConjecture`,
  `connectedKneserClosedNeighborhoodSqConjecture_iff_critical_range`.

## Formalization Notes

In `arXiv:2507.08777v1`, the unlabelled Kneser conjecture (lines 560–562) omits in its displayed
statement the connectivity condition $n \ge 2k + 1$ noted in the immediately preceding discussion
(line 558, *"Note that if $n \le 2k$, then $G$ is disconnected. Thus, the remaining critical range
to consider is $k \ge 3$ and $2k + 1 \le n \le 3k - 2$."*): when $1 \le k < n < 2k$, the Kneser
graph $K(n, k)$ is edgeless on $\binom{n}{k} \ge 2$ vertices and satisfies
$\mathfrak{m} \in \mathrm{Ass}(S / NI(K(n, k))^2)$ (see `Errata.lean`). Accordingly,
`Papers.arxiv_2507_08777.ConnectedKneserClosedNeighborhoodSqConjecture` formulates the conjecture
on its intended connected domain $1 \le k$ and $n \ge 2k + 1$, where
`Papers.arxiv_2507_08777.connectedKneserClosedNeighborhoodSqConjecture_iff_critical_range` shows
it is equivalent to the exact critical range $k \ge 3$ and $2k + 1 \le n \le 3k - 2$.
-/

public section

namespace Papers.arxiv_2507_08777

open SimpleGraph

/-! ### 1. Cycle Graphs (`cycleGraph n`) -/

section CycleGraphs

private lemma not_isVertexDiamCritical_two_top_of_nontrivial {V : Type*} [Nontrivial V] :
    ¬ (⊤ : SimpleGraph V).IsVertexDiamCritical 2 := by
  intro hcrit
  have h1 : (⊤ : SimpleGraph V).ediam = 1 := ediam_top
  rw [hcrit.ediam_eq] at h1
  norm_num at h1

private lemma mem_support_of_isCycle_cycleGraph {m : ℕ} {v : Fin (m + 3)}
    {c : (cycleGraph (m + 3)).Walk v v} (hc : c.IsCycle) :
    ∀ x : Fin (m + 3), x ∈ c.support := by
  have hstep : ∀ y : Fin (m + 3), y ∈ c.support → y + 1 ∈ c.support := by
    intro y hy
    let r := c.rotate y hy
    have hr : r.IsCycle := hc.rotate hy
    have hsnd_adj : (cycleGraph (m + 3)).Adj y r.snd := r.adj_snd hr.not_nil
    have hpen_adj : (cycleGraph (m + 3)).Adj r.penultimate y := r.adj_penultimate hr.not_nil
    have hsnd_mem : r.snd ∈ ({y - 1, y + 1} : Set (Fin (m + 3))) := by
      rwa [← cycleGraph_neighborSet, mem_neighborSet]
    have hpen_mem : r.penultimate ∈ ({y - 1, y + 1} : Set (Fin (m + 3))) := by
      rw [← cycleGraph_neighborSet, mem_neighborSet]
      exact hpen_adj.symm
    have hne : r.snd ≠ r.penultimate := hr.snd_ne_penultimate
    have hy1_eq : y + 1 = r.snd ∨ y + 1 = r.penultimate := by
      rcases hsnd_mem with hs | hs <;> rcases hpen_mem with hp | hp
      · exact absurd (hs.trans hp.symm) hne
      · exact Or.inr hp.symm
      · exact Or.inl hs.symm
      · exact absurd (hs.trans hp.symm) hne
    have hsnd_supp : r.snd ∈ c.support :=
      (c.mem_support_rotate_iff y hy).mp (r.getVert_mem_support 1)
    have hpen_supp : r.penultimate ∈ c.support :=
      (c.mem_support_rotate_iff y hy).mp (r.getVert_mem_support (r.length - 1))
    exact hy1_eq.elim (fun h ↦ h ▸ hsnd_supp) (fun h ↦ h ▸ hpen_supp)
  have hiter : ∀ k : ℕ, v + Fin.ofNat (m + 3) k ∈ c.support := by
    intro k
    induction k with
    | zero =>
      have h0 : Fin.ofNat (m + 3) 0 = 0 := rfl
      rw [h0, add_zero]
      exact c.start_mem_support
    | succ k ih =>
      have hsucc : Fin.ofNat (m + 3) (k + 1) = Fin.ofNat (m + 3) k + 1 := by
        ext
        simp [Fin.ofNat, Fin.add_def]
      rw [hsucc, ← add_assoc]
      exact hstep _ ih
  intro x
  have hx : v + Fin.ofNat (m + 3) (x - v).val = x := by
    have h1 : Fin.ofNat (m + 3) (x - v).val = x - v := by
      ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt (x - v).isLt]
    rw [h1, add_sub_cancel]
  exact hx ▸ hiter (x - v).val

private lemma three_le_ediam_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    (3 : ℕ∞) ≤ (cycleGraph n).ediam := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  let u : Fin (m + 6) := ⟨0, by omega⟩
  let v : Fin (m + 6) := ⟨3, by omega⟩
  have hu_val : u.val = 0 := rfl
  have hv_val : v.val = 3 := rfl
  have hdisj : Disjoint ((cycleGraph (m + 6)).closedNeighborSet u)
      ((cycleGraph (m + 6)).closedNeighborSet v) := by
    rw [Set.disjoint_left]
    intro x hxu hxv
    have hx_lt : x.val < m + 6 := x.isLt
    have hu_vals : x.val = 0 ∨ x.val = 1 ∨ x.val = m + 5 := by
      rcases (mem_closedNeighborSet _ u x).mp hxu with rfl | hadj
      · exact Or.inl rfl
      · rcases cycleGraph_adj'.mp hadj with h1 | h1 <;>
          grind [Fin.coe_sub_iff_le, Fin.coe_sub_iff_lt]
    have hv_vals : x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by
      rcases (mem_closedNeighborSet _ v x).mp hxv with rfl | hadj
      · exact Or.inr (Or.inl rfl)
      · rcases cycleGraph_adj'.mp hadj with h1 | h1 <;>
          grind [Fin.coe_sub_iff_le, Fin.coe_sub_iff_lt]
    omega
  exact (three_le_edist_iff_disjoint_closedNeighborSet.mpr hdisj).trans edist_le_ediam

private lemma not_isAssociatedPrime_cycleGraph_of_six_le (k : Type*) [Field k] {n : ℕ}
    (hn : 6 ≤ n) :
    MvPolynomial.idealOfVars (Fin n) k ∉
      associatedPrimes (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin n) k ⧸ (cycleGraph n).closedNeighborhoodIdeal k ^ 2) := by
  intro hass
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨U, hcol⟩ :=
    (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff
      (cycleGraph (m + 3))).mp hass
  have hne_univ : (U : Set (Fin (m + 3))) ≠ Set.univ :=
    coe_ne_univ_of_three_le_ediam_of_colon (three_le_ediam_cycleGraph_of_six_le hn) hcol
  obtain ⟨v₀, hv₀⟩ := Set.nonempty_compl.mpr hne_univ
  have hiso : ∀ u ∈ U, ((cycleGraph (m + 3)).neighborSet u).Nonempty := fun u _ ↦ by
    rw [cycleGraph_neighborSet]
    exact ⟨u - 1, Set.mem_insert _ _⟩
  obtain ⟨u, c, hc⟩ := exists_isCycle_induce_coe_of_colon hcol hiso
  let ι : (cycleGraph (m + 3)).induce (U : Set (Fin (m + 3))) →g cycleGraph (m + 3) :=
    { toFun := Subtype.val
      map_rel' := id }
  have hc' : (c.map ι).IsCycle := hc.map Subtype.val_injective
  have hmem : v₀ ∈ (c.map ι).support := mem_support_of_isCycle_cycleGraph hc' v₀
  rw [Walk.support_map, List.mem_map] at hmem
  obtain ⟨w, _, rfl⟩ := hmem
  exact hv₀ w.2

/-- Over any field `k` and integer `2 ≤ n`, the maximal homogeneous ideal
`MvPolynomial.idealOfVars (Fin n) k` is an associated prime of
`MvPolynomial (Fin n) k ⧸ (cycleGraph n).closedNeighborhoodIdeal k ^ 2` if and only if `n = 5`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le
    (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.idealOfVars (Fin n) k ∈
        associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ (cycleGraph n).closedNeighborhoodIdeal k ^ 2) ↔
      n = 5 := by
  refine ⟨fun hass ↦ ?_, ?_⟩
  · by_cases hn6 : 6 ≤ n
    · exact absurd hass (not_isAssociatedPrime_cycleGraph_of_six_le k hn6)
    · interval_cases n
      · rw [cycleGraph_two_eq_top] at hass
        have hd : (⊤ : SimpleGraph (Fin 2)).ediam ≤ 2 := ediam_top.trans_le (by norm_num)
        exact absurd
          ((isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
            hd).mp hass)
          not_isVertexDiamCritical_two_top_of_nontrivial
      · rw [cycleGraph_three_eq_top] at hass
        have hd : (⊤ : SimpleGraph (Fin 3)).ediam ≤ 2 := ediam_top.trans_le (by norm_num)
        exact absurd
          ((isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
            hd).mp hass)
          not_isVertexDiamCritical_two_top_of_nontrivial
      · exact absurd hass
          (not_isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_four k)
      · rfl
  · rintro rfl
    exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_five k

/-- Ideal-level form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le` for
`((cycleGraph n).closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le
    (k : Type*) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    MvPolynomial.idealOfVars (Fin n) k ∈
        ((cycleGraph n).closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      n = 5 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le k hn

/-- **Classification of cycles with maximal homogeneous associated prime at the second power.**
Over any field `k` and cycle length `3 ≤ n`, the maximal homogeneous ideal
`MvPolynomial.idealOfVars (Fin n) k` is an associated prime of
`MvPolynomial (Fin n) k ⧸ (cycleGraph n).closedNeighborhoodIdeal k ^ 2` if and only if `n = 5`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff
    (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    MvPolynomial.idealOfVars (Fin n) k ∈
        associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ (cycleGraph n).closedNeighborhoodIdeal k ^ 2) ↔
      n = 5 :=
  isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le k (by omega)

/-- Ideal-level form of `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff`
for `((cycleGraph n).closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_iff
    (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    MvPolynomial.idealOfVars (Fin n) k ∈
        ((cycleGraph n).closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      n = 5 :=
  mem_associatedPrimes_closedNeighborhoodIdeal_sq_cycleGraph_iff_of_two_le k (by omega)

end CycleGraphs

/-! ### 2. Cubic Circulant Graphs and $C_8(1, 4)$ -/

section CirculantGraphs

private lemma zmod_two_mul_half_eq_neg {n m : ℕ} (h2m : n = 2 * m) :
    -(m : ZMod n) = (m : ZMod n) := by
  subst h2m
  refine neg_eq_iff_add_eq_zero.mpr ?_
  have h : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) := by
    push_cast; ring
  rw [h, ZMod.natCast_self]

private lemma circulant_pair_adj_iff {m a : ℕ} {x y : ZMod (2 * m)} :
    (circulantGraph ({(a : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m)))).Adj x y ↔
      x ≠ y ∧ (y = x + (a : ZMod (2 * m)) ∨ y = x - (a : ZMod (2 * m)) ∨
        y = x + (m : ZMod (2 * m))) := by
  have hm_neg : -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := zmod_two_mul_half_eq_neg rfl
  rw [circulantGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inr (Or.inl (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm))
    · right; right
      have hy : x = (m : ZMod (2 * m)) + y := sub_eq_iff_eq_add.mp h
      have hy' : x - (m : ZMod (2 * m)) = y := sub_eq_of_eq_add' hy
      rw [← hy', sub_eq_add_neg, hm_neg]
    · exact Or.inl (by rw [sub_eq_iff_eq_add.mp h, add_comm])
    · exact Or.inr (Or.inr (by rw [sub_eq_iff_eq_add.mp h, add_comm]))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl (add_sub_cancel_left x _))
    · exact Or.inl (Or.inl (sub_sub_cancel x _))
    · exact Or.inr (Or.inr (add_sub_cancel_left x _))

private lemma unique_pair_of_inter_closedNeighborSet_eq_singleton {m a : ℕ} (hm : 5 ≤ m)
    (ha : a = 1 ∨ a = 2) {x u v : ZMod (2 * m)}
    (hint : (circulantGraph ({(a : ZMod (2 * m)), (m : ZMod (2 * m))} :
        Set (ZMod (2 * m)))).closedNeighborSet u ∩
      (circulantGraph ({(a : ZMod (2 * m)), (m : ZMod (2 * m))} :
        Set (ZMod (2 * m)))).closedNeighborSet v = {x}) :
    (u = x + (a : ZMod (2 * m)) ∧ v = x - (a : ZMod (2 * m))) ∨
      (u = x - (a : ZMod (2 * m)) ∧ v = x + (a : ZMod (2 * m))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let H := circulantGraph ({(a : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m)))
  have hm_ne_zero : (m : ZMod (2 * m)) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hx_nbhd : (H.neighborSet x).Nonempty := ⟨x + (m : ZMod (2 * m)),
    circulant_pair_adj_iff.mpr ⟨fun h ↦ hm_ne_zero (add_eq_left.mp h.symm),
      Or.inr (Or.inr rfl)⟩⟩
  obtain ⟨hux, hvx⟩ := ne_of_inter_closedNeighborSet_eq_singleton hint hx_nbhd
  obtain ⟨hadj_u, hadj_v, hedist, _⟩ := (inter_closedNeighborSet_eq_singleton_iff hux hvx).mp hint
  have huv : u ≠ v := by rintro rfl; simp at hedist
  have hu_cases := (circulant_pair_adj_iff.mp hadj_u).2
  have hv_cases := (circulant_pair_adj_iff.mp hadj_v).2
  have hma_ne : (m : ZMod (2 * m)) + (a : ZMod (2 * m)) ≠ 0 := by
    intro h0
    have hcast : ((m + a : ℕ) : ZMod (2 * m)) = 0 := by push_cast; exact h0
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by rcases ha with rfl | rfl <;> omega), ZMod.val_zero] at hv
    omega
  have hmsub_ne : (m : ZMod (2 * m)) - (a : ZMod (2 * m)) ≠ 0 := by
    intro h0
    have hcast : ((m - a : ℕ) : ZMod (2 * m)) = 0 := by
      rw [Nat.cast_sub (by rcases ha with rfl | rfl <;> omega)]
      exact h0
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by rcases ha with rfl | rfl <;> omega), ZMod.val_zero] at hv
    rcases ha with rfl | rfl <;> omega
  have ha_ne_zero : (a : ZMod (2 * m)) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by rcases ha with rfl | rfl <;> omega), ZMod.val_zero] at hv
    rcases ha with rfl | rfl <;> omega
  have hnot_m : ∀ {w₁ w₂ : ZMod (2 * m)},
      H.closedNeighborSet w₁ ∩ H.closedNeighborSet w₂ = {x} →
      w₁ = x + (m : ZMod (2 * m)) →
      (w₂ = x + (a : ZMod (2 * m)) ∨ w₂ = x - (a : ZMod (2 * m))) → False := by
    intro w₁ w₂ hEq hw₁ hw₂
    subst hw₁
    rcases hw₂ with rfl | rfl
    · let z := x + (m : ZMod (2 * m)) + (a : ZMod (2 * m))
      have hz₁ : z ∈ H.closedNeighborSet (x + (m : ZMod (2 * m))) := Or.inr
        (circulant_pair_adj_iff.mpr ⟨fun h ↦ ha_ne_zero (add_eq_left.mp h.symm), Or.inl rfl⟩)
      have hz₂ : z ∈ H.closedNeighborSet (x + (a : ZMod (2 * m))) := Or.inr
        (circulant_pair_adj_iff.mpr ⟨fun h ↦ hm_ne_zero (by
          have h' : x + (a : ZMod (2 * m)) + (m : ZMod (2 * m)) = x + (a : ZMod (2 * m)) := by
            simpa [z, add_assoc, add_left_comm] using h.symm
          exact add_eq_left.mp h'),
          Or.inr (Or.inr (by simp [z, add_assoc, add_left_comm, add_comm]))⟩)
      have hzx : z = x := Set.mem_singleton_iff.mp (hEq ▸ ⟨hz₁, hz₂⟩)
      have h0 : (m : ZMod (2 * m)) + (a : ZMod (2 * m)) = 0 := by
        have h' : x + ((m : ZMod (2 * m)) + (a : ZMod (2 * m))) = x := by
          simpa [z, add_assoc] using hzx
        exact add_eq_left.mp h'
      exact hma_ne h0
    · let z := x + (m : ZMod (2 * m)) - (a : ZMod (2 * m))
      have hz₁ : z ∈ H.closedNeighborSet (x + (m : ZMod (2 * m))) := Or.inr
        (circulant_pair_adj_iff.mpr ⟨fun h ↦ ha_ne_zero (sub_eq_self.mp h.symm),
          Or.inr (Or.inl rfl)⟩)
      have hz₂ : z ∈ H.closedNeighborSet (x - (a : ZMod (2 * m))) := Or.inr
        (circulant_pair_adj_iff.mpr ⟨fun h ↦ hm_ne_zero (by
          have h' : x - (a : ZMod (2 * m)) + (m : ZMod (2 * m)) = x - (a : ZMod (2 * m)) := by
            simpa [z, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h.symm
          exact add_eq_left.mp h'),
          Or.inr (Or.inr (by simp [z, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]))⟩)
      have hzx : z = x := Set.mem_singleton_iff.mp (hEq ▸ ⟨hz₁, hz₂⟩)
      have h0 : (m : ZMod (2 * m)) - (a : ZMod (2 * m)) = 0 := by
        have h' : x + ((m : ZMod (2 * m)) - (a : ZMod (2 * m))) = x := by
          simpa [z, add_sub_assoc] using hzx
        exact add_eq_left.mp h'
      exact hmsub_ne h0
  rcases hu_cases with rfl | rfl | hu_m
  · rcases hv_cases with hv_a | rfl | hv_m
    · exact absurd hv_a.symm huv
    · exact Or.inl ⟨rfl, rfl⟩
    · exact (hnot_m (Set.inter_comm _ _ ▸ hint) hv_m (Or.inl rfl)).elim
  · rcases hv_cases with rfl | hv_na | hv_m
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hv_na.symm huv
    · exact (hnot_m (Set.inter_comm _ _ ▸ hint) hv_m (Or.inr rfl)).elim
  · rcases hv_cases with hv_a | hv_na | hv_m
    · exact (hnot_m hint hu_m (Or.inl hv_a)).elim
    · exact (hnot_m hint hu_m (Or.inr hv_na)).elim
    · exact absurd (hu_m.trans hv_m.symm) huv

private lemma not_isAssociatedPrime_circulant_one_of_five_le (k : Type*) [Field k] {m : ℕ}
    [NeZero (2 * m)] (hm : 5 ≤ m) :
    MvPolynomial.idealOfVars (ZMod (2 * m)) k ∉
      associatedPrimes (MvPolynomial (ZMod (2 * m)) k)
        (MvPolynomial (ZMod (2 * m)) k ⧸
          (circulantGraph ({((1 : ℕ) : ZMod (2 * m)), (m : ZMod (2 * m))} :
            Set (ZMod (2 * m)))).closedNeighborhoodIdeal k ^ 2) := by
  intro hass
  let H := circulantGraph ({((1 : ℕ) : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m)))
  obtain ⟨U, hcol⟩ := (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff H).mp hass
  let W := closedNeighborhoodCore H (U : Set (ZMod (2 * m)))
  obtain ⟨w₀, hw₀⟩ := closedNeighborhoodCore_nonempty_of_colon hcol
  obtain ⟨_, h2, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  have h_one_ne : ((1 : ℕ) : ZMod (2 * m)) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : 1 < 2 * m), ZMod.val_zero] at hv; omega
  have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : m < 2 * m), ZMod.val_zero] at hv; omega
  have hstep_two : ∀ w ∈ W, w + 2 ∈ W := by
    intro w hw
    have hw1_adj : H.Adj w (w + ((1 : ℕ) : ZMod (2 * m))) :=
      circulant_pair_adj_iff.mpr ⟨fun h ↦ h_one_ne (add_eq_left.mp h.symm), Or.inl rfl⟩
    have hw1_mem : w + 1 ∈ U := by
      have : w + ((1 : ℕ) : ZMod (2 * m)) ∈ U :=
        Finset.mem_coe.mp ((mem_closedNeighborhoodCore_iff.mp hw) (Or.inr hw1_adj))
      simpa using this
    obtain ⟨u, v, hint, hsub⟩ := h2 (w + 1) hw1_mem
    rcases unique_pair_of_inter_closedNeighborSet_eq_singleton hm (Or.inl rfl) hint with
        ⟨hu_eq, -⟩ | ⟨-, hv_eq⟩
    · have huW : u ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).1
      rw [hu_eq] at huW
      simpa [add_assoc, one_add_one_eq_two] using huW
    · have hvW : v ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).2
      rw [hv_eq] at hvW
      simpa [add_assoc, one_add_one_eq_two] using hvW
  have hiter_two : ∀ (w : ZMod (2 * m)) (j : ℕ), w ∈ W → w + j • (2 : ZMod (2 * m)) ∈ W := by
    intro w j hw
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hstep_two _ ih
  have hstep_m1 : ∀ w ∈ W, w + (m : ZMod (2 * m)) + 1 ∈ W := by
    intro w hw
    have hwm_adj : H.Adj w (w + (m : ZMod (2 * m))) :=
      circulant_pair_adj_iff.mpr ⟨fun h ↦ hm_ne (add_eq_left.mp h.symm), Or.inr (Or.inr rfl)⟩
    have hwm_mem : w + (m : ZMod (2 * m)) ∈ U :=
      Finset.mem_coe.mp ((mem_closedNeighborhoodCore_iff.mp hw) (Or.inr hwm_adj))
    obtain ⟨u, v, hint, hsub⟩ := h2 (w + (m : ZMod (2 * m))) hwm_mem
    rcases unique_pair_of_inter_closedNeighborSet_eq_singleton hm (Or.inl rfl) hint with
        ⟨hu_eq, -⟩ | ⟨-, hv_eq⟩
    · have huW : u ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).1
      rw [hu_eq] at huW
      simpa using huW
    · have hvW : v ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).2
      rw [hv_eq] at hvW
      simpa using hvW
  have hw3 : w₀ + 3 ∈ W := by
    by_cases hm_even : Even m
    · rcases hm_even with ⟨q, rfl⟩
      have hbase := hstep_m1 w₀ hw₀
      have hiter := hiter_two (w₀ + ((q + q : ℕ) : ZMod (2 * (q + q))) + 1) (q + 1) hbase
      have heq : w₀ + ((q + q : ℕ) : ZMod (2 * (q + q))) + 1 +
          (q + 1) • (2 : ZMod (2 * (q + q))) = w₀ + 3 := by
        have hcast : ((q + q : ℕ) : ZMod (2 * (q + q))) + 1 +
            (q + 1) • (2 : ZMod (2 * (q + q))) =
            ((2 * (q + q) : ℕ) : ZMod (2 * (q + q))) + 3 := by
          rw [nsmul_eq_mul]
          push_cast; ring
        rw [add_assoc w₀, add_assoc w₀, hcast, ZMod.natCast_self, zero_add]
      rwa [heq] at hiter
    · have hU_univ : U = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro x
        let d := (x - w₀).val
        by_cases hd_even : Even d
        · rcases hd_even with ⟨j, hd_eq⟩
          have hxj : x = w₀ + j • (2 : ZMod (2 * m)) := by
            have hd_cast : ((d : ℕ) : ZMod (2 * m)) = x - w₀ := ZMod.natCast_zmod_val (x - w₀)
            rw [hd_eq] at hd_cast
            have h2j : j • (2 : ZMod (2 * m)) = ((j + j : ℕ) : ZMod (2 * m)) := by
              rw [nsmul_eq_mul]; push_cast; ring
            rw [h2j, hd_cast, add_sub_cancel]
          rw [hxj]
          exact Finset.mem_coe.mp (closedNeighborhoodCore_subset H _
            (hiter_two w₀ j hw₀))
        · have hd_odd : Odd d := Nat.not_even_iff_odd.mp hd_even
          rcases hd_odd with ⟨j, hd_eq⟩
          have hxj : x = (w₀ + j • (2 : ZMod (2 * m))) + ((1 : ℕ) : ZMod (2 * m)) := by
            have hd_cast : ((d : ℕ) : ZMod (2 * m)) = x - w₀ := ZMod.natCast_zmod_val (x - w₀)
            rw [hd_eq] at hd_cast
            have h2j : j • (2 : ZMod (2 * m)) + ((1 : ℕ) : ZMod (2 * m)) =
                ((2 * j + 1 : ℕ) : ZMod (2 * m)) := by
              rw [nsmul_eq_mul]; push_cast; ring
            rw [add_assoc, h2j, hd_cast, add_sub_cancel]
          have hwj : w₀ + j • (2 : ZMod (2 * m)) ∈ W := hiter_two w₀ j hw₀
          have hadj_j : H.Adj (w₀ + j • (2 : ZMod (2 * m)))
              ((w₀ + j • (2 : ZMod (2 * m))) + ((1 : ℕ) : ZMod (2 * m))) :=
            circulant_pair_adj_iff.mpr ⟨fun h ↦ h_one_ne (add_eq_left.mp h.symm), Or.inl rfl⟩
          rw [hxj]
          exact Finset.mem_coe.mp ((mem_closedNeighborhoodCore_iff.mp hwj) (Or.inr hadj_j))
      rw [mem_closedNeighborhoodCore_iff, hU_univ, Finset.coe_univ]
      exact Set.subset_univ _
  have hed2 : H.edist w₀ (w₀ + 3) ≤ 2 :=
    edist_le_two_of_mem_closedNeighborhoodCore_of_colon hcol hw₀ hw3
  obtain ⟨z, hzw₀, hzw3⟩ := edist_le_two_iff_not_disjoint_closedNeighborSet.mp hed2
  have hy_lt : (z - w₀).val < 2 * m := (z - w₀).val_lt
  have hy_set1 : z - w₀ ∈ ({0, 1, -1, (m : ZMod (2 * m))} : Set (ZMod (2 * m))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (H.mem_closedNeighborSet w₀ z).mp hzw₀ with hzw | hadj
    · exact Or.inl (by rw [hzw, sub_self])
    · rcases (circulant_pair_adj_iff.mp hadj).2 with hzw | hzw | hzw
      · exact Or.inr (Or.inl (by rw [hzw]; simp))
      · exact Or.inr (Or.inr (Or.inl (by rw [hzw]; ring)))
      · exact Or.inr (Or.inr (Or.inr (by rw [hzw, add_sub_cancel_left])))
  have hy_set2 : z - w₀ ∈ ({3, 4, 2, ((m + 3 : ℕ) : ZMod (2 * m))} : Set (ZMod (2 * m))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (H.mem_closedNeighborSet (w₀ + 3) z).mp hzw3 with hzw | hadj
    · exact Or.inl (by rw [hzw, add_sub_cancel_left])
    · rcases (circulant_pair_adj_iff.mp hadj).2 with hzw | hzw | hzw
      · right; left; rw [hzw]; push_cast; ring
      · right; right; left; rw [hzw]; push_cast; ring
      · right; right; right; rw [hzw]; push_cast; ring
  have hy_val1 : (z - w₀).val = 0 ∨ (z - w₀).val = 1 ∨ (z - w₀).val = 2 * m - 1 ∨
      (z - w₀).val = m := by
    rcases hy_set1 with hy | hy | hy | hy <;> rw [hy]
    · exact Or.inl ZMod.val_zero
    · exact Or.inr (Or.inl (by
        simpa using ZMod.val_natCast_of_lt (by omega : 1 < 2 * m)))
    · right; right; left
      have hneg1 : (-1 : ZMod (2 * m)) = ((2 * m - 1 : ℕ) : ZMod (2 * m)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg1, ZMod.val_natCast_of_lt (by omega)]
    · exact Or.inr (Or.inr (Or.inr (ZMod.val_natCast_of_lt (by omega : m < 2 * m))))
  have hy_val2 : (z - w₀).val = 3 ∨ (z - w₀).val = 4 ∨ (z - w₀).val = 2 ∨
      (z - w₀).val = m + 3 := by
    rcases hy_set2 with hy | hy | hy | hy <;> rw [hy]
    · exact Or.inl (by simpa using ZMod.val_natCast_of_lt (by omega : 3 < 2 * m))
    · exact Or.inr (Or.inl (by simpa using ZMod.val_natCast_of_lt (by omega : 4 < 2 * m)))
    · exact Or.inr (Or.inr (Or.inl (by simpa using ZMod.val_natCast_of_lt (by omega : 2 < 2 * m))))
    · exact Or.inr (Or.inr (Or.inr (ZMod.val_natCast_of_lt (by omega : m + 3 < 2 * m))))
  omega

private lemma not_isAssociatedPrime_circulant_two_of_odd_of_five_le (k : Type*) [Field k]
    {m : ℕ} [NeZero (2 * m)] (hm_odd : Odd m) (hm : 5 ≤ m) :
    MvPolynomial.idealOfVars (ZMod (2 * m)) k ∉
      associatedPrimes (MvPolynomial (ZMod (2 * m)) k)
        (MvPolynomial (ZMod (2 * m)) k ⧸
          (circulantGraph ({((2 : ℕ) : ZMod (2 * m)), (m : ZMod (2 * m))} :
            Set (ZMod (2 * m)))).closedNeighborhoodIdeal k ^ 2) := by
  intro hass
  let H := circulantGraph ({((2 : ℕ) : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m)))
  obtain ⟨U, hcol⟩ := (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff H).mp hass
  let W := closedNeighborhoodCore H (U : Set (ZMod (2 * m)))
  obtain ⟨w₀, hw₀⟩ := closedNeighborhoodCore_nonempty_of_colon hcol
  obtain ⟨_, h2, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  have h_two_ne : ((2 : ℕ) : ZMod (2 * m)) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : 2 < 2 * m), ZMod.val_zero] at hv; omega
  have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega : m < 2 * m), ZMod.val_zero] at hv; omega
  have hstep_four : ∀ w ∈ W, w + 4 ∈ W := by
    intro w hw
    have hw2_adj : H.Adj w (w + ((2 : ℕ) : ZMod (2 * m))) :=
      circulant_pair_adj_iff.mpr ⟨fun h ↦ h_two_ne (add_eq_left.mp h.symm), Or.inl rfl⟩
    have hw2_mem : w + 2 ∈ U := by
      have : w + ((2 : ℕ) : ZMod (2 * m)) ∈ U :=
        Finset.mem_coe.mp ((mem_closedNeighborhoodCore_iff.mp hw) (Or.inr hw2_adj))
      simpa using this
    obtain ⟨u, v, hint, hsub⟩ := h2 (w + 2) hw2_mem
    rcases unique_pair_of_inter_closedNeighborSet_eq_singleton hm (Or.inr rfl) hint with
        ⟨hu_eq, -⟩ | ⟨-, hv_eq⟩
    · have huW : u ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).1
      rw [hu_eq] at huW
      have h4 : w + 2 + ((2 : ℕ) : ZMod (2 * m)) = w + 4 := by push_cast; ring
      rwa [h4] at huW
    · have hvW : v ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).2
      rw [hv_eq] at hvW
      have h4 : w + 2 + ((2 : ℕ) : ZMod (2 * m)) = w + 4 := by push_cast; ring
      rwa [h4] at hvW
  have hiter_four : ∀ (w : ZMod (2 * m)) (j : ℕ), w ∈ W → w + j • (4 : ZMod (2 * m)) ∈ W := by
    intro w j hw
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hstep_four _ ih
  rcases hm_odd with ⟨q, rfl⟩
  have hstep_two : ∀ w ∈ W, w + 2 ∈ W := by
    intro w hw
    have hiter := hiter_four w (q + 1) hw
    have heq : (q + 1) • (4 : ZMod (2 * (2 * q + 1))) =
        ((2 * (2 * q + 1) : ℕ) : ZMod (2 * (2 * q + 1))) + 2 := by
      rw [nsmul_eq_mul]; push_cast; ring
    rwa [heq, ZMod.natCast_self, zero_add] at hiter
  have hiter_two : ∀ (w : ZMod (2 * (2 * q + 1))) (j : ℕ),
      w ∈ W → w + j • (2 : ZMod (2 * (2 * q + 1))) ∈ W := by
    intro w j hw
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hstep_two _ ih
  have hstep_m2 : ∀ w ∈ W, w + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))) + 2 ∈ W := by
    intro w hw
    have hwm_adj : H.Adj w (w + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))) :=
      circulant_pair_adj_iff.mpr ⟨fun h ↦ hm_ne (add_eq_left.mp h.symm), Or.inr (Or.inr rfl)⟩
    have hwm_mem : w + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))) ∈ U :=
      Finset.mem_coe.mp ((mem_closedNeighborhoodCore_iff.mp hw) (Or.inr hwm_adj))
    obtain ⟨u, v, hint, hsub⟩ := h2 _ hwm_mem
    rcases unique_pair_of_inter_closedNeighborSet_eq_singleton hm (Or.inr rfl) hint with
        ⟨hu_eq, -⟩ | ⟨-, hv_eq⟩
    · have huW : u ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).1
      rw [hu_eq] at huW
      simpa using huW
    · have hvW : v ∈ W := mem_closedNeighborhoodCore_iff.mpr (Set.union_subset_iff.mp hsub).2
      rw [hv_eq] at hvW
      simpa using hvW
  have hw1 : w₀ + 1 ∈ W := by
    have hbase := hstep_m2 w₀ hw₀
    have hiter := hiter_two (w₀ + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))) + 2) q hbase
    have heq : ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))) + 2 +
        q • (2 : ZMod (2 * (2 * q + 1))) =
        ((2 * (2 * q + 1) : ℕ) : ZMod (2 * (2 * q + 1))) + 1 := by
      rw [nsmul_eq_mul]; push_cast; ring
    rwa [add_assoc w₀, add_assoc w₀, heq, ZMod.natCast_self, zero_add] at hiter
  have hed2 : H.edist w₀ (w₀ + 1) ≤ 2 :=
    edist_le_two_of_mem_closedNeighborhoodCore_of_colon hcol hw₀ hw1
  obtain ⟨z, hzw₀, hzw1⟩ := edist_le_two_iff_not_disjoint_closedNeighborSet.mp hed2
  have hy_set1 : z - w₀ ∈ ({0, 2, -2, ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))} :
      Set (ZMod (2 * (2 * q + 1)))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (H.mem_closedNeighborSet w₀ z).mp hzw₀ with hzw | hadj
    · exact Or.inl (by rw [hzw, sub_self])
    · rcases (circulant_pair_adj_iff.mp hadj).2 with hzw | hzw | hzw
      · exact Or.inr (Or.inl (by rw [hzw]; push_cast; ring))
      · exact Or.inr (Or.inr (Or.inl (by rw [hzw]; push_cast; ring)))
      · exact Or.inr (Or.inr (Or.inr (by rw [hzw, add_sub_cancel_left])))
  have hy_set2 : z - w₀ ∈ ({1, 3, -1, ((2 * q + 2 : ℕ) : ZMod (2 * (2 * q + 1)))} :
      Set (ZMod (2 * (2 * q + 1)))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (H.mem_closedNeighborSet (w₀ + 1) z).mp hzw1 with hzw | hadj
    · exact Or.inl (by rw [hzw, add_sub_cancel_left])
    · rcases (circulant_pair_adj_iff.mp hadj).2 with hzw | hzw | hzw
      · right; left; rw [hzw]; push_cast; ring
      · right; right; left; rw [hzw]; push_cast; ring
      · right; right; right; rw [hzw]; push_cast; ring
  have hy_val1 : (z - w₀).val = 0 ∨ (z - w₀).val = 2 ∨ (z - w₀).val = 2 * (2 * q + 1) - 2 ∨
      (z - w₀).val = 2 * q + 1 := by
    rcases hy_set1 with hy | hy | hy | hy <;> rw [hy]
    · exact Or.inl ZMod.val_zero
    · exact Or.inr (Or.inl (by simpa using ZMod.val_natCast_of_lt (by omega : 2 < 2 * (2 * q + 1))))
    · right; right; left
      have hneg2 : (-2 : ZMod (2 * (2 * q + 1))) =
          ((2 * (2 * q + 1) - 2 : ℕ) : ZMod (2 * (2 * q + 1))) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
      rw [hneg2, ZMod.val_natCast_of_lt (by omega)]
    · exact Or.inr (Or.inr (Or.inr (ZMod.val_natCast_of_lt (by omega))))
  have hy_val2 : (z - w₀).val = 1 ∨ (z - w₀).val = 3 ∨ (z - w₀).val = 2 * (2 * q + 1) - 1 ∨
      (z - w₀).val = 2 * q + 2 := by
    rcases hy_set2 with hy | hy | hy | hy <;> rw [hy]
    · exact Or.inl (by simpa using ZMod.val_natCast_of_lt (by omega : 1 < 2 * (2 * q + 1)))
    · exact Or.inr (Or.inl (by simpa using ZMod.val_natCast_of_lt (by omega : 3 < 2 * (2 * q + 1))))
    · right; right; left
      have hneg1 : (-1 : ZMod (2 * (2 * q + 1))) =
          ((2 * (2 * q + 1) - 1 : ℕ) : ZMod (2 * (2 * q + 1))) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg1, ZMod.val_natCast_of_lt (by omega)]
    · exact Or.inr (Or.inr (Or.inr (ZMod.val_natCast_of_lt (by omega))))
  omega

private lemma not_isVertexDiamCritical_two_of_no_witness_at {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} (v₀ : V)
    (hno : ∀ j k : V, j ≠ v₀ → k ≠ v₀ →
      ¬ ∀ w : V, ((w = j ∨ G.Adj j w) ∧ (w = k ∨ G.Adj k w) ↔ w = v₀)) :
    ¬ G.IsVertexDiamCritical 2 := by
  rw [isVertexDiamCritical_two_iff_closedNeighborSet]
  rintro ⟨_, hwit⟩
  obtain ⟨j, k, hj, hk, heq⟩ := hwit v₀
  rw [Set.ext_iff] at heq
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff] at heq
  exact hno j k hj hk heq

private lemma ediam_le_two_of_forall_exists_common {V : Type*} {G : SimpleGraph V}
    (hex : ∀ u v : V, ∃ w : V, (w = u ∨ G.Adj u w) ∧ (w = v ∨ G.Adj v w)) :
    G.ediam ≤ 2 := by
  rw [ediam_le_two_iff_not_disjoint_closedNeighborSet]
  intro u v
  obtain ⟨w, hwu, hwv⟩ := hex u v
  exact ⟨w, hwu, hwv⟩

private lemma ediam_finCirculant_four_one_two :
    (finCirculantGraph 4 ({1, 2} : Set ℕ)).ediam ≤ 2 :=
  ediam_le_two_of_forall_exists_common (by decide)

private lemma not_isVertexDiamCritical_finCirculant_four_one_two :
    ¬ (finCirculantGraph 4 ({1, 2} : Set ℕ)).IsVertexDiamCritical 2 :=
  not_isVertexDiamCritical_two_of_no_witness_at (0 : Fin 4) (by decide)

private lemma ediam_finCirculant_six_one_three :
    (finCirculantGraph 6 ({1, 3} : Set ℕ)).ediam ≤ 2 :=
  ediam_le_two_of_forall_exists_common (by decide)

private lemma not_isVertexDiamCritical_finCirculant_six_one_three :
    ¬ (finCirculantGraph 6 ({1, 3} : Set ℕ)).IsVertexDiamCritical 2 :=
  not_isVertexDiamCritical_two_of_no_witness_at (0 : Fin 6) (by decide)

private lemma ediam_finCirculant_six_two_three :
    (finCirculantGraph 6 ({2, 3} : Set ℕ)).ediam ≤ 2 :=
  ediam_le_two_of_forall_exists_common (by decide)

private lemma not_isVertexDiamCritical_finCirculant_six_two_three :
    ¬ (finCirculantGraph 6 ({2, 3} : Set ℕ)).IsVertexDiamCritical 2 :=
  not_isVertexDiamCritical_two_of_no_witness_at (0 : Fin 6) (by decide)

/-- The Wagner graph $C_8(1, 4)$ (`finCirculantGraph 8 {1, 4}`) is cubic (`IsRegularOfDegree 3`),
witnessing joint inhabitation of the hypotheses of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff`. -/
theorem isRegularOfDegree_three_finCirculantGraph_eight_one_four :
    (finCirculantGraph 8 ({1, 4} : Set ℕ)).IsRegularOfDegree 3 := by
  intro v
  rw [degree]
  revert v; decide

/-- The Wagner graph $C_8(1, 4)$ (`finCirculantGraph 8 {1, 4}`) is vertex-diameter-`2`-critical. -/
theorem isVertexDiamCritical_two_finCirculantGraph_eight_one_four :
    (finCirculantGraph 8 ({1, 4} : Set ℕ)).IsVertexDiamCritical 2 := by
  rw [isVertexDiamCritical_two_iff_closedNeighborSet]
  refine ⟨ediam_le_two_of_forall_exists_common (by decide), fun x ↦ ?_⟩
  refine ⟨x - 1, x + 1, by revert x; decide, by revert x; decide, ?_⟩
  rw [Set.ext_iff]
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff]
  revert x; decide

/-- Over any field `k`, the maximal homogeneous ideal `MvPolynomial.idealOfVars (Fin 8) k` is an
associated prime of
`MvPolynomial (Fin 8) k ⧸ (finCirculantGraph 8 {1, 4}).closedNeighborhoodIdeal k ^ 2`. -/
theorem isAssociatedPrime_closedNeighborhoodIdeal_sq_finCirculantGraph_eight_one_four
    (k : Type*) [Field k] :
    MvPolynomial.idealOfVars (Fin 8) k ∈
      associatedPrimes (MvPolynomial (Fin 8) k)
        (MvPolynomial (Fin 8) k ⧸
          (finCirculantGraph 8 ({1, 4} : Set ℕ)).closedNeighborhoodIdeal k ^ 2) :=
  (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
    isVertexDiamCritical_two_finCirculantGraph_eight_one_four.ediam_eq.le).mpr
      isVertexDiamCritical_two_finCirculantGraph_eight_one_four

/-- **Classification of cubic circulant graphs with maximal homogeneous associated prime at the
second power.**
Over any field `k`, for any integer `3 ≤ n` and jump set `S ⊆ Set.Icc 1 (n / 2)` such that
`finCirculantGraph n S` is cubic (`IsRegularOfDegree 3`), the maximal homogeneous ideal
`MvPolynomial.idealOfVars (Fin n) k` is an associated prime of
`MvPolynomial (Fin n) k ⧸ (finCirculantGraph n S).closedNeighborhoodIdeal k ^ 2` if and only if
`finCirculantGraph n S` is isomorphic to $C_8(1, 4)$ (`finCirculantGraph 8 {1, 4}`). -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff
    (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) {S : Set ℕ}
    [(finCirculantGraph n S).LocallyFinite]
    (hS : S ⊆ Set.Icc 1 (n / 2))
    (hcub : (finCirculantGraph n S).IsRegularOfDegree 3) :
    MvPolynomial.idealOfVars (Fin n) k ∈
        associatedPrimes (MvPolynomial (Fin n) k)
          (MvPolynomial (Fin n) k ⧸ (finCirculantGraph n S).closedNeighborhoodIdeal k ^ 2) ↔
      Nonempty (finCirculantGraph n S ≃g finCirculantGraph 8 ({1, 4} : Set ℕ)) := by
  refine ⟨fun hass ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hiso : ∀ v : Fin n, ((finCirculantGraph n S).neighborSet v).Nonempty := fun v ↦ by
      have hcard : 0 < ((finCirculantGraph n S).neighborFinset v).card := by
        rw [← degree, hcub.degree_eq v]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
      exact ⟨w, (mem_neighborFinset _ _ _).mp hw⟩
    have hconn : (finCirculantGraph n S).Connected :=
      connected_of_isAssociatedPrime_of_neighborSet_nonempty hiso hass
    rcases davis_domke_cubic_circulant hn hS hcub hconn with
        ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm_odd, hm3, ⟨e⟩⟩
    · have hass_m : MvPolynomial.idealOfVars (Fin (2 * m)) k ∈
          associatedPrimes (MvPolynomial (Fin (2 * m)) k)
            (MvPolynomial (Fin (2 * m)) k ⧸
              (finCirculantGraph (2 * m) ({1, m} : Set ℕ)).closedNeighborhoodIdeal k ^ 2) :=
        (e.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k 2).mp hass
      by_cases hm5 : 5 ≤ m
      · have : NeZero (2 * m) := ⟨by omega⟩
        have hSub : ({1, m} : Set ℕ) ⊆ Set.Ioo 0 (2 * m) := by
          rintro x (rfl | rfl) <;> exact ⟨by omega, by omega⟩
        let ez := finCirculantGraphIsoCirculantGraph (2 * m) {1, m} hSub
        have hass_z :=
          (ez.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k 2).mp hass_m
        have himg : ((Nat.cast : ℕ → ZMod (2 * m)) '' ({1, m} : Set ℕ)) =
            {((1 : ℕ) : ZMod (2 * m)), (m : ZMod (2 * m))} := by
          ext x; simp
        rw [himg] at hass_z
        exact (not_isAssociatedPrime_circulant_one_of_five_le k hm5 hass_z).elim
      · interval_cases m
        · have hcrit :=
            (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
              ediam_finCirculant_four_one_two).mp hass_m
          exact (not_isVertexDiamCritical_finCirculant_four_one_two hcrit).elim
        · have hcrit :=
            (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
              ediam_finCirculant_six_one_three).mp hass_m
          exact (not_isVertexDiamCritical_finCirculant_six_one_three hcrit).elim
        · exact ⟨e⟩
    · have hass_m : MvPolynomial.idealOfVars (Fin (2 * m)) k ∈
          associatedPrimes (MvPolynomial (Fin (2 * m)) k)
            (MvPolynomial (Fin (2 * m)) k ⧸
              (finCirculantGraph (2 * m) ({2, m} : Set ℕ)).closedNeighborhoodIdeal k ^ 2) :=
        (e.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k 2).mp hass
      by_cases hm5 : 5 ≤ m
      · have : NeZero (2 * m) := ⟨by omega⟩
        have hSub : ({2, m} : Set ℕ) ⊆ Set.Ioo 0 (2 * m) := by
          rintro x (rfl | rfl) <;> exact ⟨by omega, by omega⟩
        let ez := finCirculantGraphIsoCirculantGraph (2 * m) {2, m} hSub
        have hass_z :=
          (ez.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k 2).mp hass_m
        have himg : ((Nat.cast : ℕ → ZMod (2 * m)) '' ({2, m} : Set ℕ)) =
            {((2 : ℕ) : ZMod (2 * m)), (m : ZMod (2 * m))} := by
          ext x; simp
        rw [himg] at hass_z
        exact (not_isAssociatedPrime_circulant_two_of_odd_of_five_le k hm_odd hm5 hass_z).elim
      · interval_cases m
        · have hcrit :=
            (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
              ediam_finCirculant_six_two_three).mp hass_m
          exact (not_isVertexDiamCritical_finCirculant_six_two_three hcrit).elim
        · rcases hm_odd with ⟨q, hq⟩; omega
  · exact (e.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k 2).mpr
      (isAssociatedPrime_closedNeighborhoodIdeal_sq_finCirculantGraph_eight_one_four k)

/-- Ideal-level form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff` for
`((finCirculantGraph n S).closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff
    (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) {S : Set ℕ}
    [(finCirculantGraph n S).LocallyFinite]
    (hS : S ⊆ Set.Icc 1 (n / 2))
    (hcub : (finCirculantGraph n S).IsRegularOfDegree 3) :
    MvPolynomial.idealOfVars (Fin n) k ∈
        ((finCirculantGraph n S).closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      Nonempty (finCirculantGraph n S ≃g finCirculantGraph 8 ({1, 4} : Set ℕ)) := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff k hn hS hcub

/-- **Classification of Mathlib `SimpleGraph.circulantGraph` cubic circulants.**
Over any field `k`, for any `n : ℕ` (`[NeZero n]`) and jump set `s : Set (ZMod n)` such that
`circulantGraph s` is cubic (`IsRegularOfDegree 3`), the maximal homogeneous ideal
`MvPolynomial.idealOfVars (ZMod n) k` is an associated prime of
`MvPolynomial (ZMod n) k ⧸ (circulantGraph s).closedNeighborhoodIdeal k ^ 2` if and only if
`circulantGraph s` is isomorphic to `circulantGraph ({(1 : ZMod 8), (4 : ZMod 8)} : Set (ZMod 8))`.
-/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff
    (k : Type*) [Field k] {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    [(circulantGraph s).LocallyFinite]
    (hcub : (circulantGraph s).IsRegularOfDegree 3) :
    MvPolynomial.idealOfVars (ZMod n) k ∈
        associatedPrimes (MvPolynomial (ZMod n) k)
          (MvPolynomial (ZMod n) k ⧸ (circulantGraph s).closedNeighborhoodIdeal k ^ 2) ↔
      Nonempty (circulantGraph s ≃g
        circulantGraph ({(1 : ZMod 8), (4 : ZMod 8)} : Set (ZMod 8))) := by
  classical
  have hn4 : 4 ≤ n := four_le_of_isRegularOfDegree_three_circulantGraph hcub
  let S : Set ℕ :=
    {d : ℕ | d ∈ Set.Icc 1 (n / 2) ∧ ((d : ZMod n) ∈ s ∨ -(d : ZMod n) ∈ s)}
  have hS : S ⊆ Set.Icc 1 (n / 2) := fun _ hd ↦ hd.1
  let e : circulantGraph s ≃g finCirculantGraph n S := circulantGraphIsoFinCirculantGraph s
  have hcub' : (finCirculantGraph n S).IsRegularOfDegree 3 := fun v ↦ by
    have hdeg := e.symm.degree_eq v
    rw [hcub.degree_eq (e.symm v)] at hdeg
    exact hdeg.symm
  have hSub : ({1, 4} : Set ℕ) ⊆ Set.Ioo 0 8 := by
    rintro x (rfl | rfl) <;> exact ⟨by omega, by omega⟩
  have himg : ((Nat.cast : ℕ → ZMod 8) '' ({1, 4} : Set ℕ)) =
      {(1 : ZMod 8), (4 : ZMod 8)} := by simp
  let e8 : finCirculantGraph 8 ({1, 4} : Set ℕ) ≃g
      circulantGraph ({(1 : ZMod 8), (4 : ZMod 8)} : Set (ZMod 8)) :=
    himg ▸ finCirculantGraphIsoCirculantGraph 8 {1, 4} hSub
  rw [e.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_pow_iff k 2,
    isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cubic_circulant_iff k
      (by omega) hS hcub']
  exact ⟨fun ⟨iso⟩ ↦ ⟨e.trans (iso.trans e8)⟩, fun ⟨iso⟩ ↦ ⟨e.symm.trans (iso.trans e8.symm)⟩⟩

/-- Ideal-level form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff` for
`((circulantGraph s).closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff
    (k : Type*) [Field k] {n : ℕ} [NeZero n] {s : Set (ZMod n)}
    [(circulantGraph s).LocallyFinite]
    (hcub : (circulantGraph s).IsRegularOfDegree 3) :
    MvPolynomial.idealOfVars (ZMod n) k ∈
        ((circulantGraph s).closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      Nonempty (circulantGraph s ≃g
        circulantGraph ({(1 : ZMod 8), (4 : ZMod 8)} : Set (ZMod 8))) := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_circulantGraph_iff k hcub

end CirculantGraphs

/-! ### 3. Kneser Graphs and the Connected Kneser Conjecture -/

section KneserGraphs

private lemma nontrivial_kneser_verts {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hrV : r < Fintype.card V) :
    Nontrivial {s : Finset V // s.card = r} := by
  rw [← Fintype.one_lt_card_iff_nontrivial, card_finset_card_eq]
  obtain ⟨n', hn'⟩ : ∃ n', Fintype.card V = n' + 1 := ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [hn', Nat.choose_succ_succ, Nat.succ_eq_add_one]
  have h1 : 0 < n'.choose r' := Nat.choose_pos (by omega)
  have h2 : 0 < n'.choose (r' + 1) := Nat.choose_pos (by omega)
  omega

private lemma ediam_kneserGraph_le_two_of_one_le {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hrV : r < Fintype.card V) (hn : 3 * r - 1 ≤ Fintype.card V) :
    (kneserGraph V r).ediam ≤ 2 := by
  by_cases hr2 : 2 ≤ r
  · exact (ediam_kneserGraph_eq_two hr2 hn).le
  · have hr1 : r = 1 := by omega
    subst hr1
    exact (ediam_kneserGraph_of_one (by omega)).trans_le (by norm_num)

/-- **Classification of Kneser graphs of diameter at most `2` with maximal homogeneous associated
prime at the second power (`Fintype` form).**
Over any field `𝕜` and finite ground type `V`, for integers `1 ≤ r`, `r < Fintype.card V`, and
`3 * r - 1 ≤ Fintype.card V`, the maximal homogeneous ideal
`MvPolynomial.idealOfVars {s : Finset V // s.card = r} 𝕜` is an associated prime of
`MvPolynomial {s : Finset V // s.card = r} 𝕜 ⧸ (kneserGraph V r).closedNeighborhoodIdeal 𝕜 ^ 2`
if and only if `2 ≤ r` and `Fintype.card V = 3 * r - 1`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff
    (𝕜 : Type*) [Field 𝕜] {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hrV : r < Fintype.card V) (hn : 3 * r - 1 ≤ Fintype.card V) :
    MvPolynomial.idealOfVars {s : Finset V // s.card = r} 𝕜 ∈
        associatedPrimes (MvPolynomial {s : Finset V // s.card = r} 𝕜)
          (MvPolynomial {s : Finset V // s.card = r} 𝕜 ⧸
            (kneserGraph V r).closedNeighborhoodIdeal 𝕜 ^ 2) ↔
      2 ≤ r ∧ Fintype.card V = 3 * r - 1 := by
  have : Nontrivial {s : Finset V // s.card = r} := nontrivial_kneser_verts hr hrV
  rw [isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
    (ediam_kneserGraph_le_two_of_one_le hr hrV hn)]
  exact isVertexDiamCritical_two_kneserGraph_iff hr hn

/-- Ideal-level form of `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff`
for `((kneserGraph V r).closedNeighborhoodIdeal 𝕜 ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff
    (𝕜 : Type*) [Field 𝕜] {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hrV : r < Fintype.card V) (hn : 3 * r - 1 ≤ Fintype.card V) :
    MvPolynomial.idealOfVars {s : Finset V // s.card = r} 𝕜 ∈
        ((kneserGraph V r).closedNeighborhoodIdeal 𝕜 ^ 2).associatedPrimes ↔
      2 ≤ r ∧ Fintype.card V = 3 * r - 1 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff 𝕜 hr hrV hn

/-- **`Fin n` specialization of Kneser graph classification at `n ≥ 3 * r - 1`.**
Over any field `𝕜`, for positive integers `0 < r < n` satisfying `3 * r - 1 ≤ n`, the maximal
homogeneous ideal `MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = r} 𝕜` is an associated
prime of
`MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜 ⧸
  (kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2`
if and only if `2 ≤ r` and `n = 3 * r - 1`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff
    (𝕜 : Type*) [Field 𝕜] {n r : ℕ} (hr : 0 < r) (hrn : r < n) (hn : 3 * r - 1 ≤ n) :
    MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = r} 𝕜 ∈
        associatedPrimes (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜)
          (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜 ⧸
            (kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2) ↔
      2 ≤ r ∧ n = 3 * r - 1 := by
  simpa only [Fintype.card_fin] using
    isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_iff
      (V := Fin n) 𝕜 hr (by simpa using hrn) (by simpa using hn)

/-- Ideal-level `Fin n` form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff
    (𝕜 : Type*) [Field 𝕜] {n r : ℕ} (hr : 0 < r) (hrn : r < n) (hn : 3 * r - 1 ≤ n) :
    MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = r} 𝕜 ∈
        ((kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2).associatedPrimes ↔
      2 ≤ r ∧ n = 3 * r - 1 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff 𝕜 hr hrn hn

/-- **Hien–Vu conjecture for connected Kneser graphs (`arXiv:2507.08777v1`).**
For every field `𝕜` and all integers `1 ≤ r` and `2 * r + 1 ≤ n` (the connected regime of the
Kneser graph `kneserGraph (Fin n) r`), the maximal homogeneous ideal `MvPolynomial.idealOfVars _ 𝕜`
is an associated prime of `MvPolynomial _ 𝕜 ⧸ (kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2`
if and only if `2 ≤ r` and `n = 3 * r - 1`. -/
def ConnectedKneserClosedNeighborhoodSqConjecture.{u} : Prop :=
  ∀ (𝕜 : Type u) [Field 𝕜] (n r : ℕ), 1 ≤ r → 2 * r + 1 ≤ n →
    (MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = r} 𝕜 ∈
        associatedPrimes (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜)
          (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜 ⧸
            (kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2) ↔
      2 ≤ r ∧ n = 3 * r - 1)

/-- Definitional unfolding of
`Papers.arxiv_2507_08777.ConnectedKneserClosedNeighborhoodSqConjecture`. -/
lemma connectedKneserClosedNeighborhoodSqConjecture_def.{u} :
    ConnectedKneserClosedNeighborhoodSqConjecture.{u} ↔
      ∀ (𝕜 : Type u) [Field 𝕜] (n r : ℕ), 1 ≤ r → 2 * r + 1 ≤ n →
        (MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = r} 𝕜 ∈
            associatedPrimes (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜)
              (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜 ⧸
                (kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2) ↔
          2 ≤ r ∧ n = 3 * r - 1) := Iff.rfl

/-- Equivalence of `ConnectedKneserClosedNeighborhoodSqConjecture` with non-membership of the
maximal homogeneous ideal in the remaining critical range `3 ≤ r` and `2 * r + 1 ≤ n ≤ 3 * r - 2`
(since `n ≥ 3 * r - 1`, `r = 1`, and `r = 2` are unconditionally resolved by
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff`). -/
theorem connectedKneserClosedNeighborhoodSqConjecture_iff_critical_range.{u} :
    ConnectedKneserClosedNeighborhoodSqConjecture.{u} ↔
      ∀ (𝕜 : Type u) [Field 𝕜] (n r : ℕ), 3 ≤ r → 2 * r + 1 ≤ n → n ≤ 3 * r - 2 →
        MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = r} 𝕜 ∉
          associatedPrimes (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜)
            (MvPolynomial {s : Finset (Fin n) // s.card = r} 𝕜 ⧸
              (kneserGraph (Fin n) r).closedNeighborhoodIdeal 𝕜 ^ 2) := by
  rw [connectedKneserClosedNeighborhoodSqConjecture_def]
  constructor
  · intro hconj 𝕜 _ n r hr3 hlo hhi hass
    have hiff := (hconj 𝕜 n r (by omega) hlo).mp hass
    omega
  · intro hcrit 𝕜 _ n r hr1 hlo
    by_cases hn_ge : 3 * r - 1 ≤ n
    · exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_kneserGraph_fin_iff
        𝕜 hr1 (by omega) hn_ge
    · have hr3 : 3 ≤ r := by omega
      have hhi : n ≤ 3 * r - 2 := by omega
      exact ⟨fun hass ↦ (hcrit 𝕜 n r hr3 hlo hhi hass).elim, fun ⟨_, heq⟩ ↦ by omega⟩

end KneserGraphs

end Papers.arxiv_2507_08777
