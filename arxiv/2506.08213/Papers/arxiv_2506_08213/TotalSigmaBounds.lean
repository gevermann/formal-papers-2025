module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import Papers.arxiv_2506_08213.Indices

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Upper Bound on the Total Sigma Index of Finite Simple Graphs

Formalization of **Theorem 2.6 (`\label{paa}`, `\cite{m1}`)** in Section 2 of Hamoud and Kornosov
(`arXiv:2506.08213`):
1. Unimodality and exact piecewise modulo-$4$ maximum `paperTotalSigmaBound n` of the split-graph
   modified total $\sigma$-index $f_n(k) = k(n - k)(n - 1 - k)^2$ (`splitTotalSigma_le`,
   `splitTotalSigmaBound_eq_paperTotalSigmaBound`), attained by the canonical extremal split graph
   $K_k \vee \overline{K_{n-k}}$ (`SimpleGraph.extremalSplitGraph n (2 * k) k`,
   `totalSigmaIndex_extremalSplitGraph`, `sigmaTotalIrregularity_extremalSplitGraph`,
   `sigmaTotalIrregularity_extremalSplitGraph_opt`, connected via
   `SimpleGraph.connected_extremalSplitGraph`).
2. Variance identities relating $\sigma_t(G)$ to vertex degree squares and canonical
   `SimpleGraph.firstZagrebIndex` (`totalSigmaIndex_eq_card_mul_sum_degree_sq_sub`,
   `totalSigmaIndex_eq_card_mul_firstZagrebIndex_sub`,
   `sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub`).
3. General sharp upper bound $\sigma_t(G) \le \mathrm{paperTotalSigmaBound}(\lvert V(G) \rvert)$
   for every finite simple graph $G$ on $n \ge 3$ vertices
   (`totalSigmaIndex_le_paperTotalSigmaBound` and `sigmaTotalIrregularity_le_paperTotalSigmaBound`
   in `Papers.arxiv_2506_08213.TotalSigmaExtremal`).
-/

namespace Papers.arxiv_2506_08213

public section

open SimpleGraph

section TotalSigmaSplit

/-- The split-graph modified total $\sigma$-index formula
$f_n(k) = k(n - k)(n - 1 - k)^2$, attained by $K_k \vee \overline{K_{n-k}}$. -/
@[expose] def splitTotalSigmaBound (n k : ℕ) : ℕ :=
  k * (n - k) * (n - 1 - k) ^ 2

@[simp] theorem splitTotalSigmaBound_def (n k : ℕ) :
    splitTotalSigmaBound n k = k * (n - k) * (n - 1 - k) ^ 2 := rfl

/-- The piecewise modulo-$4$ bound stated in Theorem 2.6:
$$\begin{cases}
  \lceil n/4 \rceil \lfloor 3n/4 \rfloor (n - 1 - \lceil n/4 \rceil)^2 &
    \text{if } n \equiv 0 \text{ or } 3 \pmod 4, \\
  \lfloor n/4 \rfloor \lceil 3n/4 \rceil (n - 1 - \lfloor n/4 \rfloor)^2 &
    \text{if } n \equiv 1 \text{ or } 2 \pmod 4.
\end{cases}$$ -/
@[expose] def paperTotalSigmaBound (n : ℕ) : ℕ :=
  if n % 4 = 0 ∨ n % 4 = 3 then
    ((n + 3) / 4) * ((3 * n) / 4) * (n - 1 - (n + 3) / 4) ^ 2
  else
    (n / 4) * ((3 * n + 3) / 4) * (n - 1 - n / 4) ^ 2

/-- Exact equivalence between the piecewise modulo-$4$ formula `paperTotalSigmaBound n` of
Theorem 2.6 and `splitTotalSigmaBound n ((n + 1) / 4)` for every $n \ge 3$. -/
theorem splitTotalSigmaBound_eq_paperTotalSigmaBound {n : ℕ} (hn : 3 ≤ n) :
    splitTotalSigmaBound n ((n + 1) / 4) = paperTotalSigmaBound n := by
  dsimp only [splitTotalSigmaBound, paperTotalSigmaBound]
  split_ifs with hmod
  · rcases hmod with h0 | h3
    · have hc : (n + 3) / 4 = (n + 1) / 4 := by omega
      have hf : (3 * n) / 4 = n - (n + 1) / 4 := by omega
      rw [hc, hf]
    · have hc : (n + 3) / 4 = (n + 1) / 4 := by omega
      have hf : (3 * n) / 4 = n - (n + 1) / 4 := by omega
      rw [hc, hf]
  · have hc : (3 * n + 3) / 4 = n - n / 4 := by omega
    have hk : (n + 1) / 4 = n / 4 := by omega
    rw [hc, hk]

/-- **Unimodal optimality of $k^* = \lfloor (n + 1) / 4 \rfloor$**: For every $n \ge 3$ and every
$k \in \{0, \dots, n\}$,
$$k(n - k)(n - 1 - k)^2 \le \mathrm{paperTotalSigmaBound}(n).$$ -/
theorem splitTotalSigma_le {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    splitTotalSigmaBound n k ≤ paperTotalSigmaBound n := by
  rw [← splitTotalSigmaBound_eq_paperTotalSigmaBound hn]
  have hstep_le : ∀ a : ℕ, a < (n + 1) / 4 →
      splitTotalSigmaBound n a ≤ splitTotalSigmaBound n (a + 1) := by
    intro a ha
    have ha1 : a + 1 ≤ n := by omega
    have ha2 : a + 2 ≤ n := by omega
    dsimp only [splitTotalSigmaBound]
    zify [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub ha1, Nat.cast_sub (by omega : a ≤ n),
      Nat.cast_sub (by omega : a ≤ n - 1),
      Nat.cast_sub (by omega : a + 1 ≤ n - 1), Nat.cast_sub (by omega : a + 2 ≤ n - 1)]
    have h4a : (4 * (a : ℤ) + 3) ≤ (n : ℤ) := by omega
    nlinarith [sq_nonneg ((n : ℤ) - 1 - (a : ℤ))]
  have hstep_ge : ∀ a : ℕ, (n + 1) / 4 ≤ a → a < n →
      splitTotalSigmaBound n (a + 1) ≤ splitTotalSigmaBound n a := by
    intro a ha han
    have ha1 : a + 1 ≤ n := by omega
    by_cases ha_last : a + 1 = n
    · subst ha_last
      dsimp only [splitTotalSigmaBound]
      simp
    · by_cases ha2_last : a + 2 = n
      · subst ha2_last
        dsimp only [splitTotalSigmaBound]
        have hz1 : a + 2 - 1 - (a + 1) = 0 := by omega
        rw [hz1]
        simp
      · have ha2 : a + 2 ≤ n - 1 := by omega
        dsimp only [splitTotalSigmaBound]
        zify [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub ha1, Nat.cast_sub (by omega : a ≤ n),
          Nat.cast_sub (by omega : a ≤ n - 1),
          Nat.cast_sub (by omega : a + 1 ≤ n - 1), Nat.cast_sub ha2]
        have h4a_nat : n ≤ 4 * a + 2 := by omega
        have h4a : (n : ℤ) ≤ 4 * (a : ℤ) + 2 := by exact_mod_cast h4a_nat
        set y : ℤ := (n : ℤ) - 1 - (a : ℤ)
        have hy1 : 1 ≤ y := by dsimp [y]; omega
        have hy2 : y ≤ 3 * (a : ℤ) + 1 := by dsimp [y]; omega
        have hprod : (y - (3 * (a : ℤ) + 1)) * (y - 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        nlinarith [show (0 : ℤ) ≤ (a : ℤ) from Nat.cast_nonneg a]
  rcases le_total k ((n + 1) / 4) with hle | hge
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hwalk_le : ∀ d : ℕ, k + d ≤ (n + 1) / 4 →
        splitTotalSigmaBound n k ≤ splitTotalSigmaBound n (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdn
        rw [← Nat.add_assoc]
        exact le_trans (ih (by omega)) (hstep_le (k + d) (by omega))
    rw [hd]
    exact hwalk_le d (hd ▸ le_rfl)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    have hwalk_ge : ∀ d : ℕ, (n + 1) / 4 + d ≤ n →
        splitTotalSigmaBound n ((n + 1) / 4 + d) ≤ splitTotalSigmaBound n ((n + 1) / 4) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdn
        rw [← Nat.add_assoc]
        exact le_trans (hstep_ge ((n + 1) / 4 + d) (by omega) (by omega)) (ih (by omega))
    rw [hd]
    exact hwalk_ge d (hd ▸ hk)

/-- The canonical extremal split graph $H_{n, 2k, k} = K_k \vee \overline{K_{n-k}}$ satisfies
`SimpleGraph.IsSplitGraph`. -/
theorem extremalSplitGraph_two_mul_isSplitGraph (n k : ℕ) :
    (extremalSplitGraph n (2 * k) k).IsSplitGraph := by
  refine ⟨(extremalSplitGraphPartA n k : Set (Fin n)), ?_, ?_⟩
  · have hC : extremalSplitGraphPartC n (2 * k) k = ∅ := by
      ext v
      simp only [mem_extremalSplitGraphPartC, Finset.notMem_empty, iff_false]
      omega
    have hcl := isClique_extremalSplitGraph_partA_union_partC (n := n) (k := 2 * k) (a := k) le_rfl
    simpa [hC] using hcl
  · have hcompl : (extremalSplitGraphPartA n k : Set (Fin n))ᶜ =
        (extremalSplitGraphPartB n (2 * k) k : Set (Fin n)) := by
      ext v
      simp only [Set.mem_compl_iff, Finset.mem_coe, mem_extremalSplitGraphPartA,
        mem_extremalSplitGraphPartB]
      omega
    rw [hcompl]
    exact isIndepSet_extremalSplitGraph_partB (n := n) (k := 2 * k) (a := k) le_rfl

private lemma degree_extremalSplitGraph_of_lt {n k : ℕ} {u : Fin n} (hu : u.val < k) :
    (extremalSplitGraph n (2 * k) k).degree u = n - 1 := by
  have hnb : (extremalSplitGraph n (2 * k) k).neighborFinset u = Finset.univ.erase u := by
    ext v
    rw [mem_neighborFinset, extremalSplitGraph_adj]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, Or.inl hu⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin]

private lemma degree_extremalSplitGraph_of_ge {n k : ℕ} (hk : k ≤ n) {u : Fin n}
    (hu : k ≤ u.val) : (extremalSplitGraph n (2 * k) k).degree u = k := by
  have hnb : (extremalSplitGraph n (2 * k) k).neighborFinset u =
      Finset.univ.filter (fun v : Fin n ↦ v.val < k) := by
    ext v
    rw [mem_neighborFinset, extremalSplitGraph_adj]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun hv ↦ ⟨?_, Or.inr (Or.inl hv)⟩⟩
    · rcases h.2 with h1 | h2 | ⟨h1, _⟩ <;> omega
    · intro heq
      subst heq
      omega
  rw [← card_neighborFinset_eq_degree, hnb]
  have hbij : (Finset.univ.filter (fun v : Fin n ↦ v.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- **Sharpness witness for Theorem 2.6**: For every $k \le n$, the canonical
extremal split graph $K_k \vee \overline{K_{n-k}}$ (`SimpleGraph.extremalSplitGraph n (2 * k) k`,
connected for $k \ge 1$ by `SimpleGraph.connected_extremalSplitGraph` and split by
`extremalSplitGraph_two_mul_isSplitGraph`) satisfies
$$\sigma_t(K_k \vee \overline{K_{n-k}}) = k(n - k)(n - 1 - k)^2,$$
attaining `paperTotalSigmaBound n` at $k = \lfloor (n + 1) / 4 \rfloor$ for $n \ge 3$. -/
theorem totalSigmaIndex_extremalSplitGraph {n k : ℕ} (hk : k ≤ n) :
    totalSigmaIndex (extremalSplitGraph n (2 * k) k) = splitTotalSigmaBound n k := by
  have h2 := two_mul_totalSigmaIndex (extremalSplitGraph n (2 * k) k)
  let A := Finset.univ.filter (fun u : Fin n ↦ u.val < k)
  let B := Finset.univ.filter (fun u : Fin n ↦ k ≤ u.val)
  have hA_card : A.card = k := by
    have hbij : A.card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hB_card : B.card = n - k := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun u : Fin n ↦ u.val < k)
    have hBeq : B = Finset.univ.filter (fun u : Fin n ↦ ¬ u.val < k) := by
      ext u; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hBeq]
    have hA_card' : (Finset.univ.filter (fun u : Fin n ↦ u.val < k)).card = k := hA_card
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hpart_sum : ∀ f : Fin n → ℕ, (∑ u : Fin n, f u) = (∑ u ∈ A, f u) + (∑ u ∈ B, f u) := by
    intro f
    have hp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun u : Fin n ↦ u.val < k) f
    have hBeq : B = Finset.univ.filter (fun u : Fin n ↦ ¬ u.val < k) := by
      ext u; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hBeq]
    exact hp.symm
  rw [hpart_sum] at h2
  have hsumA : ∑ u ∈ A, ∑ v : Fin n, edgeSqImbalance (extremalSplitGraph n (2 * k) k) s(u, v) =
      k * ((n - k) * (n - 1 - k) ^ 2) := by
    refine Finset.sum_eq_card_nsmul (fun u hu ↦ ?_) |>.trans (by rw [hA_card, smul_eq_mul])
    have hu_lt : u.val < k := (Finset.mem_filter.mp hu).2
    rw [hpart_sum]
    have hAA : ∑ v ∈ A, edgeSqImbalance (extremalSplitGraph n (2 * k) k) s(u, v) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_lt : v.val < k := (Finset.mem_filter.mp hv).2
      rw [edgeSqImbalance_mk, degree_extremalSplitGraph_of_lt hu_lt,
        degree_extremalSplitGraph_of_lt hv_lt]
      simp
    have hAB : ∑ v ∈ B, edgeSqImbalance (extremalSplitGraph n (2 * k) k) s(u, v) =
        (n - k) * (n - 1 - k) ^ 2 := by
      refine Finset.sum_eq_card_nsmul (fun v hv ↦ ?_) |>.trans (by rw [hB_card, smul_eq_mul])
      have hv_ge : k ≤ v.val := (Finset.mem_filter.mp hv).2
      rw [edgeSqImbalance_mk, degree_extremalSplitGraph_of_lt hu_lt,
        degree_extremalSplitGraph_of_ge hk hv_ge]
      have : n - 1 - k + (k - (n - 1)) = n - 1 - k := by omega
      rw [this]
    rw [hAA, hAB, zero_add]
  have hsumB : ∑ u ∈ B, ∑ v : Fin n, edgeSqImbalance (extremalSplitGraph n (2 * k) k) s(u, v) =
      (n - k) * (k * (n - 1 - k) ^ 2) := by
    refine Finset.sum_eq_card_nsmul (fun u hu ↦ ?_) |>.trans (by rw [hB_card, smul_eq_mul])
    have hu_ge : k ≤ u.val := (Finset.mem_filter.mp hu).2
    rw [hpart_sum]
    have hBA : ∑ v ∈ A, edgeSqImbalance (extremalSplitGraph n (2 * k) k) s(u, v) =
        k * (n - 1 - k) ^ 2 := by
      refine Finset.sum_eq_card_nsmul (fun v hv ↦ ?_) |>.trans (by rw [hA_card, smul_eq_mul])
      have hv_lt : v.val < k := (Finset.mem_filter.mp hv).2
      rw [edgeSqImbalance_mk, degree_extremalSplitGraph_of_ge hk hu_ge,
        degree_extremalSplitGraph_of_lt hv_lt]
      have := u.isLt
      congr 1
      omega
    have hBB : ∑ v ∈ B, edgeSqImbalance (extremalSplitGraph n (2 * k) k) s(u, v) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_ge : k ≤ v.val := (Finset.mem_filter.mp hv).2
      rw [edgeSqImbalance_mk, degree_extremalSplitGraph_of_ge hk hu_ge,
        degree_extremalSplitGraph_of_ge hk hv_ge]
      simp
    rw [hBA, hBB, add_zero]
  simp only [edgeSqImbalance_mk] at hsumA hsumB
  have h2' : 2 * totalSigmaIndex (extremalSplitGraph n (2 * k) k) =
      2 * splitTotalSigmaBound n k := by
    rw [h2, hsumA, hsumB]
    dsimp only [splitTotalSigmaBound]
    ring
  omega

/-- Canonical `SimpleGraph.sigmaTotalIrregularity` counterpart of
`totalSigmaIndex_extremalSplitGraph`: for every $k \le n$,
$$\sigma_t(K_k \vee \overline{K_{n-k}}) = k(n - k)(n - 1 - k)^2.$$ -/
theorem sigmaTotalIrregularity_extremalSplitGraph {n k : ℕ} (hk : k ≤ n) :
    (extremalSplitGraph n (2 * k) k).sigmaTotalIrregularity =
      (splitTotalSigmaBound n k : ℝ) := by
  rw [← coe_totalSigmaIndex_eq, totalSigmaIndex_extremalSplitGraph hk]

/-- Canonical `SimpleGraph.sigmaTotalIrregularity` optimality witness for Theorem 2.6: for every
$n \ge 3$, the extremal split graph
$K_k \vee \overline{K_{n-k}}$ with $k = \lfloor (n + 1) / 4 \rfloor$ attains
$$\sigma_t(K_k \vee \overline{K_{n-k}}) = \mathrm{paperTotalSigmaBound}(n).$$ -/
theorem sigmaTotalIrregularity_extremalSplitGraph_opt {n : ℕ} (hn : 3 ≤ n) :
    (extremalSplitGraph n (2 * ((n + 1) / 4)) ((n + 1) / 4)).sigmaTotalIrregularity =
      (paperTotalSigmaBound n : ℝ) := by
  rw [sigmaTotalIrregularity_extremalSplitGraph (by omega),
    splitTotalSigmaBound_eq_paperTotalSigmaBound hn]

/-- Integer variance identity for the total $\sigma$-index of any finite simple graph `G`:
$$\sigma_t(G) = \lvert V(G) \rvert \sum_{v \in V(G)} \deg_G(v)^2 -
  \left(\sum_{v \in V(G)} \deg_G(v)\right)^2.$$ -/
theorem totalSigmaIndex_eq_card_mul_sum_degree_sq_sub
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (totalSigmaIndex G : ℤ) =
      (Fintype.card V : ℤ) * (∑ v : V, (G.degree v : ℤ) ^ 2) -
        (∑ v : V, (G.degree v : ℤ)) ^ 2 := by
  have h2 := two_mul_totalSigmaIndex G
  have h2z : 2 * (totalSigmaIndex G : ℤ) =
      ∑ u : V, ∑ v : V,
        (((G.degree u - G.degree v) + (G.degree v - G.degree u) : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast h2
  have hterm : ∀ u v : V,
      (((G.degree u - G.degree v) + (G.degree v - G.degree u) : ℕ) : ℤ) ^ 2 =
        (G.degree u : ℤ) ^ 2 + (G.degree v : ℤ) ^ 2 -
          2 * (G.degree u : ℤ) * (G.degree v : ℤ) := by
    intro u v
    rcases le_total (G.degree u) (G.degree v) with h | h
    · have h0 : G.degree u - G.degree v = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, zero_add, Nat.cast_sub h]
      ring
    · have h0 : G.degree v - G.degree u = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, add_zero, Nat.cast_sub h]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2z
  have h1 : (∑ _u : V, ∑ v : V, (G.degree v : ℤ) ^ 2) =
      (Fintype.card V : ℤ) * ∑ v : V, (G.degree v : ℤ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2' : (∑ u : V, ∑ _v : V, (G.degree u : ℤ) ^ 2) =
      (Fintype.card V : ℤ) * ∑ u : V, (G.degree u : ℤ) ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h3 : (∑ u : V, ∑ v : V, 2 * (G.degree u : ℤ) * (G.degree v : ℤ)) =
      2 * (∑ u : V, (G.degree u : ℤ)) ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, 2 * (G.degree u : ℤ) * (G.degree v : ℤ)) =
        2 * (G.degree u : ℤ) * ∑ v : V, (G.degree v : ℤ) := fun u ↦ by
      rw [Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [h1, h2', h3] at h2z
  omega

/-- Variance identity for the total $\sigma$-index in terms of canonical
`SimpleGraph.firstZagrebIndex`:
$$\sigma_t(G) = \lvert V(G) \rvert \cdot M_1(G) - \left(\sum_{v \in V(G)} \deg_G(v)\right)^2.$$ -/
theorem totalSigmaIndex_eq_card_mul_firstZagrebIndex_sub
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (totalSigmaIndex G : ℝ) =
      (Fintype.card V : ℝ) * G.firstZagrebIndex - (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
  have hz : ((totalSigmaIndex G : ℤ) : ℝ) =
      ((Fintype.card V : ℤ) * (∑ v : V, (G.degree v : ℤ) ^ 2) -
        (∑ v : V, (G.degree v : ℤ)) ^ 2 : ℤ) :=
    congrArg Int.cast (totalSigmaIndex_eq_card_mul_sum_degree_sq_sub G)
  rw [G.firstZagrebIndex_eq_sum_degree_sq]
  simpa using hz

/-- Canonical `SimpleGraph.sigmaTotalIrregularity` counterpart of
`totalSigmaIndex_eq_card_mul_firstZagrebIndex_sub`:
$$\sigma_t(G) = \lvert V(G) \rvert \cdot M_1(G) - \left(\sum_{v \in V(G)} \deg_G(v)\right)^2.$$ -/
theorem sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      (Fintype.card V : ℝ) * G.firstZagrebIndex - (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
  rw [← coe_totalSigmaIndex_eq]
  exact totalSigmaIndex_eq_card_mul_firstZagrebIndex_sub G

end TotalSigmaSplit

end

end Papers.arxiv_2506_08213
