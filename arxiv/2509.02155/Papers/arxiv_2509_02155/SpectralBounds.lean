module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2509_02155.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# ABS Eigenvalue Sum-of-Squares Bounds and Harmonic Index Identities

Spectral moment identities and sharp modified-Zagreb ($R_{-1}$) upper bounds for the $ABS$
eigenvalues of finite simple graphs from Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and
A. N. Bhavale, *On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs*
(`arXiv:2509.02155v1`, Section 3):

1. **Harmonic index identities**: exact formulas for $\mathrm{tr}(\tilde{A}(G)^2)$,
   $\sum_{i=1}^n \mu_i^2 = 2(|E(G)| - H(G))$, and
   $\sum_{1 \le i < j \le n} \mu_i \mu_j = H(G) - |E(G)|$, valid for all finite simple graphs.
2. **Modified Zagreb ($R_{-1}$) bound and sharp equality characterization**: bridge from
   `SimpleGraph.generalRandicIndex (-1)` to `SimpleGraph.edgeDegreeSum`, dart-sum identity
   $\sum_{uv \in E(G)} (1 / d_u + 1 / d_v) = |V(G)|$ for graphs without isolated vertices, exact
   edgewise nonnegative gap decomposition for $(n - 1)(n - 2 R_{-1}(G)) - \sum_{i=1}^n \mu_i^2$,
   upper bound $\sum_{i=1}^n \mu_i^2 \le (n - 1)(n - 2 R_{-1}(G))$ for connected graphs of order
   $n \ge 3$, sharp equality characterization (`↔ G = ⊤`), exact $r$-regular identity
   $\sum_{i=1}^n \mu_i^2 = r(n - 2 R_{-1}(G))$, and a concrete $4$-vertex connected $2$-regular
   counterexample (`SimpleGraph.cycleGraph 4`) to the source's printed equality condition.

## Main declarations

- `Papers.arxiv_2509_02155.trace_absMatrix_sq`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_eq`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_mul_lt_eq`.
- `Papers.arxiv_2509_02155.generalRandicIndex_neg_one_eq_edgeDegreeSum`,
  `Papers.arxiv_2509_02155.edgeDegreeSum_inv_add_inv_eq_card`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_sub_bound_eq`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_le`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_eq_iff_eq_top`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.sum_absEigenvalues_sq_lt_cycleGraph_four`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`, Section 3):
- Theorem 3.10 (`\label{11}`, L537–550): `generalRandicIndex_neg_one_eq_edgeDegreeSum`,
  `edgeDegreeSum_inv_add_inv_eq_card`, `sum_absEigenvalues_sq_sub_bound_eq`,
  `sum_absEigenvalues_sq_le`, `sum_absEigenvalues_sq_eq_iff_eq_top`,
  `sum_absEigenvalues_sq_of_isRegularOfDegree`,
  `sum_absEigenvalues_sq_lt_cycleGraph_four`.
- Theorem 3.11 (L552–575): `trace_absMatrix_sq`, `sum_absEigenvalues_sq_eq`,
  `sum_absEigenvalues_mul_lt_eq`.

## Formalization Notes

- In Theorem 3.10 (`\label{11}`, `main__1_.tex`, L537–550, `arXiv:2509.02155v1`), the inequality
  $\sum_{i=1}^n \mu_i^2 \le (n - 1)(n - 2 R_{-1}(G))$ holds for every connected graph of order
  $n \ge 3$ (and hence $n \ge 4$), and for any $r$-regular graph with $r \ge 1$ the proof's display
  equation on L548 yields the exact identity $\sum_{i=1}^n \mu_i^2 = r(n - 2 R_{-1}(G))$. However,
  on L546 the proof assumes that every vertex of an $r$-regular graph has degree $n - 1$, leading
  to the statement on L539–540 that equality in $(n - 1)(n - 2 R_{-1}(G))$ holds if and only if $G$
  is $r$-regular. For the connected $2$-regular cycle graph $C_4$ (`SimpleGraph.cycleGraph 4`) on
  $n = 4$ vertices, $R_{-1}(C_4) = 1$, $\sum_{i=1}^4 \mu_i^2 = 4$, and
  $(n - 1)(n - 2 R_{-1}(C_4)) = 6$ (`sum_absEigenvalues_sq_lt_cycleGraph_four`). For connected
  graphs of order $n \ge 3$, equality holds if and only if $G$ is complete
  (`sum_absEigenvalues_sq_eq_iff_eq_top`).
-/

public section

open scoped Matrix Finset

namespace Papers.arxiv_2509_02155

open SimpleGraph

/-! ### 1. Harmonic Index Spectral Moment Identities -/

section HarmonicIdentities

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

private lemma sum_absEigenvalues_sq_eq_trace_absMatrix_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 = ((absMatrix G) ^ 2).trace := by
  let hH := G.isHermitian_weightedAdjMatrix absWeight absWeight_comm
  have hsum :
      ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 =
        ∑ v : V, (hH.eigenvalues v) ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [absEigenvalues_def, G.weightedAdjEigenvalues_def, hH.eigenvalues_apply_equivOfCardEq]
  have htr : ((absMatrix G) ^ 2).trace = ∑ v : V, (hH.eigenvalues v) ^ 2 := by
    rw [absMatrix_def]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_pow_eq_sum_eigenvalues_pow 2
  exact hsum.trans htr.symm

private lemma sq_sum_fin {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 =
      ∑ i : Fin n, (f i) ^ 2 +
        2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i * f j := by
  have hmul : (∑ i : Fin n, f i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f i * f j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hsplit : ∀ i j : Fin n,
      f i * f j =
        (if i = j then (f i) ^ 2 else 0) +
          ((if i < j then f i * f j else 0) + (if j < i then f i * f j else 0)) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne, lt_asymm hij]
    · simp only [↓reduceIte, lt_irrefl]; ring
    · simp [hji, hji.ne', lt_asymm hji]
  have hrew :
      ∑ i : Fin n, ∑ j : Fin n, f i * f j =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then (f i) ^ 2 else 0) +
            ((if i < j then f i * f j else 0) + (if j < i then f i * f j else 0))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  have hdiag :
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (f i) ^ 2 else 0) = ∑ i : Fin n, (f i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hlt :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i * f j :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
  have hgt :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then f i * f j else 0) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f i * f j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hmul, hrew]
  simp only [Finset.sum_add_distrib]
  rw [hdiag, hlt, hgt, two_mul]

/-- The trace of the squared $ABS$ matrix of any finite simple graph `G` equals
`2 * (#G.edgeFinset - harmonicIndex G)`. -/
theorem trace_absMatrix_sq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((absMatrix G) ^ 2).trace = 2 * ((#G.edgeFinset : ℝ) - harmonicIndex G) := by
  have hentry : ∀ u v : V,
      absMatrix G u v * absMatrix G v u =
        if G.Adj u v then 1 - harmonicWeight (G.degree u) (G.degree v) else 0 := fun u v ↦ by
    rw [absMatrix_apply, absMatrix_apply]
    by_cases huv : G.Adj u v
    · have hvu : G.Adj v u := huv.symm
      have hu : 1 ≤ G.degree u := one_le_degree_of_adj huv
      have hv : 1 ≤ G.degree v := one_le_degree_of_adj hvu
      have hsum : (2 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by
        exact_mod_cast Nat.add_le_add hu hv
      simp only [huv, hvu, ↓reduceIte]
      rw [absWeight_comm (G.degree v : ℝ) (G.degree u : ℝ), ← sq, absWeight_sq_of_two_le hsum,
        harmonicWeight_def]
    · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
      simp [huv, hvu]
  have htr :
      ((absMatrix G) ^ 2).trace =
        ∑ u : V, ∑ v : V,
          if G.Adj u v then 1 - harmonicWeight (G.degree u) (G.degree v) else 0 := by
    rw [sq, Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun v _ ↦ hentry u v
  let φ : ℝ → ℝ → ℝ := fun x y ↦ 1 - harmonicWeight x y
  have hφ_symm : ∀ x y : ℝ, φ x y = φ y x := fun x y ↦ by dsimp [φ]; rw [harmonicWeight_comm]
  have htop :
      (∑ u : V, ∑ v : V,
          if G.Adj u v then 1 - harmonicWeight (G.degree u) (G.degree v) else 0) =
        2 * G.degreeTopologicalIndex φ := by
    have hdef := G.degreeTopologicalIndex_def φ
    dsimp [φ] at hdef
    linarith
  have hedge : G.degreeTopologicalIndex φ = (#G.edgeFinset : ℝ) - harmonicIndex G := by
    rw [G.degreeTopologicalIndex_eq_edgeDegreeSum φ hφ_symm]
    have hcongr :
        G.edgeDegreeSum (fun x y : ℕ ↦ φ (x : ℝ) (y : ℝ)) (fun _ _ ↦ hφ_symm _ _) =
          G.edgeDegreeSum
            (fun x y : ℕ ↦ (1 : ℝ) + (-1 : ℝ) * harmonicWeight (x : ℝ) (y : ℝ))
            (fun x y ↦ by rw [harmonicWeight_comm]) :=
      G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by dsimp [φ]; ring
    rw [hcongr,
      G.edgeDegreeSum_add (w₁ := fun _ _ ↦ (1 : ℝ))
        (w₂ := fun x y ↦ (-1 : ℝ) * harmonicWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ rfl)
        (fun x y ↦ by rw [harmonicWeight_comm]),
      G.edgeDegreeSum_const, G.edgeDegreeSum_mul_left (-1) (fun _ _ ↦ harmonicWeight_comm _ _),
      ← harmonicIndex_def]
    ring
  rw [htr, htop, hedge]

/-- For any finite simple graph `G`, the sum of squares of its $ABS$ eigenvalues equals
`2 * (#G.edgeFinset - harmonicIndex G)`. -/
theorem sum_absEigenvalues_sq_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 =
      2 * ((#G.edgeFinset : ℝ) - harmonicIndex G) := by
  rw [sum_absEigenvalues_sq_eq_trace_absMatrix_sq, trace_absMatrix_sq]

/-- For any finite simple graph `G`, the sum of pairwise products $\mu_i \mu_j$ (`i < j`) of its
ordered $ABS$ eigenvalues equals `harmonicIndex G - #G.edgeFinset`. -/
theorem sum_absEigenvalues_mul_lt_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.filter (i < ·),
        absEigenvalues G i * absEigenvalues G j =
      harmonicIndex G - (#G.edgeFinset : ℝ) := by
  have hzero := sum_absEigenvalues_eq_zero G
  have hsq := sq_sum_fin (absEigenvalues G)
  rw [hzero, sum_absEigenvalues_sq_eq] at hsq
  linarith

end HarmonicIdentities

/-! ### 2. Modified Zagreb ($R_{-1}$) Bound and Equality Characterization -/

section ModifiedZagrebBound

/-- The modified second Zagreb index $R_{-1}(G)$ (`G.generalRandicIndex (-1)`) equals
$\sum_{uv \in E(G)} \frac{1}{d_u d_v}$. -/
theorem generalRandicIndex_neg_one_eq_edgeDegreeSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.generalRandicIndex (-1) =
      G.edgeDegreeSum (fun x y ↦ 1 / ((x : ℝ) * (y : ℝ))) (fun _ _ ↦ by ring) := by
  rw [G.generalRandicIndex_def]
  refine G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ ?_
  rw [Nat.cast_mul, Real.rpow_neg_one, one_div]

/-- For any finite simple graph `G` without isolated vertices (`∀ u, 0 < G.degree u`),
$\sum_{uv \in E(G)} (1 / d_u + 1 / d_v) = |V(G)|$. -/
theorem edgeDegreeSum_inv_add_inv_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u) :
    G.edgeDegreeSum (fun x y ↦ 1 / (x : ℝ) + 1 / (y : ℝ)) (fun _ _ ↦ add_comm _ _) =
      (Fintype.card V : ℝ) := by
  rw [G.edgeDegreeSum_add_eq_sum_degree_mul (fun x ↦ 1 / (x : ℝ))]
  have hterm : ∀ u : V, (G.degree u : ℝ) * (1 / (G.degree u : ℝ)) = 1 := fun u ↦
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (hdeg u).ne')
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

/-- Exact edgewise gap decomposition for $(n - 1)(n - 2 R_{-1}(G)) - \sum_{i=1}^n \mu_i^2$ on any
finite simple graph without isolated vertices. -/
theorem sum_absEigenvalues_sq_sub_bound_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u) :
    ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2 * G.generalRandicIndex (-1)) -
        ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 =
      G.edgeDegreeSum
        (fun x y ↦
          (((x : ℝ) + (y : ℝ) - 2) *
            ((x : ℝ) * (((Fintype.card V : ℝ) - 1) - (y : ℝ)) +
             (y : ℝ) * (((Fintype.card V : ℝ) - 1) - (x : ℝ)))) /
          ((x : ℝ) * (y : ℝ) * ((x : ℝ) + (y : ℝ))))
        (fun x y ↦ by ring) := by
  let N : ℝ := (Fintype.card V : ℝ)
  have hcard :
      N - 2 * G.generalRandicIndex (-1) =
        G.edgeDegreeSum
          (fun x y ↦ (1 / (x : ℝ) + 1 / (y : ℝ)) + (-2 : ℝ) * (1 / ((x : ℝ) * (y : ℝ))))
          (fun x y ↦ by ring) := by
    rw [G.edgeDegreeSum_add
        (w₁ := fun x y ↦ 1 / (x : ℝ) + 1 / (y : ℝ))
        (w₂ := fun x y ↦ (-2 : ℝ) * (1 / ((x : ℝ) * (y : ℝ))))
        (fun _ _ ↦ add_comm _ _) (fun _ _ ↦ by ring),
      G.edgeDegreeSum_mul_left (-2) (fun _ _ ↦ by ring),
      edgeDegreeSum_inv_add_inv_eq_card hdeg, ← generalRandicIndex_neg_one_eq_edgeDegreeSum]
    dsimp [N]; ring
  have hbound :
      (N - 1) * (N - 2 * G.generalRandicIndex (-1)) =
        G.edgeDegreeSum
          (fun x y ↦
            (N - 1) * ((1 / (x : ℝ) + 1 / (y : ℝ)) + (-2 : ℝ) * (1 / ((x : ℝ) * (y : ℝ)))))
          (fun x y ↦ by ring) := by
    rw [hcard, G.edgeDegreeSum_mul_left (N - 1)]
  have hneg_sq :
      -(∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2) =
        G.edgeDegreeSum
          (fun x y ↦ (-2 : ℝ) * ((1 : ℝ) + (-1 : ℝ) * harmonicWeight (x : ℝ) (y : ℝ)))
          (fun x y ↦ by rw [harmonicWeight_comm]) := by
    rw [sum_absEigenvalues_sq_eq, harmonicIndex_def,
      G.edgeDegreeSum_mul_left (-2) (fun x y ↦ by rw [harmonicWeight_comm]),
      G.edgeDegreeSum_add (w₁ := fun _ _ ↦ (1 : ℝ))
        (w₂ := fun x y ↦ (-1 : ℝ) * harmonicWeight (x : ℝ) (y : ℝ))
        (fun _ _ ↦ rfl) (fun x y ↦ by rw [harmonicWeight_comm]),
      G.edgeDegreeSum_const,
      G.edgeDegreeSum_mul_left (-1) (fun _ _ ↦ harmonicWeight_comm _ _)]
    ring
  change (N - 1) * (N - 2 * G.generalRandicIndex (-1)) -
      ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 = _
  rw [sub_eq_add_neg, hbound, hneg_sq,
    ← G.edgeDegreeSum_add (fun _ _ ↦ by ring) (fun x y ↦ by rw [harmonicWeight_comm])]
  refine G.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
  have hu : 1 ≤ G.degree u := one_le_degree_of_adj huv
  have hv : 1 ≤ G.degree v := one_le_degree_of_adj huv.symm
  have hx : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxy : (G.degree u : ℝ) + (G.degree v : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (G.degree u : ℝ) + (G.degree v : ℝ) := by
      exact_mod_cast (show 0 < G.degree u + G.degree v by omega)
    exact this.ne'
  rw [harmonicWeight_def]
  field_simp [hx, hy, hxy]
  ring

private lemma degree_pos_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (u : V) :
    0 < G.degree u := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact absurd rfl hwu
  | @cons _ z _ hadj _ => exact one_le_degree_of_adj hadj

private lemma walk_mem_pair_of_degree_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (hu1 : G.degree u = 1)
    (hv1 : G.degree v = 1) :
    ∀ {x y : V}, G.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) := by
  have honly : ∀ {a b : V}, G.Adj a b → G.degree a = 1 → ∀ z : V, G.Adj a z → z = b :=
    fun {a b} hab ha1 z haz ↦ by
      classical
      by_contra hzb
      have hsub : ({z, b} : Finset V) ⊆ G.neighborFinset a := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (G.mem_neighborFinset a x).mpr haz
        · rw [Finset.mem_singleton.mp hx']
          exact (G.mem_neighborFinset a b).mpr hab
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hzb, G.card_neighborFinset_eq_degree, ha1] at hcard
      omega
  intro x y p
  induction p with
  | nil => exact id
  | @cons x z y hadj _ ih =>
    rintro (rfl | rfl)
    · exact ih (Or.inr (honly huv hu1 z hadj))
    · exact ih (Or.inl (honly huv.symm hv1 z hadj))

private lemma three_le_degree_add_degree_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    3 ≤ G.degree u + G.degree v := by
  classical
  have hu : 1 ≤ G.degree u := one_le_degree_of_adj huv
  have hv : 1 ≤ G.degree v := one_le_degree_of_adj huv.symm
  by_contra hlt
  have hu1 : G.degree u = 1 := by omega
  have hv1 : G.degree v = 1 := by omega
  have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra! hall
    have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun w _ ↦ by
      by_cases hwu : w = u
      · exact Finset.mem_insert.mpr (Or.inl hwu)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hall w hwu)))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_pair (G.ne_of_adj huv)] at hcard
    omega
  obtain ⟨w, hwu, hwv⟩ := hex
  obtain ⟨p⟩ := hconn u w
  rcases walk_mem_pair_of_degree_one huv hu1 hv1 p (Or.inl rfl) with rfl | rfl
  · exact hwu rfl
  · exact hwv rfl

private lemma degree_le_card_sub_one_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) (u : V) :
    (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have hlt : G.degree u < Fintype.card V := G.degree_lt_card_verts u
  have hle : G.degree u ≤ Fintype.card V - 1 := by omega
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  exact (Nat.cast_le.mpr hle).trans_eq hcast

private lemma gapTerm_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 ≤ Fintype.card V) {u v : V} (huv : G.Adj u v) :
    0 ≤ (((G.degree u : ℝ) + (G.degree v : ℝ) - 2) *
          ((G.degree u : ℝ) * (((Fintype.card V : ℝ) - 1) - (G.degree v : ℝ)) +
           (G.degree v : ℝ) * (((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ)))) /
        ((G.degree u : ℝ) * (G.degree v : ℝ) * ((G.degree u : ℝ) + (G.degree v : ℝ))) := by
  have hu : 1 ≤ G.degree u := one_le_degree_of_adj huv
  have hv : 1 ≤ G.degree v := one_le_degree_of_adj huv.symm
  have hsum2 : (0 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by
      exact_mod_cast Nat.add_le_add hu hv
    linarith
  have hdu_le : 0 ≤ ((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ) :=
    sub_nonneg.mpr (degree_le_card_sub_one_real G hn u)
  have hdv_le : 0 ≤ ((Fintype.card V : ℝ) - 1) - (G.degree v : ℝ) :=
    sub_nonneg.mpr (degree_le_card_sub_one_real G hn v)
  have hden : 0 ≤ (G.degree u : ℝ) * (G.degree v : ℝ) * ((G.degree u : ℝ) + (G.degree v : ℝ)) :=
    by positivity
  exact div_nonneg
    (mul_nonneg hsum2 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hdv_le)
      (mul_nonneg (Nat.cast_nonneg _) hdu_le))) hden

/-- For any connected graph `G` of order `3 ≤ Fintype.card V`,
$\sum_{i=1}^n \mu_i^2 \le (n - 1)(n - 2 R_{-1}(G))$. -/
theorem sum_absEigenvalues_sq_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2 * G.generalRandicIndex (-1)) := by
  have hgap := sum_absEigenvalues_sq_sub_bound_eq (degree_pos_of_connected hconn (by omega))
  have hnn := G.edgeDegreeSum_nonneg
    (w := fun x y ↦
      (((x : ℝ) + (y : ℝ) - 2) *
        ((x : ℝ) * (((Fintype.card V : ℝ) - 1) - (y : ℝ)) +
         (y : ℝ) * (((Fintype.card V : ℝ) - 1) - (x : ℝ)))) /
      ((x : ℝ) * (y : ℝ) * ((x : ℝ) + (y : ℝ))))
    (fun x y ↦ by ring) (fun u v huv ↦ gapTerm_nonneg G (by omega) huv)
  linarith

private lemma eq_top_of_forall_degree_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ u : V, G.degree u = Fintype.card V - 1) :
    G = ⊤ := by
  classical
  ext u w
  simp only [top_adj]
  refine ⟨G.ne_of_adj, fun huw ↦ ?_⟩
  by_contra hnot
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase w := fun z hz ↦ by
    have hzu : z ≠ u := (G.ne_of_adj ((G.mem_neighborFinset u z).mp hz)).symm
    have hzw : z ≠ w := fun h ↦ hnot (h ▸ (G.mem_neighborFinset u z).mp hz)
    exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
  have hcard := Finset.card_le_card hsub
  have hw_mem : w ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩
  rw [G.card_neighborFinset_eq_degree, hdeg u, Finset.card_erase_of_mem hw_mem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hcard
  have hpos : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u, w, huw⟩⟩
  omega

/-- For any connected graph `G` of order `3 ≤ Fintype.card V`, equality
$\sum_{i=1}^n \mu_i^2 = (n - 1)(n - 2 R_{-1}(G))$ holds if and only if `G` is complete (`G = ⊤`). -/
theorem sum_absEigenvalues_sq_eq_iff_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 =
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2 * G.generalRandicIndex (-1)) ↔
      G = ⊤ := by
  have hdeg_pos : ∀ u : V, 0 < G.degree u := degree_pos_of_connected hconn (by omega)
  let gap : ℕ → ℕ → ℝ := fun x y ↦
    (((x : ℝ) + (y : ℝ) - 2) *
      ((x : ℝ) * (((Fintype.card V : ℝ) - 1) - (y : ℝ)) +
       (y : ℝ) * (((Fintype.card V : ℝ) - 1) - (x : ℝ)))) /
    ((x : ℝ) * (y : ℝ) * ((x : ℝ) + (y : ℝ)))
  have hgap_symm : ∀ x y, gap x y = gap y x := fun x y ↦ by dsimp [gap]; ring
  have hgap :
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2 * G.generalRandicIndex (-1)) -
          ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 =
        G.edgeDegreeSum gap hgap_symm := sum_absEigenvalues_sq_sub_bound_eq hdeg_pos
  refine ⟨fun heq ↦ ?_, fun htop ↦ ?_⟩
  · have hsum_zero : G.edgeDegreeSum gap hgap_symm = 0 := by linarith
    rw [edgeDegreeSum_def, edgeWeightSum_def] at hsum_zero
    have hzero_edge :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := G.edgeFinset)
        (f := Sym2.lift ⟨fun u v ↦ gap (G.degree u) (G.degree v), fun _ _ ↦ hgap_symm _ _⟩)
        fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v => exact gapTerm_nonneg G (by omega) (G.mem_edgeFinset.mp he)).mp hsum_zero
    refine eq_top_of_forall_degree_eq_card_sub_one fun u ↦ ?_
    obtain ⟨v, hv_mem⟩ : (G.neighborFinset u).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]; exact hdeg_pos u
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
    have he0 := hzero_edge s(u, v) (G.mem_edgeFinset.mpr huv)
    dsimp only [Sym2.lift_mk, gap] at he0
    have hsum_pos : (0 : ℝ) < (G.degree u : ℝ) + (G.degree v : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by
        exact_mod_cast three_le_degree_add_degree_of_connected hconn hn huv
      linarith
    have hu_pos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (one_le_degree_of_adj huv)
    have hv_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (one_le_degree_of_adj huv.symm)
    have hden_pos :
        0 < (G.degree u : ℝ) * (G.degree v : ℝ) * ((G.degree u : ℝ) + (G.degree v : ℝ)) :=
      by positivity
    have hinner_zero :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp he0).resolve_right hden_pos.ne')).resolve_left
        hsum_pos.ne'
    have h1_nn : 0 ≤ (G.degree u : ℝ) * (((Fintype.card V : ℝ) - 1) - (G.degree v : ℝ)) :=
      mul_nonneg hu_pos.le (sub_nonneg.mpr (degree_le_card_sub_one_real G (by omega) v))
    have h2_nn : 0 ≤ (G.degree v : ℝ) * (((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ)) :=
      mul_nonneg hv_pos.le (sub_nonneg.mpr (degree_le_card_sub_one_real G (by omega) u))
    have h2_zero :
        (G.degree v : ℝ) * (((Fintype.card V : ℝ) - 1) - (G.degree u : ℝ)) = 0 := by linarith
    have hdu_real : (G.degree u : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have := (mul_eq_zero.mp h2_zero).resolve_left hv_pos.ne'; linarith
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact Nat.cast_injective (hdu_real.trans hcast.symm)
  · have hdeg_top : ∀ u : V, (G.degree u : ℝ) = (Fintype.card V : ℝ) - 1 := fun u ↦ by
      have hnbhd : G.neighborFinset u = Finset.univ.erase u := by ext w; simp [htop, ne_comm]
      have hdu : G.degree u = Fintype.card V - 1 := by
        rw [← G.card_neighborFinset_eq_degree, hnbhd,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      rw [hdu, Nat.cast_sub (by omega), Nat.cast_one]
    have hcongr :
        G.edgeDegreeSum gap hgap_symm = G.edgeDegreeSum (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ rfl) :=
      G.edgeDegreeSum_congr _ _ fun u v _ ↦ by dsimp [gap]; rw [hdeg_top u, hdeg_top v]; ring
    have hsum_zero : G.edgeDegreeSum gap hgap_symm = 0 := by
      rw [hcongr, G.edgeDegreeSum_const, mul_zero]
    linarith

/-- On any `r`-regular finite simple graph `G` with `1 ≤ r`,
$\sum_{i=1}^n \mu_i^2 = r (n - 2 R_{-1}(G))$. -/
theorem sum_absEigenvalues_sq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    ∑ i : Fin (Fintype.card V), (absEigenvalues G i) ^ 2 =
      (r : ℝ) * ((Fintype.card V : ℝ) - 2 * G.generalRandicIndex (-1)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : ∀ u : V, 0 < G.degree u := fun u ↦ by rw [hreg u]; omega
  have hcard : (Fintype.card V : ℝ) = (#G.edgeFinset : ℝ) * (1 / (r : ℝ) + 1 / (r : ℝ)) := by
    rw [← edgeDegreeSum_inv_add_inv_eq_card hdeg, hreg.edgeDegreeSum_eq]
  have hrand : G.generalRandicIndex (-1) = (#G.edgeFinset : ℝ) * (1 / ((r : ℝ) * (r : ℝ))) := by
    rw [generalRandicIndex_neg_one_eq_edgeDegreeSum, hreg.edgeDegreeSum_eq]
  rw [sum_absEigenvalues_sq_eq, harmonicIndex_eq_of_isRegularOfDegree G hreg hr, hcard, hrand]
  field_simp [hr_ne]; ring

/-- Counterexample on $C_4$ (`SimpleGraph.cycleGraph 4`) showing that a connected $2$-regular graph
of order `4` satisfies strict inequality
$\sum_{i=1}^4 \mu_i^2 < (4 - 1)(4 - 2 R_{-1}(C_4))$ (`4 < 6`). -/
theorem sum_absEigenvalues_sq_lt_cycleGraph_four :
    (cycleGraph 4).Connected ∧
      Fintype.card (Fin 4) = 4 ∧
      (cycleGraph 4).IsRegularOfDegree 2 ∧
      ∑ i : Fin (Fintype.card (Fin 4)), (absEigenvalues (cycleGraph 4) i) ^ 2 <
        ((Fintype.card (Fin 4) : ℝ) - 1) *
          ((Fintype.card (Fin 4) : ℝ) - 2 * (cycleGraph 4).generalRandicIndex (-1)) := by
  have hcard : Fintype.card (Fin 4) = 4 := by decide
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hnot_top : cycleGraph 4 ≠ ⊤ := fun htop ↦ by
    have hadj : (cycleGraph 4).Adj 0 2 := by rw [htop, top_adj]; decide
    revert hadj; decide
  have hle := sum_absEigenvalues_sq_le hconn (by rw [hcard]; omega)
  have hne :
      ∑ i : Fin (Fintype.card (Fin 4)), (absEigenvalues (cycleGraph 4) i) ^ 2 ≠
        ((Fintype.card (Fin 4) : ℝ) - 1) *
          ((Fintype.card (Fin 4) : ℝ) - 2 * (cycleGraph 4).generalRandicIndex (-1)) := fun heq ↦
    hnot_top ((sum_absEigenvalues_sq_eq_iff_eq_top hconn (by rw [hcard]; omega)).mp heq)
  exact ⟨hconn, hcard, hreg, lt_of_le_of_ne hle hne⟩

end ModifiedZagrebBound

end Papers.arxiv_2509_02155
