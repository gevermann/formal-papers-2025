module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.CompleteBipartite
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2503_12909.Basic

/-!
# Special Graph Families, Parity of Sigma Irregularity, and Spectral Irregularity

This module formalizes under standard Lean axioms the exact $\sigma$-irregularity formulas for
complete bipartite graphs and double stars, the forgotten / second-Zagreb decomposition and
even-integer parity of $\sigma(G)$, and the Collatz–Sinogowitz / Hofmeister–Bell bounds and split
extremal graphs for spectral irregularity from Section 2 of Hamoud and Abdullah
(`arXiv:2503.12909`).

## Main declarations

- **Complete bipartite $\sigma$-irregularity**: `sigmaIrregularity_completeBipartiteGraph`,
  `sigmaIrregularity_completeBipartiteGraph_fin`.
- **Forgotten / second-Zagreb decomposition and even-integer parity**:
  `sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex`,
  `exists_even_int_sigmaIrregularity`, `exists_nat_two_mul_sigmaIrregularity`.
- **Double-star $\sigma$-irregularity**: `sigmaIrregularity_doubleStar`,
  `sigmaIrregularity_doubleStar_sub_one`.
- **Collatz–Sinogowitz / Hofmeister–Bell spectral irregularity**:
  `averageDegree_le_adjSpectralRadius`, `adjSpectralRadius_sub_averageDegree_le`,
  `adjSpectralRadius_sub_averageDegree_le_even`, `cliquePlusIsolates`, `cliquePlusIsolates_def`,
  `cliquePlusIsolates_adj`, `instDecidableRelCliquePlusIsolatesAdj`,
  `adjSpectralRadius_cliquePlusIsolates`, `averageDegree_cliquePlusIsolates`,
  `adjSpectralRadius_sub_averageDegree_cliquePlusIsolates_odd`,
  `adjSpectralRadius_sub_averageDegree_cliquePlusIsolates_even`,
  `sSup_adjSpectralRadius_sub_averageDegree_odd`,
  `sSup_adjSpectralRadius_sub_averageDegree_even`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Complete bipartite $\sigma$-irregularity (`main.tex` L152–154):
  `sigmaIrregularity_completeBipartiteGraph`, `sigmaIrregularity_completeBipartiteGraph_fin`.
- Decomposition $\sigma(G) = F(G) - 2 M_2(G)$ and even-integer parity (`\label{sigmathm}`,
  `main.tex` L155–161): `sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex`,
  `exists_even_int_sigmaIrregularity`, `exists_nat_two_mul_sigmaIrregularity`.
- Double-star $\sigma$-irregularity (`main.tex` L162–167): `sigmaIrregularity_doubleStar`,
  `sigmaIrregularity_doubleStar_sub_one`.
- Spectral irregularity bounds and odd/even maxima (`\label{proe1}`, `main.tex` L168–174):
  `averageDegree_le_adjSpectralRadius`, `adjSpectralRadius_sub_averageDegree_le`,
  `adjSpectralRadius_sub_averageDegree_le_even`, `cliquePlusIsolates`,
  `sSup_adjSpectralRadius_sub_averageDegree_odd`,
  `sSup_adjSpectralRadius_sub_averageDegree_even`.

## Formalization Notes

In `arXiv:2503.12909`, `\label{proe1}` (`main.tex` L168–174) introduces the largest eigenvalue
$\lambda(G)$ and mean vertex degree $\bar{d}(G)$ in its hypothesis and writes $\mathrm{irr}(G)$
in the displayed piecewise formula $\frac{1}{4}n - \frac{1}{2}$ ($n$ even) and
$\frac{1}{4}n - \frac{1}{2} + \frac{1}{4n}$ ($n$ odd), which is the classical Hofmeister–Bell
maximum for the Collatz–Sinogowitz spectral irregularity $\varepsilon(G) = \lambda_1(G) -
\bar{d}(G)$ proved here (`sSup_adjSpectralRadius_sub_averageDegree_even`,
`sSup_adjSpectralRadius_sub_averageDegree_odd`); tree counterexamples to the literal Albertson
reading are proved in `TreeIrregularity.lean`.
-/

public section

open scoped Finset Matrix PaperLib.SimpleGraph

namespace Papers.arxiv_2503_12909

private lemma finite_simpleGraph_set {V : Type*} [Finite V] (S : Set (SimpleGraph V)) :
    S.Finite := by
  have : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.Adj fun _ _ h ↦ SimpleGraph.ext h
  exact Set.toFinite S

/-! ### 1. Exact $\sigma$-Irregularity of Complete Bipartite Graphs -/

section CompleteBipartiteSigma

private lemma degree_completeBipartiteGraph_inl {α β : Type*} [Fintype α] [Fintype β] (a : α) :
    (completeBipartiteGraph α β).degree (.inl a) = Fintype.card β := by
  have hset : (completeBipartiteGraph α β).neighborSet (.inl a) =
      Set.range (Sum.inr : β → α ⊕ β) := by
    ext (a' | b) <;> simp [SimpleGraph.mem_neighborSet]
  rw [← SimpleGraph.ncard_neighborSet, hset, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma degree_completeBipartiteGraph_inr {α β : Type*} [Fintype α] [Fintype β] (b : β) :
    (completeBipartiteGraph α β).degree (.inr b) = Fintype.card α := by
  have hset : (completeBipartiteGraph α β).neighborSet (.inr b) =
      Set.range (Sum.inl : α → α ⊕ β) := by
    ext (a | b') <;> simp [SimpleGraph.mem_neighborSet]
  rw [← SimpleGraph.ncard_neighborSet, hset, ← Set.image_univ,
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Exact $\sigma$-irregularity of a finite complete bipartite graph $K_{\alpha, \beta}$:
$\sigma(K_{\alpha, \beta}) = |\alpha|\,|\beta|\,(|\beta| - |\alpha|)^2$. -/
theorem sigmaIrregularity_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).sigmaIrregularity =
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) *
        ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) ^ 2 := by
  let K := completeBipartiteGraph α β
  rw [SimpleGraph.sigmaIrregularity_def]
  have hconst : K.edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) (fun _ _ ↦ by ring) =
      K.edgeDegreeSum (fun _ _ ↦ ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) ^ 2)
        (fun _ _ ↦ rfl) := by
    refine K.edgeDegreeSum_congr _ _ fun u v huv ↦ ?_
    rcases u with a | b <;> rcases v with a' | b'
    · simp [K] at huv
    · rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr]
    · rw [degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl]; ring
    · simp [K] at huv
  rw [hconst, K.edgeDegreeSum_const,
    PaperLib.SimpleGraph.card_edgeFinset_completeBipartiteGraph, Nat.cast_mul]

/-- Exact $\sigma$-irregularity of $K_{m, n}$ on `Fin m ⊕ Fin n`. -/
theorem sigmaIrregularity_completeBipartiteGraph_fin (m n : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin n)).sigmaIrregularity =
      (m : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) ^ 2 := by
  simp [sigmaIrregularity_completeBipartiteGraph]

end CompleteBipartiteSigma

/-! ### 2. Forgotten / Second-Zagreb Decomposition and Evenness of $\sigma(G)$ -/

section SigmaParity

/-- Decomposition $\sigma(G) = F(G) - 2 M_2(G)$ expressing $\sigma$-irregularity in terms of the
forgotten topological index and the second Zagreb index. -/
theorem sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity = G.forgottenIndex - 2 * G.secondZagrebIndex := by
  have hadd : G.sigmaIrregularity + 2 * G.secondZagrebIndex = G.forgottenIndex := by
    rw [SimpleGraph.sigmaIrregularity_def, SimpleGraph.secondZagrebIndex_def,
      ← G.edgeDegreeSum_mul_left 2, ← G.edgeDegreeSum_add, SimpleGraph.forgottenIndex_def]
    exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  linarith

/-- For every finite simple graph `G`, `G.sigmaIrregularity` is the real cast of an even
integer. -/
theorem exists_even_int_sigmaIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ k : ℤ, Even k ∧ G.sigmaIrregularity = (k : ℝ) := by
  let F_nat : ℕ := ∑ u : V, G.degree u ^ 3
  let M2_nat : ℕ :=
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ G.degree u * G.degree v, fun _ _ ↦ mul_comm _ _⟩ e
  have hF_cast : (F_nat : ℝ) = G.forgottenIndex := by
    rw [G.forgottenIndex_eq_sum_degree_cube]; simp [F_nat]
  have hM2_cast : (M2_nat : ℝ) = G.secondZagrebIndex := by
    rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
      SimpleGraph.edgeWeightSum_def]
    dsimp [M2_nat]; rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ u v => simp
  have hcube_even : ∀ d : ℕ, Even ((d : ℤ) ^ 3 - (d : ℤ)) := fun d ↦ by
    rcases Nat.even_or_odd d with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨4 * (c : ℤ) ^ 3 - (c : ℤ), ?_⟩; push_cast; ring
    · refine ⟨4 * (c : ℤ) ^ 3 + 6 * (c : ℤ) ^ 2 + 2 * (c : ℤ), ?_⟩; push_cast; ring
  have hsum_deg_even : Even (∑ u : V, (G.degree u : ℤ)) := by
    have hshake : ∑ u : V, (G.degree u : ℤ) = 2 * (#G.edgeFinset : ℤ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    exact hshake ▸ ⟨(#G.edgeFinset : ℤ), by ring⟩
  have hsum_diff_even : Even (∑ u : V, ((G.degree u : ℤ) ^ 3 - (G.degree u : ℤ))) := by
    classical
    refine Finset.induction_on Finset.univ (by simp) fun u s hu ih ↦ ?_
    rw [Finset.sum_insert hu]
    exact (hcube_even (G.degree u)).add ih
  have hF_even : Even (F_nat : ℤ) := by
    have hsplit : (F_nat : ℤ) =
        (∑ u : V, ((G.degree u : ℤ) ^ 3 - (G.degree u : ℤ))) +
          ∑ u : V, (G.degree u : ℤ) := by
      simp [F_nat, Finset.sum_sub_distrib]
    exact hsplit ▸ hsum_diff_even.add hsum_deg_even
  refine ⟨(F_nat : ℤ) - 2 * (M2_nat : ℤ), hF_even.sub ⟨(M2_nat : ℤ), by ring⟩, ?_⟩
  rw [sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex, ← hF_cast, ← hM2_cast]
  push_cast; rfl

/-- For every finite simple graph `G`, `G.sigmaIrregularity` equals `(2 * m : ℕ)` for some
`m : ℕ`. -/
theorem exists_nat_two_mul_sigmaIrregularity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ m : ℕ, G.sigmaIrregularity = ((2 * m : ℕ) : ℝ) := by
  obtain ⟨k, ⟨c, rfl⟩, hk⟩ := exists_even_int_sigmaIrregularity G
  have hnn : ((0 : ℤ) : ℝ) ≤ ((c + c : ℤ) : ℝ) := by
    simpa [hk] using G.sigmaIrregularity_nonneg
  have hc0 : 0 ≤ c := by
    have hcc : (0 : ℤ) ≤ c + c := Int.cast_le.mp hnn
    omega
  lift c to ℕ using hc0
  refine ⟨c, ?_⟩
  rw [hk]; push_cast; ring

end SigmaParity

/-! ### 3. Exact $\sigma$-Irregularity of Double Stars -/

section DoubleStarSigma

/-- Exact $\sigma$-irregularity of `SimpleGraph.doubleStar m n` for all leaf counts `m, n : ℕ`. -/
theorem sigmaIrregularity_doubleStar (m n : ℕ) :
    (SimpleGraph.doubleStar m n).sigmaIrregularity =
      ((m : ℝ) - (n : ℝ)) ^ 2 + (m : ℝ) ^ 3 + (n : ℝ) ^ 3 := by
  let G := SimpleGraph.doubleStar m n
  have hF : G.forgottenIndex =
      ((m : ℝ) + 1) ^ 3 + ((n : ℝ) + 1) ^ 3 + (m : ℝ) + (n : ℝ) := by
    rw [G.forgottenIndex_eq_sum_degree_cube, Fintype.sum_sum_type, Fintype.sum_option,
      Fintype.sum_option]
    simp only [G, SimpleGraph.degree_doubleStar_inl_none,
      SimpleGraph.degree_doubleStar_inr_none, SimpleGraph.degree_doubleStar_inl_some,
      SimpleGraph.degree_doubleStar_inr_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have h2M2 : 2 * G.secondZagrebIndex =
      2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) + 2 * (m : ℝ) * ((m : ℝ) + 1) +
        2 * (n : ℝ) * ((n : ℝ) + 1) := by
    have h2M2_sum : 2 * G.secondZagrebIndex =
        ∑ u : Option (Fin m) ⊕ Option (Fin n),
          (G.degree u : ℝ) * ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) := by
      have h2 : ∑ u : Option (Fin m) ⊕ Option (Fin n),
            (G.degree u : ℝ) * ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) =
          ∑ d : G.Dart, (G.degree d.fst : ℝ) * (G.degree d.snd : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun d _ ↦ d.snd)
          (fun d hd ↦
            (G.mem_neighborFinset u d.snd).mpr ((Finset.mem_filter.mp hd).2 ▸ d.adj))
          (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
            have hf₁ := (Finset.mem_filter.mp hd₁).2
            have hf₂ := (Finset.mem_filter.mp hd₂).2
            rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
            dsimp at hf₁ hf₂ hsnd; subst hf₁ hf₂ hsnd; rfl)
          (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      have h3 : ∑ d : G.Dart, (G.degree d.fst : ℝ) * (G.degree d.snd : ℝ) =
          2 * G.secondZagrebIndex := by
        rw [SimpleGraph.secondZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
          SimpleGraph.edgeWeightSum_def, Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
            (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
              {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
            ext ⟨⟨a, b⟩, hab⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim
                (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact Or.inl rfl)
                (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact Or.inr rfl),
              fun h ↦ h.elim (fun h1 ↦ by cases h1; rfl)
                (fun h2 ↦ by cases h2; exact Sym2.eq_swap)⟩
          have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
            G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
          rw [hfib, Finset.sum_pair hne]
          dsimp; ring
      exact h3.symm.trans h2.symm
    have hnb_inl_none : G.neighborFinset (.inl none) =
        insert (.inr none) (Finset.univ.image fun i : Fin m ↦ .inl (some i)) := by
      ext (a | b) <;> [cases a; cases b] <;> simp [SimpleGraph.mem_neighborFinset, G]
    have hnb_inr_none : G.neighborFinset (.inr none) =
        insert (.inl none) (Finset.univ.image fun j : Fin n ↦ .inr (some j)) := by
      ext (a | b) <;> [cases a; cases b] <;> simp [SimpleGraph.mem_neighborFinset, G]
    have hnb_inl_some :
        ∀ i : Fin m, G.neighborFinset (.inl (some i)) = {.inl none} := fun _ ↦ by
      ext (a | b) <;> [cases a; cases b] <;> simp [SimpleGraph.mem_neighborFinset, G]
    have hnb_inr_some :
        ∀ j : Fin n, G.neighborFinset (.inr (some j)) = {.inr none} := fun _ ↦ by
      ext (a | b) <;> [cases a; cases b] <;> simp [SimpleGraph.mem_neighborFinset, G]
    rw [h2M2_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
      hnb_inl_none, hnb_inr_none, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj (Sum.inl.inj h)),
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj (Sum.inr.inj h))]
    simp_rw [hnb_inl_some, hnb_inr_some, Finset.sum_singleton]
    simp only [G, SimpleGraph.degree_doubleStar_inl_none,
      SimpleGraph.degree_doubleStar_inr_none, SimpleGraph.degree_doubleStar_inl_some,
      SimpleGraph.degree_doubleStar_inr_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex, hF, h2M2]
  ring

/-- Exact $\sigma$-irregularity of the double star $S_{r, k}$
(`SimpleGraph.doubleStar (k - 1) (r - 1)`) whose central vertices have degrees $k \ge 1$ and
$r \ge 1$: $\sigma(S_{r, k}) = (k - 1)^3 + k^2 + (r - 1)^3 + r^2 - 2 k r$. -/
theorem sigmaIrregularity_doubleStar_sub_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (SimpleGraph.doubleStar (k - 1) (r - 1)).sigmaIrregularity =
      ((k : ℝ) - 1) ^ 3 + (k : ℝ) ^ 2 + ((r : ℝ) - 1) ^ 3 + (r : ℝ) ^ 2 -
        2 * (k : ℝ) * (r : ℝ) := by
  rw [sigmaIrregularity_doubleStar, Nat.cast_sub hk, Nat.cast_sub hr, Nat.cast_one]; ring

end DoubleStarSigma

/-! ### 4. Collatz–Sinogowitz Spectral Irregularity and Hofmeister–Bell Extrema -/

section SpectralIrregularity

/-- Collatz–Sinogowitz lower bound: on every finite simple graph `G`, the average degree never
exceeds the adjacency spectral radius ($\bar{d}(G) \le \lambda_1(G)$). -/
theorem averageDegree_le_adjSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.averageDegree ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · let c : V → ℝ := Function.const V 1
    have hc : c ≠ 0 := by obtain ⟨v₀⟩ := hV; exact Function.ne_iff.mpr ⟨v₀, by simp [c]⟩
    refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc ?_
    have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by simp [c, dotProduct]
    have hAc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = ∑ v : V, (G.degree v : ℝ) := by simp [c, dotProduct]
    rw [hcc, hAc, G.averageDegree_mul_card_eq_sum_degrees]

private lemma adjMatrix_mulVec_eq_sum_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → ℝ) (x : V) :
    (G.adjMatrix ℝ *ᵥ v) x = ∑ y ∈ G.neighborFinset x, v y := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]

private lemma exists_vertex_adjSpectralRadius_bounds {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u : V, G.adjSpectralRadius ≤ (G.degree u : ℝ) ∧
      G.adjSpectralRadius ^ 2 ≤ ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) := by
  let μ := G.adjSpectralRadius
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hvu_pos : 0 < v u := by
    by_contra! hle0
    have hv0 : v = 0 := funext fun x ↦ le_antisymm ((hu_max x (Finset.mem_univ x)).trans hle0)
      (hv_nn x)
    simp [hv0] at hv1
  have hrow : ∀ x : V, ∑ y ∈ G.neighborFinset x, v y = μ * v x := fun x ↦ by
    simpa [adjMatrix_mulVec_eq_sum_neighborFinset] using congrFun heig x
  have hrow_le : ∀ x : V, ∑ y ∈ G.neighborFinset x, v y ≤ (G.degree x : ℝ) * v u := fun x ↦
    (Finset.sum_le_sum fun y _ ↦ hu_max y (Finset.mem_univ y)).trans_eq
      (by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul])
  refine ⟨u, le_of_mul_le_mul_right ((hrow u).symm.trans_le (hrow_le u)) hvu_pos,
    le_of_mul_le_mul_right ?_ hvu_pos⟩
  calc μ ^ 2 * v u = μ * (μ * v u) := by ring
    _ = μ * ∑ w ∈ G.neighborFinset u, v w := by rw [hrow u]
    _ = ∑ w ∈ G.neighborFinset u, ∑ z ∈ G.neighborFinset w, v z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ (hrow w).symm
    _ ≤ (∑ w ∈ G.neighborFinset u, (G.degree w : ℝ)) * v u := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun w _ ↦ hrow_le w

/-- Hofmeister–Bell upper bound on the Collatz–Sinogowitz spectral irregularity: for every
nonempty finite simple graph `G` on `n = Fintype.card V` vertices,
$\lambda_1(G) - \bar{d}(G) \le \frac{n}{4} - \frac{1}{2} + \frac{1}{4n}$. -/
theorem adjSpectralRadius_sub_averageDegree_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius - G.averageDegree ≤
      (Fintype.card V : ℝ) / 4 - 1 / 2 + 1 / (4 * (Fintype.card V : ℝ)) := by
  classical
  let μ := G.adjSpectralRadius
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨u, hμ_deg, hμ_sq⟩ := exists_vertex_adjSpectralRadius_bounds G
  have hsum_deg : (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) ≤
      G.averageDegree * n := by
    rw [← Finset.sum_insert (f := fun x : V ↦ (G.degree x : ℝ)) (G.notMem_neighborFinset_self u),
      G.averageDegree_mul_card_eq_sum_degrees]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Nat.cast_nonneg _
  have hquad : μ ^ 2 + μ ≤ G.averageDegree * n := by linarith
  have hdiff : 0 ≤ 4 * n * ((n / 4 - 1 / 2 + 1 / (4 * n)) - (μ - G.averageDegree)) := by
    have halg : 4 * n * ((n / 4 - 1 / 2 + 1 / (4 * n)) - (μ - G.averageDegree)) =
        (2 * μ - (n - 1)) ^ 2 + 4 * (G.averageDegree * n - (μ ^ 2 + μ)) := by field_simp; ring
    rw [halg]; nlinarith [sq_nonneg (2 * μ - (n - 1))]
  have hsub_nn := nonneg_of_mul_nonneg_right hdiff (by positivity : 0 < 4 * n)
  linarith

/-- Bell's sharp even-order upper bound on the Collatz–Sinogowitz spectral irregularity: for every
finite simple graph `G` on an even number `n = Fintype.card V ≥ 2` of vertices,
$\lambda_1(G) - \bar{d}(G) \le \frac{n}{4} - \frac{1}{2}$. -/
theorem adjSpectralRadius_sub_averageDegree_le_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hEven : Even (Fintype.card V))
    (hV : 2 ≤ Fintype.card V) :
    G.adjSpectralRadius - G.averageDegree ≤ (Fintype.card V : ℝ) / 4 - 1 / 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨q, hq_card⟩ := hEven
  have hq1 : 1 ≤ q := by omega
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
  have hn_eq : (Fintype.card V : ℝ) = 2 * (q : ℝ) := by
    rw [hq_card, Nat.cast_add]; ring
  let μ := G.adjSpectralRadius
  let d := G.averageDegree
  have hd_nn : 0 ≤ d := G.averageDegree_nonneg
  have hμ_nn : 0 ≤ μ := hd_nn.trans (averageDegree_le_adjSpectralRadius G)
  obtain ⟨u, hμ_deg, hμ_sq⟩ := exists_vertex_adjSpectralRadius_bounds G
  have hsum_deg : (G.degree u : ℝ) + ∑ w ∈ G.neighborFinset u, (G.degree w : ℝ) ≤
      d * (2 * (q : ℝ)) := by
    rw [← hn_eq,
      ← Finset.sum_insert (f := fun x : V ↦ (G.degree x : ℝ)) (G.notMem_neighborFinset_self u),
      G.averageDegree_mul_card_eq_sum_degrees]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Nat.cast_nonneg _
  rw [show (Fintype.card V : ℝ) / 4 - 1 / 2 = ((q : ℝ) - 1) / 2 by rw [hn_eq]; ring]
  by_cases hdu : q ≤ G.degree u
  · have hdu_r : (q : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr hdu
    have hμ_sq_le : μ ^ 2 ≤ d * (2 * (q : ℝ)) - (q : ℝ) := by linarith
    have hsq_le : μ ^ 2 ≤ (d + ((q : ℝ) - 1) / 2) ^ 2 := by
      have hid : (d + ((q : ℝ) - 1) / 2) ^ 2 - (d * (2 * (q : ℝ)) - (q : ℝ)) =
          (d - ((q : ℝ) + 1) / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (d - ((q : ℝ) + 1) / 2)]
    by_contra! hgt
    nlinarith
  · have hdu_le : G.degree u ≤ q - 1 := by omega
    have hμ_le_q : μ ≤ (q : ℝ) - 1 := by
      refine hμ_deg.trans ?_
      rw [← Nat.cast_one, ← Nat.cast_sub hq1]
      exact Nat.cast_le.mpr hdu_le
    by_cases hd_ge : ((q : ℝ) - 1) / 2 ≤ d
    · linarith
    · push Not at hd_ge
      have hquad : μ ^ 2 + μ ≤ d * (2 * (q : ℝ)) := by linarith
      have hsq_le : (μ + 1 / 2) ^ 2 ≤ (d + (q : ℝ) / 2) ^ 2 := by
        have hid : (d + (q : ℝ) / 2) ^ 2 - (d * (2 * (q : ℝ)) + 1 / 4) =
            (((q : ℝ) - 1) / 2 - d) * (((q : ℝ) + 1) / 2 - d) := by ring
        have hprod : 0 ≤ (((q : ℝ) - 1) / 2 - d) * (((q : ℝ) + 1) / 2 - d) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      by_contra! hgt
      nlinarith

/-- The split graph $K_k \sqcup \overline{K}_{n - k}$ on `Fin n`: vertices `< k` form a clique and
vertices `≥ k` are isolated. -/
def cliquePlusIsolates (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val < k ∧ j.val < k
  symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `cliquePlusIsolates`. -/
theorem cliquePlusIsolates_def (n k : ℕ) :
    cliquePlusIsolates n k =
      { Adj := fun i j ↦ i ≠ j ∧ i.val < k ∧ j.val < k
        symm := ⟨fun _ _ ⟨hne, hi, hj⟩ ↦ ⟨hne.symm, hj, hi⟩⟩
        loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency in `cliquePlusIsolates n k`. -/
@[simp, grind =] theorem cliquePlusIsolates_adj {n k : ℕ} {i j : Fin n} :
    (cliquePlusIsolates n k).Adj i j ↔ i ≠ j ∧ i.val < k ∧ j.val < k := by rfl

/-- Decidable adjacency instance for `cliquePlusIsolates n k`. -/
instance instDecidableRelCliquePlusIsolatesAdj (n k : ℕ) :
    DecidableRel (cliquePlusIsolates n k).Adj :=
  fun _ _ ↦ decidable_of_iff _ cliquePlusIsolates_adj.symm

private lemma degree_cliquePlusIsolates {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (cliquePlusIsolates n k).degree i = if i.val < k then k - 1 else 0 := by
  let C : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k)
  have hC_card : #C = k := card_filter_val_lt hk
  rw [← (cliquePlusIsolates n k).card_neighborFinset_eq_degree]
  split_ifs with hi
  · have hnb : (cliquePlusIsolates n k).neighborFinset i = C.erase i := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, cliquePlusIsolates_adj, Finset.mem_erase, C,
        Finset.mem_filter, Finset.mem_univ, true_and, hi]
      tauto
    have hiC : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hnb, Finset.card_erase_of_mem hiC, hC_card]
  · have hnb : (cliquePlusIsolates n k).neighborFinset i = ∅ := by
      ext j; simp [SimpleGraph.mem_neighborFinset, hi]
    rw [hnb, Finset.card_empty]

/-- For `1 ≤ k` and `k ≤ n`, `cliquePlusIsolates n k` has adjacency spectral radius `k - 1`. -/
theorem adjSpectralRadius_cliquePlusIsolates {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (cliquePlusIsolates n k).adjSpectralRadius = ((k - 1 : ℕ) : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hμ, _⟩ := exists_vertex_adjSpectralRadius_bounds (cliquePlusIsolates n k)
    refine hμ.trans ?_
    rw [degree_cliquePlusIsolates hkn u]; split_ifs <;> simp
  · let c : Fin n → ℝ := fun i ↦ if i.val < k then 1 else 0
    have hc_ne : c ≠ 0 :=
      Function.ne_iff.mpr ⟨⟨0, by omega⟩, by simp [c, show 0 < k by omega]⟩
    have heig : (cliquePlusIsolates n k).adjMatrix ℝ *ᵥ c = ((k - 1 : ℕ) : ℝ) • c := by
      ext i
      rw [adjMatrix_mulVec_eq_sum_neighborFinset, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i.val < k
      · have hcongr : ∑ j ∈ (cliquePlusIsolates n k).neighborFinset i, c j =
            ∑ _j ∈ (cliquePlusIsolates n k).neighborFinset i, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj_lt := ((cliquePlusIsolates n k).mem_neighborFinset i j |>.mp hj).2.2
            simp [c, hj_lt]
        rw [hcongr, Finset.sum_const, (cliquePlusIsolates n k).card_neighborFinset_eq_degree,
          degree_cliquePlusIsolates hkn i, nsmul_eq_mul]
        simp [c, hi]
      · have hnb : (cliquePlusIsolates n k).neighborFinset i = ∅ := by
          ext j; simp [SimpleGraph.mem_neighborFinset, hi]
        simp [hnb, c, hi]
    refine (cliquePlusIsolates n k).le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
    rw [heig, dotProduct_smul, smul_eq_mul]

/-- For `1 ≤ k` and `k ≤ n`, `cliquePlusIsolates n k` has average degree `k * (k - 1) / n`. -/
theorem averageDegree_cliquePlusIsolates {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (cliquePlusIsolates n k).averageDegree = ((k : ℝ) * ((k : ℝ) - 1)) / (n : ℝ) := by
  let C : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k)
  have hC_card : #C = k := card_filter_val_lt hkn
  rw [SimpleGraph.averageDegree_eq_sum_degrees_div, Fintype.card_fin]
  congr 1
  simp_rw [degree_cliquePlusIsolates hkn]
  have hsum : ∑ i : Fin n, ((if i.val < k then k - 1 else 0 : ℕ) : ℝ) =
      ∑ i : Fin n, if i.val < k then ((k : ℝ) - 1) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs
      · rw [Nat.cast_sub hk1, Nat.cast_one]
      · simp
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, hC_card, nsmul_eq_mul]

/-- For odd `n`, `cliquePlusIsolates n ((n + 1) / 2)` attains the exact Hofmeister–Bell upper
bound $\frac{n}{4} - \frac{1}{2} + \frac{1}{4n}$. -/
theorem adjSpectralRadius_sub_averageDegree_cliquePlusIsolates_odd {n : ℕ} (hn : Odd n) :
    (cliquePlusIsolates n ((n + 1) / 2)).adjSpectralRadius -
        (cliquePlusIsolates n ((n + 1) / 2)).averageDegree =
      (n : ℝ) / 4 - 1 / 2 + 1 / (4 * (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := hn
  have hk_eq : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hk_eq, adjSpectralRadius_cliquePlusIsolates (by omega) (by omega),
    averageDegree_cliquePlusIsolates (by omega) (by omega)]
  have hsub : (m + 1 - 1 : ℕ) = m := by omega
  rw [hsub]
  have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- For odd `n`, the maximum of $\lambda_1(G) - \bar{d}(G)$ over all graphs on `Fin n` equals
$\frac{n}{4} - \frac{1}{2} + \frac{1}{4n}$. -/
theorem sSup_adjSpectralRadius_sub_averageDegree_odd {n : ℕ} (hn : Odd n) :
    sSup ((fun G : SimpleGraph (Fin n) ↦
      @SimpleGraph.adjSpectralRadius _ _ G (Classical.decRel G.Adj) -
        @SimpleGraph.averageDegree _ _ G (Classical.decRel G.Adj)) '' Set.univ) =
      (n : ℝ) / 4 - 1 / 2 + 1 / (4 * (n : ℝ)) := by
  obtain ⟨m, hm⟩ := hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let f : SimpleGraph (Fin n) → ℝ := fun G ↦
    @SimpleGraph.adjSpectralRadius _ _ G (Classical.decRel G.Adj) -
      @SimpleGraph.averageDegree _ _ G (Classical.decRel G.Adj)
  have hfin : (f '' (Set.univ : Set (SimpleGraph (Fin n)))).Finite :=
    (finite_simpleGraph_set Set.univ).image f
  let G₀ := cliquePlusIsolates n ((n + 1) / 2)
  have hdec : Classical.decRel G₀.Adj = instDecidableRelCliquePlusIsolatesAdj n ((n + 1) / 2) :=
    Subsingleton.elim _ _
  have hfG₀ : f G₀ = (n : ℝ) / 4 - 1 / 2 + 1 / (4 * (n : ℝ)) := by
    dsimp [f]
    rw [hdec]
    exact adjSpectralRadius_sub_averageDegree_cliquePlusIsolates_odd ⟨m, hm⟩
  refine le_antisymm ?_ (hfG₀ ▸ le_csSup hfin.bddAbove ⟨G₀, Set.mem_univ _, rfl⟩)
  refine csSup_le ⟨f G₀, G₀, Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨G, -, rfl⟩
  simpa [f, Fintype.card_fin] using
    @adjSpectralRadius_sub_averageDegree_le (Fin n) _ _ G (Classical.decRel G.Adj)

/-- For even `n ≥ 2`, `cliquePlusIsolates n (n / 2)` achieves spectral irregularity
$\frac{n}{4} - \frac{1}{2}$. -/
theorem adjSpectralRadius_sub_averageDegree_cliquePlusIsolates_even {n : ℕ} (hn : Even n)
    (hn2 : 2 ≤ n) :
    (cliquePlusIsolates n (n / 2)).adjSpectralRadius -
        (cliquePlusIsolates n (n / 2)).averageDegree =
      (n : ℝ) / 4 - 1 / 2 := by
  obtain ⟨m, rfl⟩ := hn
  have hm1 : 1 ≤ m := by omega
  have hk_eq : (m + m) / 2 = m := by omega
  rw [hk_eq, adjSpectralRadius_cliquePlusIsolates hm1 (by omega),
    averageDegree_cliquePlusIsolates hm1 (by omega), Nat.cast_sub hm1, Nat.cast_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp; ring

/-- For even `n ≥ 2`, the maximum of $\lambda_1(G) - \bar{d}(G)$ over all graphs on `Fin n` equals
$\frac{n}{4} - \frac{1}{2}$. -/
theorem sSup_adjSpectralRadius_sub_averageDegree_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    sSup ((fun G : SimpleGraph (Fin n) ↦
      @SimpleGraph.adjSpectralRadius _ _ G (Classical.decRel G.Adj) -
        @SimpleGraph.averageDegree _ _ G (Classical.decRel G.Adj)) '' Set.univ) =
      (n : ℝ) / 4 - 1 / 2 := by
  let f : SimpleGraph (Fin n) → ℝ := fun G ↦
    @SimpleGraph.adjSpectralRadius _ _ G (Classical.decRel G.Adj) -
      @SimpleGraph.averageDegree _ _ G (Classical.decRel G.Adj)
  have hfin : (f '' (Set.univ : Set (SimpleGraph (Fin n)))).Finite :=
    (finite_simpleGraph_set Set.univ).image f
  let G₀ := cliquePlusIsolates n (n / 2)
  have hdec : Classical.decRel G₀.Adj = instDecidableRelCliquePlusIsolatesAdj n (n / 2) :=
    Subsingleton.elim _ _
  have hfG₀ : f G₀ = (n : ℝ) / 4 - 1 / 2 := by
    dsimp [f]
    rw [hdec]
    exact adjSpectralRadius_sub_averageDegree_cliquePlusIsolates_even hn hn2
  refine le_antisymm ?_ (hfG₀ ▸ le_csSup hfin.bddAbove ⟨G₀, Set.mem_univ _, rfl⟩)
  refine csSup_le ⟨f G₀, G₀, Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨G, -, rfl⟩
  simpa [f, Fintype.card_fin] using
    @adjSpectralRadius_sub_averageDegree_le_even (Fin n) _ G (Classical.decRel G.Adj)
      (by simpa [Fintype.card_fin] using hn) (by simpa [Fintype.card_fin] using hn2)

end SpectralIrregularity

end Papers.arxiv_2503_12909
