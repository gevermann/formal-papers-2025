module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Spectral
   characterizations of local structures of graphs and hypergraphs", arXiv:2512.00896 (v1),
   https://arxiv.org/abs/2512.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00896.Defs
public import PaperLib.LinearAlgebra.NonnegativeTensor.CollatzWielandt
public import PaperLib.Combinatorics.Hypergraph.MatchingLagrangian

import PaperLib.Combinatorics.Hypergraph.LinearTuran

/-!
# Local Structures and Spectral Radius of Hypergraphs (`arXiv:2512.00896v1`, Section 3)

Lean 4 formalization of Section 3 of Jiang Zhou and Changjiang Bu, *Spectral characterizations of
local structures of graphs and hypergraphs* (`arXiv:2512.00896v1`):

- **Theorem 3.1 (`thm_3_1`)**: Lower bound on the link spectral radius $\rho(H(u))$ in terms of
  $(r - 1)\beta(H)$, together with the Cooper–Dutle edge-intersection lower bound and existence
  of $p = \lceil (r - 1)\beta(H) \rceil$ hyperedges sharing at least two vertices (including $u$).
- **Theorem 3.2 (`thm_3_2_repaired`, `thm_3_2_repaired_part1`–`3`)**: Cone embedding
  $K_1 \ast F \hookrightarrow H$ from $\beta(H)$, edge count, or $\Delta(H^{(2)})$ using
  $\mathrm{spex}_{\mathcal{H}}(\max_i |N(i)|, F)$, under the explicit closure hypothesis
  `IsClosedUnderIsolatedVertex r ℋ` (Case 1 repair for monotonicity of `spexFamily`).
- **Corollary 3.3 (`cor_3_3`)**: Sufficient spectral-ratio threshold for $K_1 \ast K_{r+1}^+$
  when pairwise edge intersections have size at most $2$.
- **Theorem 3.4 (`thm_3_4`, `thm_3_4_part1`–`3`)**: Link Lagrangian bound
  $\rho(H) \le \rho(H^{(2)})^{r-1}\lambda(H(u))$ and cone embedding criteria via the Lagrangian
  density $\pi_\lambda(F)$.
- **Example 3.5 (`example_3_5`)**: Threshold for $K_1 \ast M_t^3$ in $4$-uniform hypergraphs via
  the Jiang–Peng–Wu matching Lagrangian density theorem.

## Main declarations

- `Papers.arxiv_2512_00896.thm_3_1`
- `Papers.arxiv_2512_00896.thm_3_2_repaired_part1`, `thm_3_2_repaired_part2`,
  `thm_3_2_repaired_part3`, `thm_3_2_repaired`
- `Papers.arxiv_2512_00896.cor_3_3`
- `Papers.arxiv_2512_00896.thm_3_4`, `thm_3_4_part1`, `thm_3_4_part2`, `thm_3_4_part3`
- `Papers.arxiv_2512_00896.example_3_5`
-/

public section

open scoped Finset

namespace Papers.arxiv_2512_00896

private lemma nonempty_of_edges_nonempty {r : ℕ} {V : Type*} (hr : 1 ≤ r)
    {H : TauCeti.UniformHypergraph r V} (hne : H.edges.Nonempty) : Nonempty V := by
  rcases hne with ⟨e, he⟩
  have hpos : 0 < #e := by rw [H.edge_card e he]; omega
  obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
  exact ⟨v⟩

private lemma primalGraph_toUniformHypergraph_spectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.toUniformHypergraph.toHypergraph.adjTensor 2).spectralRadius = G.adjSpectralRadius := by
  rw [← Hypergraph.spectralRadius_def]
  let _ : DecidableRel G.toUniformHypergraph.toHypergraph.primalGraph.Adj := Classical.decRel _
  rw [Hypergraph.spectralRadius_two_eq_primalGraph G.toUniformHypergraph.isUniform_toHypergraph]
  have hiso : G.toUniformHypergraph.toHypergraph.primalGraph ≃g G :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply]
        rw [Hypergraph.primalGraph_adj]
        dsimp [Hypergraph.Adj]
        constructor
        · intro hab
          refine ⟨G.ne_of_adj hab, ({a, b} : Finset V), ?_,
            Finset.mem_insert_self a {b},
            Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
          exact TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
            (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab)
        · rintro ⟨hne, s, hs, ha, hb⟩
          rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at hs
          rcases hs with ⟨e, he, rfl⟩
          rw [SimpleGraph.mem_toUniformHypergraph_edges] at he
          exact he.isClique ha hb hne }
  exact SimpleGraph.Iso.adjSpectralRadius_eq hiso

private lemma contract_toUniformHypergraph_adjTensor_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    Hypermatrix.contract (G.toUniformHypergraph.toHypergraph.adjTensor 2) x i =
      ∑ j ∈ G.neighborFinset i, x j := by
  rw [Hypermatrix.contract_apply_succ, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
  have hterm : ∀ j : V,
      G.toUniformHypergraph.toHypergraph.adjTensor 2
          (Fin.cons i ((Equiv.funUnique (Fin 1) V).symm j)) *
        ∏ k : Fin 1, x (((Equiv.funUnique (Fin 1) V).symm j) k) =
      if G.Adj i j then x j else 0 := fun j ↦ by
    have hrange :
        Set.range (Fin.cons i ((Equiv.funUnique (Fin 1) V).symm j) : Fin 2 → V) =
          (({i, j} : Finset V) : Set V) := by
      ext v
      simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl⟩
        fin_cases y <;> simp [Equiv.funUnique_symm_apply]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, by simp [Equiv.funUnique_symm_apply]⟩
    rw [Hypergraph.adjTensor_apply, hrange,
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
      SimpleGraph.insert_mem_toUniformHypergraph_edges]
    have hprod : ∏ k : Fin 1, x (((Equiv.funUnique (Fin 1) V).symm j) k) = x j := by
      simp [Equiv.funUnique_symm_apply]
    rw [hprod]
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

private lemma contract_adjTensor_eq_lagrangianEval_link {r : ℕ} (hr : 2 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (x : V → ℝ) (i : V) :
    Hypermatrix.contract (H.toHypergraph.adjTensor r) x i =
      (linkHypergraph H i).lagrangianEval (fun v ↦ x v.1) := by
  rw [H.toHypergraph.contract_adjTensor_apply (by omega) H.isUniform_toHypergraph x i,
    TauCeti.UniformHypergraph.lagrangianEval_def]
  refine Finset.sum_bij
    (fun e _ ↦ (e.erase i).subtype (· ∈ H.primalGraph.neighborFinset i)) ?_ ?_ ?_ ?_
  · intro e he
    rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at he
    rw [linkHypergraph_edges_def]
    exact Finset.mem_image_of_mem _ (TauCeti.UniformHypergraph.mem_incEdges_iff.mpr he)
  · intro e₁ he₁ e₂ he₂ heq
    rw [Hypergraph.mem_incEdgeFinset,
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at he₁ he₂
    have herase : e₁.erase i = e₂.erase i := by
      ext v
      by_cases hv : v ∈ H.primalGraph.neighborFinset i
      · have hmem := congrArg
          (fun s ↦ (⟨v, hv⟩ : ↥(H.primalGraph.neighborFinset i)) ∈ s) heq
        simpa [Finset.mem_subtype] using hmem
      · constructor <;> intro hve
        · exfalso; apply hv
          exact (SimpleGraph.mem_neighborFinset H.primalGraph i v).mpr
            (TauCeti.UniformHypergraph.primalGraph_adj.mpr
              ⟨(Finset.mem_erase.mp hve).1.symm, e₁, he₁.1, he₁.2,
                (Finset.mem_erase.mp hve).2⟩)
        · exfalso; apply hv
          exact (SimpleGraph.mem_neighborFinset H.primalGraph i v).mpr
            (TauCeti.UniformHypergraph.primalGraph_adj.mpr
              ⟨(Finset.mem_erase.mp hve).1.symm, e₂, he₂.1, he₂.2,
                (Finset.mem_erase.mp hve).2⟩)
    rw [← Finset.insert_erase he₁.2, ← Finset.insert_erase he₂.2, herase]
  · intro f hf
    rw [linkHypergraph_edges_def, Finset.mem_image] at hf
    rcases hf with ⟨e, he, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff] at he
    exact ⟨e, Hypergraph.mem_incEdgeFinset.mpr
      ⟨TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he.1, he.2⟩, rfl⟩
  · intro e he
    rw [Hypergraph.mem_incEdgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at he
    refine (Finset.prod_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by convert Finset.mem_subtype.mp hv)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hv' : v ∈ e.erase i := by convert hv
    have hadj : H.primalGraph.Adj i v :=
      TauCeti.UniformHypergraph.primalGraph_adj.mpr
        ⟨(Finset.mem_erase.mp hv').1.symm, e, he.1, he.2, (Finset.mem_erase.mp hv').2⟩
    exact ⟨⟨v, (SimpleGraph.mem_neighborFinset H.primalGraph i v).mpr hadj⟩,
      Finset.mem_subtype.mpr hv', rfl⟩

private lemma eval_linkHypergraph_eq_mul_lagrangianEval {r : ℕ} (hr : 2 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V) (i : V)
    (y : ↥(H.primalGraph.neighborFinset i) → ℝ) :
    Hypermatrix.eval ((linkHypergraph H i).toHypergraph.adjTensor (r - 1)) y =
      ((r - 1 : ℕ) : ℝ) * (linkHypergraph H i).lagrangianEval y := by
  let L := linkHypergraph H i
  rw [L.toHypergraph.eval_adjTensor (by omega) L.isUniform_toHypergraph y,
    TauCeti.UniformHypergraph.lagrangianEval_def]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f
  rw [Hypergraph.mem_edgeFinset, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]

private lemma exists_degree_eq_maxDegree {V : Type*} [Finite V] [Nonempty V]
    (L : Hypergraph V) (hV : L.vertexSet = Set.univ) : ∃ v : V, L.degree v = L.maxDegree := by
  have _ := Fintype.ofFinite V
  obtain ⟨v, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) L.degree
    Finset.univ_nonempty
  refine ⟨v, le_antisymm (L.degree_le_maxDegree (Set.toFinite _) (hV ▸ Set.mem_univ v)) ?_⟩
  rw [Hypergraph.maxDegree_def]
  refine csSup_le (Set.Nonempty.image L.degree (hV ▸ Set.univ_nonempty)) ?_
  rintro _ ⟨w, _, rfl⟩
  exact hmax w (Finset.mem_univ w)

private lemma thm_3_1_aux {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hne : H.edges.Nonempty) :
    ∃ u : V,
      (r - 1 : ℝ) * spectralRadiusRatio H ≤
        (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) ∧
      Nat.ceil (((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (#H.edges : ℝ)) /
          ((Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius)) ≤
        Nat.ceil ((r - 1 : ℝ) * spectralRadiusRatio H) ∧
      ∃ (S : Finset (Finset V)) (hS : S.Nonempty),
        S ⊆ H.edges ∧ #S = Nat.ceil ((r - 1 : ℝ) * spectralRadiusRatio H) ∧
        u ∈ S.inf' hS id ∧ 2 ≤ #(S.inf' hS id) := by
  have _ : Nonempty V := nonempty_of_edges_nonempty (by omega) hne
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hr1_pos : (0 : ℝ) < (r - 1 : ℝ) := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrho2_pos : 0 < H.primalGraph.adjSpectralRadius :=
    primalGraph_adjSpectralRadius_pos_of_edges_nonempty (by omega) hne
  have hcd := Hypergraph.mul_size_div_card_le_spectralRadius (by omega : 2 ≤ r)
    H.isUniform_toHypergraph
  rw [TauCeti.UniformHypergraph.toHypergraph_size] at hcd
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hrho_pos : 0 < H.toHypergraph.spectralRadius r :=
    lt_of_lt_of_le (by positivity) hcd
  have hbeta_pos : 0 < spectralRadiusRatio H := by
    rw [spectralRadiusRatio_eq_div]
    exact div_pos hrho_pos hrho2_pos
  let x := Hypermatrix.principalEigenvector (by omega : 2 ≤ r) (H.toHypergraph.adjTensor r)
  have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r V :=
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg (by omega : 2 ≤ r)
      (H.toHypergraph.adjTensor r)
  have hx_ne : x ≠ 0 :=
    Hypermatrix.principalEigenvector_ne_zero (by omega : 2 ≤ r) (H.toHypergraph.adjTensor r)
  have heig : (H.toHypergraph.adjTensor r).IsEigenvector (H.toHypergraph.spectralRadius r) x := by
    rw [H.toHypergraph.spectralRadius_def]
    exact Hypermatrix.isEigenvector_principalEigenvector (by omega : 2 ≤ r)
      (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r)
  have hpoint : ∀ i : V,
      ((r - 1 : ℕ) : ℝ) * (H.toHypergraph.spectralRadius r * x i ^ (r - 1)) ≤
        (linkHypergraph H i).toHypergraph.spectralRadius (r - 1) *
          ∑ j ∈ H.primalGraph.neighborFinset i, x j ^ (r - 1) := fun i ↦ by
    let L := linkHypergraph H i
    let y : ↥(H.primalGraph.neighborFinset i) → ℝ := fun v ↦ x v.1
    have heq_eig :
        Hypermatrix.contract (H.toHypergraph.adjTensor r) x i =
          H.toHypergraph.spectralRadius r * x i ^ (r - 1) := by
      simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using congrFun heig.2 i
    have heval :
        ((r - 1 : ℕ) : ℝ) * (H.toHypergraph.spectralRadius r * x i ^ (r - 1)) =
          Hypermatrix.eval (L.toHypergraph.adjTensor (r - 1)) y := by
      rw [← heq_eig, contract_adjTensor_eq_lagrangianEval_link (by omega) H x i,
        eval_linkHypergraph_eq_mul_lagrangianEval (by omega) H i y]
    rw [heval]
    have hsum_eq :
        (∑ v : ↥(H.primalGraph.neighborFinset i), y v ^ (r - 1)) =
          ∑ j ∈ H.primalGraph.neighborFinset i, x j ^ (r - 1) :=
      Finset.sum_coe_sort (H.primalGraph.neighborFinset i) fun j ↦ x j ^ (r - 1)
    rcases isEmpty_or_nonempty ↥(H.primalGraph.neighborFinset i) with hEmp | hNE
    · have hLemp : L.edges = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        have hpos : 0 < #f := by rw [L.edge_card f hf]; omega
        obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
        exact hEmp.false v
      rw [eval_linkHypergraph_eq_mul_lagrangianEval (by omega) H i y,
        TauCeti.UniformHypergraph.lagrangianEval_eq_zero_of_edges_empty hLemp, mul_zero,
        ← hsum_eq, Fintype.sum_empty, mul_zero]
    · have hbound := Hypermatrix.eval_le_spectralRadius_mul_sum_pow (by omega : 2 ≤ r - 1)
        (L.toHypergraph.isSymmetric_adjTensor (r - 1))
        (L.toHypergraph.isNonneg_adjTensor (r - 1)) (fun v ↦ hx_sph.1 v.1)
      rw [← L.toHypergraph.spectralRadius_def, hsum_eq] at hbound
      exact hbound
  let z : V → ℝ := fun j ↦ x j ^ (r - 1)
  have hz_nn : z ∈ Hypermatrix.nonnegOrthant V := fun j ↦ pow_nonneg (hx_sph.1 j) (r - 1)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    apply hx_ne
    funext j
    have hpow : x j ^ (r - 1) = 0 := congrFun h0 j
    exact eq_zero_of_pow_eq_zero hpow
  let A2 := H.primalGraph.toUniformHypergraph.toHypergraph.adjTensor 2
  have hA2_nn : A2.IsNonneg := H.primalGraph.toUniformHypergraph.toHypergraph.isNonneg_adjTensor 2
  obtain ⟨u, hzu_pos, hcontract_u⟩ :=
    Hypermatrix.exists_contract_le_spectralRadius_mul_pow (by decide : 2 ≤ 2) hA2_nn hz_nn hz_ne
  rw [primalGraph_toUniformHypergraph_spectralRadius,
    contract_toUniformHypergraph_adjTensor_two, pow_one] at hcontract_u
  have hpoint_u := hpoint u
  have hLu_nn : 0 ≤ (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) :=
    (linkHypergraph H u).toHypergraph.spectralRadius_nonneg (r - 1)
  have hcomb :
      ((r - 1 : ℕ) : ℝ) * H.toHypergraph.spectralRadius r * z u ≤
        (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) *
          H.primalGraph.adjSpectralRadius * z u := by
    calc ((r - 1 : ℕ) : ℝ) * H.toHypergraph.spectralRadius r * z u
        = ((r - 1 : ℕ) : ℝ) * (H.toHypergraph.spectralRadius r * x u ^ (r - 1)) := by ring
      _ ≤ (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) *
            ∑ j ∈ H.primalGraph.neighborFinset u, z j := hpoint_u
      _ ≤ (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) *
            (H.primalGraph.adjSpectralRadius * z u) :=
          mul_le_mul_of_nonneg_left hcontract_u hLu_nn
      _ = (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) *
            H.primalGraph.adjSpectralRadius * z u := by ring
  have hcleared :
      ((r - 1 : ℕ) : ℝ) * H.toHypergraph.spectralRadius r ≤
        (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) *
          H.primalGraph.adjSpectralRadius :=
    le_of_mul_le_mul_right hcomb hzu_pos
  have hspec_bound :
      (r - 1 : ℝ) * spectralRadiusRatio H ≤
        (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) := by
    rw [spectralRadiusRatio_eq_div, ← hr1, ← mul_div_assoc]
    exact (div_le_iff₀ hrho2_pos).mpr hcleared
  have hceil_le :
      Nat.ceil (((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (#H.edges : ℝ)) /
          ((Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius)) ≤
        Nat.ceil ((r - 1 : ℝ) * spectralRadiusRatio H) := by
    refine Nat.ceil_mono ?_
    rw [spectralRadiusRatio_eq_div, ← hr1]
    have hmul := mul_le_mul_of_nonneg_left hcd
      (div_nonneg (Nat.cast_nonneg (r - 1)) hrho2_pos.le)
    calc ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (#H.edges : ℝ)) /
            ((Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius)
        = (((r - 1 : ℕ) : ℝ) / H.primalGraph.adjSpectralRadius) *
            ((r : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ)) := by ring
      _ ≤ (((r - 1 : ℕ) : ℝ) / H.primalGraph.adjSpectralRadius) *
            H.toHypergraph.spectralRadius r := hmul
      _ = ((r - 1 : ℕ) : ℝ) * (H.toHypergraph.spectralRadius r / H.primalGraph.adjSpectralRadius) :=
          by ring
  have hLu_pos : 0 < (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) :=
    lt_of_lt_of_le (mul_pos hr1_pos hbeta_pos) hspec_bound
  have hNu_ne : Nonempty ↥(H.primalGraph.neighborFinset u) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hLemp : (linkHypergraph H u).edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hpos : 0 < #f := by rw [(linkHypergraph H u).edge_card f hf]; omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
      exact hemp.false v
    rw [(linkHypergraph H u).spectralRadius_eq_zero_of_edges_empty (by omega) hLemp] at hLu_pos
    exact lt_irrefl 0 hLu_pos
  let L := linkHypergraph H u
  have hmaxdeg := Hypergraph.spectralRadius_le_maxDegree (by omega : 2 ≤ r - 1)
    L.isUniform_toHypergraph
  obtain ⟨v, hv_deg⟩ := exists_degree_eq_maxDegree L.toHypergraph L.toHypergraph_vertexSet
  have hv_card : L.toHypergraph.degree v = #(L.edges.filter (v ∈ ·)) :=
    L.toHypergraph_degree_eq_card_filter v
  let p := Nat.ceil ((r - 1 : ℝ) * spectralRadiusRatio H)
  have hp_pos : 1 ≤ p := Nat.ceil_pos.mpr (mul_pos hr1_pos hbeta_pos)
  have hp_le_real : (r - 1 : ℝ) * spectralRadiusRatio H ≤ (#(L.edges.filter (v ∈ ·)) : ℝ) := by
    calc (r - 1 : ℝ) * spectralRadiusRatio H
        ≤ L.toHypergraph.spectralRadius (r - 1) := hspec_bound
      _ ≤ (L.toHypergraph.maxDegree : ℝ) := hmaxdeg
      _ = (#(L.edges.filter (v ∈ ·)) : ℝ) := by exact_mod_cast (hv_deg.symm.trans hv_card)
  have hp_le : p ≤ #(L.edges.filter (v ∈ ·)) := Nat.ceil_le.mpr hp_le_real
  let TH : Finset (Finset V) := H.edges.filter fun e ↦ u ∈ e ∧ v.1 ∈ e
  have hTH_card : #(L.edges.filter (v ∈ ·)) ≤ #TH := by
    refine Finset.card_le_card_of_injOn
      (fun f ↦ insert u (f.map ⟨Subtype.val, Subtype.val_injective⟩)) ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      rcases mem_linkHypergraph_edges_iff.mp hf.1 with ⟨e, he, hu, hmap⟩
      have hv_map : v.1 ∈ f.map ⟨Subtype.val, Subtype.val_injective⟩ :=
        Finset.mem_map.mpr ⟨v, hf.2, rfl⟩
      rw [hmap] at hv_map
      have he_eq : insert u (f.map ⟨Subtype.val, Subtype.val_injective⟩) = e := by
        rw [hmap, Finset.insert_erase hu]
      dsimp only
      rw [Finset.mem_coe, he_eq, Finset.mem_filter]
      exact ⟨he, hu, (Finset.mem_erase.mp hv_map).2⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
      rcases mem_linkHypergraph_edges_iff.mp hf₁.1 with ⟨_, _, hu₁, hmap₁⟩
      rcases mem_linkHypergraph_edges_iff.mp hf₂.1 with ⟨_, _, hu₂, hmap₂⟩
      have hu_not₁ : u ∉ f₁.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [hmap₁]; exact Finset.notMem_erase u _
      have hu_not₂ : u ∉ f₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [hmap₂]; exact Finset.notMem_erase u _
      have hmap_eq : f₁.map ⟨Subtype.val, Subtype.val_injective⟩ =
          f₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        have := congrArg (fun s ↦ Finset.erase s u) heq
        simpa [Finset.erase_insert hu_not₁, Finset.erase_insert hu_not₂] using this
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hmap_eq
  obtain ⟨S, hSTH, hScard⟩ := Finset.exists_subset_card_eq (hp_le.trans hTH_card)
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_sub : S ⊆ H.edges := hSTH.trans (Finset.filter_subset _ _)
  have hu_inf : u ∈ S.inf' hS id := by
    rw [Finset.mem_inf']
    intro e he
    exact (Finset.mem_filter.mp (hSTH he)).2.1
  have hv_inf : v.1 ∈ S.inf' hS id := by
    rw [Finset.mem_inf']
    intro e he
    exact (Finset.mem_filter.mp (hSTH he)).2.2
  have huv_ne : u ≠ v.1 :=
    H.primalGraph.ne_of_adj ((SimpleGraph.mem_neighborFinset H.primalGraph u v.1).mp v.2)
  have hpair_sub : ({u, v.1} : Finset V) ⊆ S.inf' hS id := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hu_inf
    · rw [Finset.mem_singleton.mp hw]; exact hv_inf
  have hinf_card : 2 ≤ #(S.inf' hS id) := by
    calc 2 = #({u, v.1} : Finset V) := (Finset.card_pair huv_ne).symm
      _ ≤ #(S.inf' hS id) := Finset.card_le_card hpair_sub
  exact ⟨u, hspec_bound, hceil_le, S, hS, hS_sub, hScard, hu_inf, hinf_card⟩

/-- **Theorem 3.1** (Zhou–Bu, Section 3): for every `r`-uniform hypergraph `H` (`r ≥ 3`) with
at least one edge, there exists a vertex `u` such that
`(r - 1) * β(H) ≤ ρ(H(u))`, `⌈r(r - 1)|E(H)| / (|V| ρ(H^(2)))⌉ ≤ ⌈(r - 1)β(H)⌉`, and `H` has
`⌈(r - 1)β(H)⌉` distinct edges whose common intersection contains `u` and has size at least `2`. -/
theorem thm_3_1 {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj] :
    ∃ u : V,
      (r - 1 : ℝ) * spectralRadiusRatio H ≤
        (linkHypergraph H u).toHypergraph.spectralRadius (r - 1) ∧
      Nat.ceil (((r : ℝ) * ((r - 1 : ℕ) : ℝ) * (#H.edges : ℝ)) /
          ((Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius)) ≤
        Nat.ceil ((r - 1 : ℝ) * spectralRadiusRatio H) ∧
      ∃ (S : Finset (Finset V)) (hS : S.Nonempty),
        S ⊆ H.edges ∧ #S = Nat.ceil ((r - 1 : ℝ) * spectralRadiusRatio H) ∧
        u ∈ S.inf' hS id ∧ 2 ≤ #(S.inf' hS id) := by
  obtain ⟨u, h1, h2, S, hS, hsub, hcard, hu, hinf⟩ := thm_3_1_aux hr H hne
  refine ⟨u, h1, ?_, S, hS, hsub, hcard, hu, hinf⟩
  rwa [@SimpleGraph.adjSpectralRadius_congr V _ H.primalGraph _ H.instDecidableRelPrimalGraphAdj]

/-- **Theorem 3.2 (part 1, repaired Case 1)** (Zhou–Bu, Section 3): under the explicit closure
assumption `IsClosedUnderIsolatedVertex r ℋ`, if
`r⁻¹ * spexFamily r ℋ (max_{i} |N(i)|) F < β(H)`, then `K₁ * F` embeds into `H`. -/
theorem thm_3_2_repaired_part1 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj]
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m)))
    (hclosed : IsClosedUnderIsolatedVertex r ℋ)
    (hlink : ∀ i : V,
      ⟨Fintype.card _, (linkHypergraph H i).mapEquiv (Fintype.equivFin _)⟩ ∈ ℋ)
    {W : Type*} [DecidableEq W] (F : TauCeti.UniformHypergraph r W)
    (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    (h : (r : ℝ)⁻¹ *
        spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
      spectralRadiusRatio H) :
    (coneHypergraph F).Embeds H := by
  obtain ⟨u, hu_spec, _⟩ := thm_3_1 (by omega : 3 ≤ r + 1) H hne
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
  have hu_spec' :
      (r : ℝ) * spectralRadiusRatio H ≤ (linkHypergraph H u).toHypergraph.spectralRadius r := by
    rw [hcast] at hu_spec
    exact hu_spec
  have hmul :
      spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        (r : ℝ) * spectralRadiusRatio H := by
    have h1 := mul_lt_mul_of_pos_left h hr_pos
    simpa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne'] using h1
  have hu_lt :
      spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        (linkHypergraph H u).toHypergraph.spectralRadius r :=
    hmul.trans_le hu_spec'
  refine coneHypergraph_embeds_of_embeds_linkHypergraph
    (embeds_of_spexFamily_lt hr (hlink u) ?_)
  refine lt_of_le_of_lt
    (spexFamily_mono_of_isClosedUnderIsolatedVertex hr hclosed hF ?_) hu_lt
  rw [Fintype.card_coe]
  refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ u))
  congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]

/-- **Theorem 3.2 (part 2, repaired Case 1)** (Zhou–Bu, Section 3): sufficient condition in terms
of `|E(H)|`, `|V|`, `ρ(H^(2))`, and `spexFamily`. -/
theorem thm_3_2_repaired_part2 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj]
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m)))
    (hclosed : IsClosedUnderIsolatedVertex r ℋ)
    (hlink : ∀ i : V,
      ⟨Fintype.card _, (linkHypergraph H i).mapEquiv (Fintype.equivFin _)⟩ ∈ ℋ)
    {W : Type*} [DecidableEq W] (F : TauCeti.UniformHypergraph r W)
    (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    (h : (r : ℝ)⁻¹ * (Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius *
        spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
      ((r + 1 : ℕ) : ℝ) * (#H.edges : ℝ)) :
    (coneHypergraph F).Embeds H := by
  have _ : Nonempty V := nonempty_of_edges_nonempty (by omega) hne
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrho2_pos : 0 < H.primalGraph.adjSpectralRadius :=
    primalGraph_adjSpectralRadius_pos_of_edges_nonempty (by omega) hne
  have hcd := Hypergraph.mul_size_div_card_le_spectralRadius (by omega : 2 ≤ r + 1)
    H.isUniform_toHypergraph
  rw [TauCeti.UniformHypergraph.toHypergraph_size] at hcd
  have hdenom_pos : 0 < (Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius :=
    mul_pos hcard_pos hrho2_pos
  have h1 :
      (r : ℝ)⁻¹ *
          spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        spectralRadiusRatio H := by
    rw [spectralRadiusRatio_eq_div]
    have hlt :
        (r : ℝ)⁻¹ *
            spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
          (((r + 1 : ℕ) : ℝ) * (#H.edges : ℝ)) /
            ((Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius) := by
      rw [lt_div_iff₀ hdenom_pos]
      linarith [h]
    have hle :
        (((r + 1 : ℕ) : ℝ) * (#H.edges : ℝ)) /
            ((Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius) ≤
          H.toHypergraph.spectralRadius (r + 1) / H.primalGraph.adjSpectralRadius := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hcd hrho2_pos.le
    exact hlt.trans_le hle
  exact thm_3_2_repaired_part1 hr H hne ℋ hclosed hlink F hF h1

/-- **Theorem 3.2 (part 3, repaired Case 1)** (Zhou–Bu, Section 3): sufficient condition in terms
of `Δ(H^(2))`, `ρ(H)`, and `spexFamily`. -/
theorem thm_3_2_repaired_part3 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj]
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m)))
    (hclosed : IsClosedUnderIsolatedVertex r ℋ)
    (hlink : ∀ i : V,
      ⟨Fintype.card _, (linkHypergraph H i).mapEquiv (Fintype.equivFin _)⟩ ∈ ℋ)
    {W : Type*} [DecidableEq W] (F : TauCeti.UniformHypergraph r W)
    (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    (h : (r : ℝ)⁻¹ * (H.primalGraph.maxDegree : ℝ) *
        spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
      H.toHypergraph.spectralRadius (r + 1)) :
    (coneHypergraph F).Embeds H := by
  have hrho2_pos : 0 < H.primalGraph.adjSpectralRadius :=
    primalGraph_adjSpectralRadius_pos_of_edges_nonempty (by omega) hne
  have hrho2_le : H.primalGraph.adjSpectralRadius ≤ (H.primalGraph.maxDegree : ℝ) :=
    H.primalGraph.adjSpectralRadius_le_maxDegree
  have hspex_nn :
      0 ≤ spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F :=
    spexFamily_nonneg r ℋ _ F
  have hr_inv_nn : (0 : ℝ) ≤ (r : ℝ)⁻¹ := by positivity
  have h1 :
      (r : ℝ)⁻¹ *
          spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        spectralRadiusRatio H := by
    rw [spectralRadiusRatio_eq_div, lt_div_iff₀ hrho2_pos]
    calc (r : ℝ)⁻¹ *
          spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F *
            H.primalGraph.adjSpectralRadius
        = (r : ℝ)⁻¹ * H.primalGraph.adjSpectralRadius *
            spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F := by
          ring
      _ ≤ (r : ℝ)⁻¹ * (H.primalGraph.maxDegree : ℝ) *
            spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrho2_le hr_inv_nn) hspex_nn
      _ < H.toHypergraph.spectralRadius (r + 1) := h
  exact thm_3_2_repaired_part1 hr H hne ℋ hclosed hlink F hF h1

/-- **Theorem 3.2 (combined, repaired Case 1)** (Zhou–Bu, Section 3): if any one of parts
(1), (2), or (3) holds under `IsClosedUnderIsolatedVertex r ℋ`, then `K₁ * F` embeds into `H`. -/
theorem thm_3_2_repaired {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj]
    (ℋ : Set (Σ m : ℕ, TauCeti.UniformHypergraph r (Fin m)))
    (hclosed : IsClosedUnderIsolatedVertex r ℋ)
    (hlink : ∀ i : V,
      ⟨Fintype.card _, (linkHypergraph H i).mapEquiv (Fintype.equivFin _)⟩ ∈ ℋ)
    {W : Type*} [DecidableEq W] (F : TauCeti.UniformHypergraph r W)
    (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    (h :
      (r : ℝ)⁻¹ *
          spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        spectralRadiusRatio H ∨
      (r : ℝ)⁻¹ * (Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius *
          spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        ((r + 1 : ℕ) : ℝ) * (#H.edges : ℝ) ∨
      (r : ℝ)⁻¹ * (H.primalGraph.maxDegree : ℝ) *
          spexFamily r ℋ (Finset.univ.sup fun i : V ↦ #(H.primalGraph.neighborFinset i)) F <
        H.toHypergraph.spectralRadius (r + 1)) :
    (coneHypergraph F).Embeds H := by
  rcases h with h1 | h2 | h3
  · exact thm_3_2_repaired_part1 hr H hne ℋ hclosed hlink F hF h1
  · exact thm_3_2_repaired_part2 hr H hne ℋ hclosed hlink F hF h2
  · exact thm_3_2_repaired_part3 hr H hne ℋ hclosed hlink F hF h3

private lemma isLinear_addIsolatedVertex {r : ℕ} {V : Type*} {G : TauCeti.UniformHypergraph r V}
    (hG : G.IsLinear) : (addIsolatedVertex G).IsLinear := by
  classical
  rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
  intro f₁ hf₁ f₂ hf₂ hfne
  rcases mem_addIsolatedVertex_edges_iff.mp hf₁ with ⟨e₁, he₁, rfl⟩
  rcases mem_addIsolatedVertex_edges_iff.mp hf₂ with ⟨e₂, he₂, rfl⟩
  have hene : e₁ ≠ e₂ := fun heq ↦ hfne (by rw [heq])
  have hinter :
      (e₁.map Function.Embedding.some) ∩ (e₂.map Function.Embedding.some) =
        (e₁ ∩ e₂).map Function.Embedding.some := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.some_apply]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      obtain rfl : a = b := (Option.some.inj hab).symm
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  rw [hinter, Finset.card_map]
  exact hG.card_inter_le_one he₁ he₂ hene

private lemma expansion_top_no_isolated {r : ℕ} (hr : 2 ≤ r) :
    ∀ w : Fin (r + 1) ⊕ (⊤ : SimpleGraph (Fin (r + 1))).edgeSet × Fin (r - 2),
      ∃ e ∈ (TauCeti.UniformHypergraph.expansionHypergraph
        (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).edges, w ∈ e := by
  intro w
  let K := (⊤ : SimpleGraph (Fin (r + 1)))
  cases w with
  | inl a =>
    have hb : ∃ b : Fin (r + 1), a ≠ b := by
      by_cases ha : a = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        subst ha
        simp [Fin.ext_iff]
      · exact ⟨⟨0, by omega⟩, ha⟩
    rcases hb with ⟨b, hab⟩
    let e : K.edgeSet := ⟨s(a, b), K.mem_edgeSet.mpr hab⟩
    refine ⟨_, TauCeti.UniformHypergraph.mem_edges_expansionHypergraph_iff.mpr ⟨e, rfl⟩, ?_⟩
    exact Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨a, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b), rfl⟩)
  | inr p =>
    refine ⟨_, TauCeti.UniformHypergraph.mem_edges_expansionHypergraph_iff.mpr ⟨p.1, rfl⟩, ?_⟩
    exact Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨p.2, Finset.mem_univ p.2, rfl⟩)

private lemma exists_padded_linear.{u} {r : ℕ} (hr : 2 ≤ r) {W : Type*}
    {F : TauCeti.UniformHypergraph r W} (hF : ∀ w : W, ∃ e ∈ F.edges, w ∈ e)
    (k : ℕ) {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]
    (G : TauCeti.UniformHypergraph r V₀) (hlin : G.IsLinear) (hfree : ¬ F.Embeds G) :
    ∃ (V' : Type u) (_ : Fintype V') (_ : DecidableEq V') (G' : TauCeti.UniformHypergraph r V'),
      Fintype.card V' = Fintype.card V₀ + k ∧ G'.IsLinear ∧ ¬ F.Embeds G' ∧
      G'.toHypergraph.spectralRadius r = G.toHypergraph.spectralRadius r := by
  induction k with
  | zero => exact ⟨V₀, inferInstance, inferInstance, G, rfl, hlin, hfree, rfl⟩
  | succ k ih =>
    obtain ⟨V₁, _, _, G₁, hcard₁, hlin₁, hfree₁, hrad₁⟩ := ih
    refine ⟨Option V₁, inferInstance, inferInstance, addIsolatedVertex G₁, ?_,
      isLinear_addIsolatedVertex hlin₁,
      not_embeds_addIsolatedVertex_of_no_isolated hF hfree₁, ?_⟩
    · rw [Fintype.card_option, hcard₁, Nat.add_assoc]
    · rw [addIsolatedVertex_spectralRadius_eq G₁ hr, hrad₁]

private lemma cor_3_3_aux {r : ℕ} (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (H : TauCeti.UniformHypergraph (r + 1) V),
      (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 2) →
      N ≤ Finset.univ.sup (fun u : V ↦ #(H.primalGraph.neighborFinset u)) →
      (r : ℝ)⁻¹ ^ 2 *
          ((Finset.univ.sup (fun u : V ↦ #(H.primalGraph.neighborFinset u)) : ℕ) : ℝ) <
        spectralRadiusRatio H →
      (coneHypergraph
        (TauCeti.UniformHypergraph.expansionHypergraph (⊤ : SimpleGraph (Fin (r + 1))) r
          (by omega))).Embeds H := by
  obtain ⟨N, hN⟩ := Hypergraph.isLinear_expansion_top_free_spectralRadius_le r hr
  refine ⟨N, fun {V} _ _ H hinter hM hbeta ↦ ?_⟩
  let F := TauCeti.UniformHypergraph.expansionHypergraph (⊤ : SimpleGraph (Fin (r + 1))) r
    (by omega)
  let M := Finset.univ.sup fun u : V ↦ #(H.primalGraph.neighborFinset u)
  have hne : H.edges.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [spectralRadiusRatio_eq_zero_of_edges_empty H (by omega) hemp] at hbeta
    have hnn : (0 : ℝ) ≤ (r : ℝ)⁻¹ ^ 2 * (M : ℝ) := by positivity
    exact not_lt_of_ge hnn hbeta
  obtain ⟨u, hu_spec, _⟩ := thm_3_1_aux (by omega : 3 ≤ r + 1) H hne
  have hcast : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
  have hu_spec' :
      (r : ℝ) * spectralRadiusRatio H ≤ (linkHypergraph H u).toHypergraph.spectralRadius r := by
    rw [hcast] at hu_spec
    exact hu_spec
  have hcard_le : Fintype.card ↥(H.primalGraph.neighborFinset u) ≤ M := by
    rw [Fintype.card_coe]
    exact Finset.le_sup (f := fun v : V ↦ #(H.primalGraph.neighborFinset v)) (Finset.mem_univ u)
  have hembed : F.Embeds (linkHypergraph H u) := by
    by_contra hfree
    obtain ⟨V', _, _, G', hcard', hlin', hfree', hrad'⟩ :=
      exists_padded_linear hr (expansion_top_no_isolated hr)
        (M - Fintype.card ↥(H.primalGraph.neighborFinset u)) (linkHypergraph H u)
        (isLinear_linkHypergraph_of_inter_le_two hinter u) hfree
    have hN_le : N ≤ Fintype.card V' := by
      rw [hcard', Nat.add_sub_cancel' hcard_le]
      exact hM
    have hspec_le := hN hN_le G' hlin' hfree'
    rw [hrad', hcard', Nat.add_sub_cancel' hcard_le] at hspec_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (M : ℝ) / (r : ℝ) < (r : ℝ) * spectralRadiusRatio H := by
      have h1 := mul_lt_mul_of_pos_left hbeta hr_pos
      calc (M : ℝ) / (r : ℝ) = (r : ℝ) * ((r : ℝ)⁻¹ ^ 2 * (M : ℝ)) := by
              field_simp [hr_pos.ne']
        _ < (r : ℝ) * spectralRadiusRatio H := h1
    linarith [hmul, hu_spec', hspec_le]
  exact coneHypergraph_embeds_of_embeds_linkHypergraph hembed

/-- **Corollary 3.3** (Zhou–Bu, Section 3): for `r ≥ 2`, there exists `N` such that every
`(r + 1)`-uniform hypergraph `H` with `|e₁ ∩ e₂| ≤ 2` for distinct edges,
`max_{u} |N(u)| ≥ N`, and `β(H) > r⁻² max_{u} |N(u)|` contains `K₁ * K_{r+1}^+`. -/
theorem cor_3_3 {r : ℕ} (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (H : TauCeti.UniformHypergraph (r + 1) V) [DecidableRel H.primalGraph.Adj],
      (∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 2) →
      N ≤ Finset.univ.sup (fun u : V ↦ #(H.primalGraph.neighborFinset u)) →
      (r : ℝ)⁻¹ ^ 2 *
          ((Finset.univ.sup (fun u : V ↦ #(H.primalGraph.neighborFinset u)) : ℕ) : ℝ) <
        spectralRadiusRatio H →
      (coneHypergraph
        (TauCeti.UniformHypergraph.expansionHypergraph (⊤ : SimpleGraph (Fin (r + 1))) r
          (by omega))).Embeds H := by
  obtain ⟨N, hN⟩ := cor_3_3_aux hr
  refine ⟨N, fun {V} _ _ H d hinter hM hbeta ↦ hN H hinter ?_ ?_⟩
  · refine hM.trans_eq (Finset.sup_congr rfl fun u _ ↦ ?_)
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
  · refine lt_of_eq_of_lt ?_ hbeta
    exact congrArg (fun k : ℕ ↦ (r : ℝ)⁻¹ ^ 2 * (k : ℝ))
      (Finset.sup_congr rfl fun u _ ↦ by congr 1; ext x; simp [SimpleGraph.mem_neighborFinset])

private lemma thm_3_4_aux {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hne : H.edges.Nonempty) :
    ∃ u : V, H.toHypergraph.spectralRadius r ≤
      H.primalGraph.adjSpectralRadius ^ (r - 1) * (linkHypergraph H u).simplexLagrangian := by
  have _ : Nonempty V := nonempty_of_edges_nonempty (by omega) hne
  have hcd := Hypergraph.mul_size_div_card_le_spectralRadius (by omega : 2 ≤ r)
    H.isUniform_toHypergraph
  rw [TauCeti.UniformHypergraph.toHypergraph_size] at hcd
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hrho_pos : 0 < H.toHypergraph.spectralRadius r := lt_of_lt_of_le (by positivity) hcd
  let x := Hypermatrix.principalEigenvector (by omega : 2 ≤ r) (H.toHypergraph.adjTensor r)
  have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r V :=
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg (by omega : 2 ≤ r)
      (H.toHypergraph.adjTensor r)
  have hx_ne : x ≠ 0 :=
    Hypermatrix.principalEigenvector_ne_zero (by omega : 2 ≤ r) (H.toHypergraph.adjTensor r)
  have heig : (H.toHypergraph.adjTensor r).IsEigenvector (H.toHypergraph.spectralRadius r) x := by
    rw [H.toHypergraph.spectralRadius_def]
    exact Hypermatrix.isEigenvector_principalEigenvector (by omega : 2 ≤ r)
      (H.toHypergraph.isSymmetric_adjTensor r) (H.toHypergraph.isNonneg_adjTensor r)
  let A2 := H.primalGraph.toUniformHypergraph.toHypergraph.adjTensor 2
  have hA2_nn : A2.IsNonneg := H.primalGraph.toUniformHypergraph.toHypergraph.isNonneg_adjTensor 2
  obtain ⟨u, hxu_pos, hcontract_u⟩ :=
    Hypermatrix.exists_contract_le_spectralRadius_mul_pow (by decide : 2 ≤ 2) hA2_nn hx_sph.1 hx_ne
  rw [primalGraph_toUniformHypergraph_spectralRadius,
    contract_toUniformHypergraph_adjTensor_two, pow_one] at hcontract_u
  let L := linkHypergraph H u
  let y : ↥(H.primalGraph.neighborFinset u) → ℝ := fun v ↦ x v.1
  have heq_eig :
      Hypermatrix.contract (H.toHypergraph.adjTensor r) x u =
        H.toHypergraph.spectralRadius r * x u ^ (r - 1) := by
    simpa [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] using congrFun heig.2 u
  have heq_lag :
      H.toHypergraph.spectralRadius r * x u ^ (r - 1) = L.lagrangianEval y := by
    rw [← heq_eig, contract_adjTensor_eq_lagrangianEval_link (by omega) H x u]
  have hNu_ne : Nonempty ↥(H.primalGraph.neighborFinset u) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hLemp : L.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hpos : 0 < #f := by rw [L.edge_card f hf]; omega
      obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
      exact hemp.false v
    rw [TauCeti.UniformHypergraph.lagrangianEval_eq_zero_of_edges_empty hLemp] at heq_lag
    have hpos_lhs : 0 < H.toHypergraph.spectralRadius r * x u ^ (r - 1) :=
      mul_pos hrho_pos (pow_pos hxu_pos (r - 1))
    linarith
  have hlag_le := L.lagrangianEval_le_simplexLagrangian_mul_pow (fun v ↦ hx_sph.1 v.1)
  have hsum_eq :
      (∑ v : ↥(H.primalGraph.neighborFinset u), y v) =
        ∑ j ∈ H.primalGraph.neighborFinset u, x j :=
    Finset.sum_coe_sort (H.primalGraph.neighborFinset u) x
  have hsum_nn : 0 ≤ ∑ v : ↥(H.primalGraph.neighborFinset u), y v :=
    Finset.sum_nonneg fun v _ ↦ hx_sph.1 v.1
  have hpow_le :
      (∑ v : ↥(H.primalGraph.neighborFinset u), y v) ^ (r - 1) ≤
        (H.primalGraph.adjSpectralRadius * x u) ^ (r - 1) :=
    pow_le_pow_left₀ hsum_nn (hsum_eq ▸ hcontract_u) (r - 1)
  have hcomb :
      H.toHypergraph.spectralRadius r * x u ^ (r - 1) ≤
        (H.primalGraph.adjSpectralRadius ^ (r - 1) * L.simplexLagrangian) * x u ^ (r - 1) := by
    calc H.toHypergraph.spectralRadius r * x u ^ (r - 1)
        = L.lagrangianEval y := heq_lag
      _ ≤ L.simplexLagrangian * (∑ v : ↥(H.primalGraph.neighborFinset u), y v) ^ (r - 1) := hlag_le
      _ ≤ L.simplexLagrangian * (H.primalGraph.adjSpectralRadius * x u) ^ (r - 1) :=
          mul_le_mul_of_nonneg_left hpow_le L.simplexLagrangian_nonneg
      _ = (H.primalGraph.adjSpectralRadius ^ (r - 1) * L.simplexLagrangian) * x u ^ (r - 1) := by
          rw [mul_pow]; ring
  exact ⟨u, le_of_mul_le_mul_right hcomb (pow_pos hxu_pos (r - 1))⟩

/-- **Theorem 3.4** (Zhou–Bu, Section 3): for every `r`-uniform hypergraph `H` (`r ≥ 3`) with
at least one edge, there exists a vertex `u` such that
`ρ(H) ≤ ρ(H^(2))^(r - 1) * λ(H(u))`. -/
theorem thm_3_4 {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj] :
    ∃ u : V, H.toHypergraph.spectralRadius r ≤
      H.primalGraph.adjSpectralRadius ^ (r - 1) * (linkHypergraph H u).simplexLagrangian := by
  obtain ⟨u, hu⟩ := thm_3_4_aux hr H hne
  refine ⟨u, ?_⟩
  rwa [@SimpleGraph.adjSpectralRadius_congr V _ H.primalGraph _ H.instDecidableRelPrimalGraphAdj]

/-- **Theorem 3.4 (part 1)** (Zhou–Bu, Section 3): if `ρ(H^(2))^r * π_λ(F) < r! * ρ(H)`,
then `K₁ * F` embeds into `H`. -/
theorem thm_3_4_part1 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj] {W : Type*} [DecidableEq W]
    (F : TauCeti.UniformHypergraph r W)
    (h : H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity <
      (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1)) :
    (coneHypergraph F).Embeds H := by
  obtain ⟨u, hu⟩ := thm_3_4 (by omega : 3 ≤ r + 1) H hne
  have hu' : H.toHypergraph.spectralRadius (r + 1) ≤
      H.primalGraph.adjSpectralRadius ^ r * (linkHypergraph H u).simplexLagrangian := hu
  have hrho2_pos : 0 < H.primalGraph.adjSpectralRadius :=
    primalGraph_adjSpectralRadius_pos_of_edges_nonempty (by omega) hne
  have hpow_pos : 0 < H.primalGraph.adjSpectralRadius ^ r := pow_pos hrho2_pos r
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hmul :
      H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity <
        H.primalGraph.adjSpectralRadius ^ r *
          ((r.factorial : ℝ) * (linkHypergraph H u).simplexLagrangian) :=
    calc H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity
        < (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1) := h
      _ ≤ (r.factorial : ℝ) *
            (H.primalGraph.adjSpectralRadius ^ r * (linkHypergraph H u).simplexLagrangian) :=
          mul_le_mul_of_nonneg_left hu' hfac_pos.le
      _ = H.primalGraph.adjSpectralRadius ^ r *
            ((r.factorial : ℝ) * (linkHypergraph H u).simplexLagrangian) := by ring
  have hlt : F.lagrangianDensity < (r.factorial : ℝ) * (linkHypergraph H u).simplexLagrangian :=
    lt_of_mul_lt_mul_left hmul hpow_pos.le
  exact coneHypergraph_embeds_of_embeds_linkHypergraph
    (TauCeti.UniformHypergraph.embeds_of_lagrangianDensity_lt hlt)

/-- **Theorem 3.4 (part 2)** (Zhou–Bu, Section 3): if
`|V| * ρ(H^(2))^r * π_λ(F) < (r + 1)! * |E(H)|`, then `K₁ * F` embeds into `H`. -/
theorem thm_3_4_part2 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj] {W : Type*} [DecidableEq W]
    (F : TauCeti.UniformHypergraph r W)
    (h : (Fintype.card V : ℝ) * H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity <
      ((r + 1).factorial : ℝ) * (#H.edges : ℝ)) :
    (coneHypergraph F).Embeds H := by
  have _ : Nonempty V := nonempty_of_edges_nonempty (by omega) hne
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcd := Hypergraph.mul_size_div_card_le_spectralRadius (by omega : 2 ≤ r + 1)
    H.isUniform_toHypergraph
  rw [TauCeti.UniformHypergraph.toHypergraph_size] at hcd
  have hfac_nn : (0 : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
  have h1 :
      H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity <
        (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1) := by
    calc H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity
        < (((r + 1).factorial : ℝ) * (#H.edges : ℝ)) / (Fintype.card V : ℝ) := by
          rw [lt_div_iff₀ hcard_pos]
          linarith [h]
      _ = (r.factorial : ℝ) * (((r + 1 : ℕ) : ℝ) * (#H.edges : ℝ) / (Fintype.card V : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
      _ ≤ (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1) :=
          mul_le_mul_of_nonneg_left hcd hfac_nn
  exact thm_3_4_part1 hr H hne F h1

/-- **Theorem 3.4 (part 3)** (Zhou–Bu, Section 3): if `Δ(H^(2))^r * π_λ(F) < r! * ρ(H)`,
then `K₁ * F` embeds into `H`. -/
theorem thm_3_4_part3 {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph (r + 1) V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj] {W : Type*} [DecidableEq W]
    (F : TauCeti.UniformHypergraph r W)
    (h : (H.primalGraph.maxDegree : ℝ) ^ r * F.lagrangianDensity <
      (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1)) :
    (coneHypergraph F).Embeds H := by
  have hrho2_le : H.primalGraph.adjSpectralRadius ≤ (H.primalGraph.maxDegree : ℝ) :=
    H.primalGraph.adjSpectralRadius_le_maxDegree
  have hpow_le : H.primalGraph.adjSpectralRadius ^ r ≤ (H.primalGraph.maxDegree : ℝ) ^ r :=
    pow_le_pow_left₀ H.primalGraph.adjSpectralRadius_nonneg hrho2_le r
  have h1 :
      H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity <
        (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1) := by
    calc H.primalGraph.adjSpectralRadius ^ r * F.lagrangianDensity
        ≤ (H.primalGraph.maxDegree : ℝ) ^ r * F.lagrangianDensity :=
          mul_le_mul_of_nonneg_right hpow_le F.lagrangianDensity_nonneg
      _ < (r.factorial : ℝ) * H.toHypergraph.spectralRadius (r + 1) := h
  exact thm_3_4_part1 hr H hne F h1

/-- **Example 3.5** (Zhou–Bu, Section 3): for `t ≥ 2` and a `4`-uniform hypergraph `H` with
at least one edge, if `choose (3 * t - 1) 3 * (3 * t - 1)⁻¹ ^ 3 < ρ(H) / ρ(H^(2)) ^ 3`, then
`K₁ * M_t^3` embeds into `H`. -/
theorem example_3_5 {t : ℕ} (ht : 2 ≤ t) {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 4 V) (hne : H.edges.Nonempty)
    [DecidableRel H.primalGraph.Adj]
    (h : (((3 * t - 1).choose 3 : ℕ) : ℝ) * ((3 * t - 1 : ℕ) : ℝ)⁻¹ ^ 3 <
      H.toHypergraph.spectralRadius 4 / H.primalGraph.adjSpectralRadius ^ 3) :
    (coneHypergraph (TauCeti.UniformHypergraph.uniformMatching 3 t)).Embeds H := by
  have hrho2_pos : 0 < H.primalGraph.adjSpectralRadius :=
    primalGraph_adjSpectralRadius_pos_of_edges_nonempty (by omega) hne
  have hpow_pos : 0 < H.primalGraph.adjSpectralRadius ^ 3 := pow_pos hrho2_pos 3
  have hfac_pos : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by norm_num
  have hmul :
      H.primalGraph.adjSpectralRadius ^ 3 *
          (TauCeti.UniformHypergraph.uniformMatching 3 t).lagrangianDensity <
        (Nat.factorial 3 : ℝ) * H.toHypergraph.spectralRadius 4 := by
    rw [TauCeti.UniformHypergraph.jiang_peng_wu_matching_lagrangianDensity t ht, div_eq_mul_inv,
      ← inv_pow]
    have hlt := mul_lt_mul_of_pos_left h (mul_pos hfac_pos hpow_pos)
    calc H.primalGraph.adjSpectralRadius ^ 3 *
            ((Nat.factorial 3 : ℝ) * (((3 * t - 1).choose 3 : ℕ) : ℝ) *
              ((3 * t - 1 : ℕ) : ℝ)⁻¹ ^ 3)
        = (Nat.factorial 3 : ℝ) * H.primalGraph.adjSpectralRadius ^ 3 *
            ((((3 * t - 1).choose 3 : ℕ) : ℝ) * ((3 * t - 1 : ℕ) : ℝ)⁻¹ ^ 3) := by ring
      _ < (Nat.factorial 3 : ℝ) * H.primalGraph.adjSpectralRadius ^ 3 *
            (H.toHypergraph.spectralRadius 4 / H.primalGraph.adjSpectralRadius ^ 3) := hlt
      _ = (Nat.factorial 3 : ℝ) * H.toHypergraph.spectralRadius 4 := by
          field_simp [hpow_pos.ne']
  exact thm_3_4_part1 (by omega : 2 ≤ 3) H hne (TauCeti.UniformHypergraph.uniformMatching 3 t) hmul

end Papers.arxiv_2512_00896
