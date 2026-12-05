module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2509_08296.OccupationAndOperators

/-!
# Quantum Ising Multigraph Hamiltonian, Angle Representations, and Energy Recastings

Formalizes Section 4.0 (lines 736–770) and the Hamiltonian definitions/recastings of Section 4.2
(lines 907–918) of Kassahun Betre and Nathan Lewis, *Dynamical Quantum Multigraphs*
(`arXiv:2509.08296v1`), under standard Lean axioms:

1. **Quantum Ising multigraph Hamiltonian (Section 4.0)**: `tripleAngleOp`, `isingMultigraphHam`,
   the `N = 3` triangle expansion (Eqs. 739, 753), `simpleGraphOfPart`, `angleCount`,
   `twoWalkCount`, the off-diagonal 2-walk identity `2 * b(G) = ∑_{i ≠ j} b_{ij}(G)` (Eq. 758),
   adjacency-matrix square representation `b(G) = (1 / 2) ∑_{i ≠ j} (A_G^2)_{ij}` (Eq. 762),
   line-graph edge identity `Nat.card G.lineGraph.edgeSet = angleCount G`, the eigenvalue action
   `isingMultigraphHam_undirKet` (Eq. 767), and the `N = 5` Fig. 6 neighbor count
   `fig6_five_neighbor_edge_count`.
2. **Rescaled `D = 2` graph Ising energy (Section 4.2)**: `isingGraphEnergy` (Eq. 911),
   `S_N`-invariance, algebraic recastings Eqs. (915)–(916), the free-theory limit `E₀ = -E₁`
   (line 918), and exact angle/edge complement identities for ground-state and spin analyses.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 4.0 (lines 736–770,
  Eqs. 739, 753, 758, 762, 767, `\label{fig:IsinghamiltonianIllustration}`) and Section 4.2
  (lines 907–918, Eqs. 911, 915, 916).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

/-! ### 1. Quantum Ising Multigraph Hamiltonian & Angle Representations (Section 4.0) -/

/-- Undirected edges of `K_N` whose endpoints both lie in `T : Finset (Fin N)`. -/
noncomputable def edgesInFinset {N : ℕ} (T : Finset (Fin N)) : Finset (UndirEdge N) := by
  classical
  exact Finset.univ.filter (fun e : UndirEdge N ↦ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ T)

@[simp]
theorem mem_edgesInFinset {N : ℕ} (T : Finset (Fin N)) (e : UndirEdge N) :
    e ∈ edgesInFinset T ↔ ∀ v ∈ (e : Sym2 (Fin N)), v ∈ T := by
  classical
  simp [edgesInFinset]

/-- Sum of two-edge indicator products over distinct edge pairs inside `T` (Eq. 739). -/
noncomputable def tripleAngleOp {N D : ℕ} (k : Fin D) (T : Finset (Fin N)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  ∑ P ∈ (edgesInFinset T).powersetCard 2, subgraphIndicator k P

/-- Explicit `powersetCard 2` formula for `tripleAngleOp`. -/
theorem tripleAngleOp_def {N D : ℕ} (k : Fin D) (T : Finset (Fin N)) :
    tripleAngleOp (D := D) k T =
      ∑ P ∈ (edgesInFinset T).powersetCard 2, subgraphIndicator k P := by rfl

private theorem subgraphIndicator_pair {N D : ℕ} (k : Fin D) (e₁ e₂ : UndirEdge N) :
    subgraphIndicator (D := D) k ({e₁, e₂} : Finset (UndirEdge N)) =
      edgeIndicator k e₁ * edgeIndicator k e₂ := by
  classical
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  by_cases h1 : b e₁ = k <;> by_cases h2 : b e₂ = k <;> simp [Finset.insert_subset_iff, h1, h2]

private theorem undirEdge_ne_sym2 {N : ℕ} {a b c d : Fin N} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : s(a, b) ≠ s(c, d)) :
    (⟨s(a, b), by simp [hab]⟩ : UndirEdge N) ≠ ⟨s(c, d), by simp [hcd]⟩ :=
  fun h ↦ hne (congrArg Subtype.val h)

/-- On pairwise distinct `{i, j, ℓ}`, `tripleAngleOp k {i, j, ℓ}` expands into the three angle
indicator products of Eq. (739). -/
theorem tripleAngleOp_three {N D : ℕ} (k : Fin D) {i j l : Fin N}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    let e_ij : UndirEdge N := ⟨s(i, j), by simp [hij]⟩
    let e_il : UndirEdge N := ⟨s(i, l), by simp [hil]⟩
    let e_jl : UndirEdge N := ⟨s(j, l), by simp [hjl]⟩
    tripleAngleOp (D := D) k ({i, j, l} : Finset (Fin N)) =
      edgeIndicator k e_ij * edgeIndicator k e_il + edgeIndicator k e_ij * edgeIndicator k e_jl +
        edgeIndicator k e_il * edgeIndicator k e_jl := by
  classical
  intro e_ij e_il e_jl
  have h12 : e_ij ≠ e_il := undirEdge_ne_sym2 hij hil (fun h ↦
    (Sym2.eq_iff.mp h).elim (fun x ↦ hjl x.2) (fun x ↦ hil x.1))
  have h13 : e_ij ≠ e_jl := undirEdge_ne_sym2 hij hjl (fun h ↦
    (Sym2.eq_iff.mp h).elim (fun x ↦ hij x.1) (fun x ↦ hil x.1))
  have h23 : e_il ≠ e_jl := undirEdge_ne_sym2 hil hjl (fun h ↦
    (Sym2.eq_iff.mp h).elim (fun x ↦ hij x.1) (fun x ↦ hil x.1))
  have hedges : edgesInFinset ({i, j, l} : Finset (Fin N)) = {e_ij, e_il, e_jl} := by
    ext ⟨s, hs⟩; induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hs
      simp only [mem_edgesInFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      change ((a = i ∨ a = j ∨ a = l) ∧ (b = i ∨ b = j ∨ b = l)) ↔
        s(a, b) = s(i, j) ∨ s(a, b) = s(i, l) ∨ s(a, b) = s(j, l)
      simp only [Sym2.eq_iff]; refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> tauto
      · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
  have hpairs : (({e_ij, e_il, e_jl} : Finset (UndirEdge N)).powersetCard 2) =
      {{e_ij, e_il}, {e_ij, e_jl}, {e_il, e_jl}} := by
    ext P
    rw [Finset.mem_powersetCard]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
      have ha : a = e_ij ∨ a = e_il ∨ a = e_jl := by
        simpa using hsub (Finset.mem_insert_self a {b})
      have hb : b = e_ij ∨ b = e_il ∨ b = e_jl := by
        simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm e_il e_ij)
      · exact (hab rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm e_jl e_ij))
      · exact Or.inr (Or.inr (Finset.pair_comm e_jl e_il))
      · exact (hab rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h12⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h13⟩
      · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          Finset.card_pair h23⟩
  have hp12_13 : ({e_ij, e_il} : Finset (UndirEdge N)) ≠ {e_ij, e_jl} := fun h ↦
    (Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e_il))).elim
      (fun hm ↦ h12 hm.symm) (fun hm ↦ h23 (Finset.mem_singleton.mp hm))
  have hp12_23 : ({e_ij, e_il} : Finset (UndirEdge N)) ≠ {e_il, e_jl} := fun h ↦
    (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self e_ij {e_il})).elim
      h12 (fun hm ↦ h13 (Finset.mem_singleton.mp hm))
  have hp13_23 : ({e_ij, e_jl} : Finset (UndirEdge N)) ≠ {e_il, e_jl} := fun h ↦
    (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self e_ij {e_jl})).elim
      h12 (fun hm ↦ h13 (Finset.mem_singleton.mp hm))
  dsimp only [tripleAngleOp]
  rw [hedges, hpairs, Finset.sum_insert (by simp [hp12_13, hp12_23]),
    Finset.sum_insert (Finset.notMem_singleton.mpr hp13_23), Finset.sum_singleton,
    subgraphIndicator_pair, subgraphIndicator_pair, subgraphIndicator_pair, add_assoc]

/-- Quantum Ising multigraph Hamiltonian (Section 4.0, Eq. 739). -/
noncomputable def isingMultigraphHam {N D : ℕ} (E_lvl : Fin D → ℝ) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  ∑ k : Fin D, (E_lvl k : ℂ) •
    ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 3, tripleAngleOp k T

/-- Explicit sum formula for `isingMultigraphHam`. -/
theorem isingMultigraphHam_def {N D : ℕ} (E_lvl : Fin D → ℝ) :
    isingMultigraphHam (N := N) E_lvl = ∑ k : Fin D, (E_lvl k : ℂ) •
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 3, tripleAngleOp k T := by rfl

/-- Explicit `N = 3` expansion of `isingMultigraphHam` on vertices `0, 1, 2` (Eqs. 739, 753). -/
theorem isingMultigraphHam_three {D : ℕ} (E_lvl : Fin D → ℝ) :
    let e01 : UndirEdge 3 := ⟨s(0, 1), by decide⟩
    let e02 : UndirEdge 3 := ⟨s(0, 2), by decide⟩
    let e12 : UndirEdge 3 := ⟨s(1, 2), by decide⟩
    isingMultigraphHam (N := 3) E_lvl = ∑ k : Fin D, (E_lvl k : ℂ) •
      (edgeIndicator k e01 * edgeIndicator k e02 + edgeIndicator k e01 * edgeIndicator k e12 +
        edgeIndicator k e02 * edgeIndicator k e12) := by
  intro e01 e02 e12
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
    ext T; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card T (by simpa using h), fun h ↦ by simp [h]⟩
  rw [isingMultigraphHam, hpow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_singleton, huniv]
  exact congrArg _ (tripleAngleOp_three k (by decide) (by decide) (by decide))

/-- The `k`-th occupation simple graph `G_k` of `c : UndirMultigraphConfig N D` (Section 4.0). -/
def simpleGraphOfPart {N D : ℕ} (c : UndirMultigraphConfig N D) (k : Fin D) :
    SimpleGraph (Fin N) where
  Adj i j := ∃ hij : i ≠ j, c ⟨s(i, j), by simp [hij]⟩ = k
  symm := ⟨fun _ _ ⟨hij, hc⟩ ↦ ⟨hij.symm, by convert hc using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hii, _⟩ ↦ hii rfl⟩

@[simp]
theorem simpleGraphOfPart_adj {N D : ℕ} (c : UndirMultigraphConfig N D) (k : Fin D)
    (i j : Fin N) :
    (simpleGraphOfPart c k).Adj i j ↔ ∃ hij : i ≠ j, c ⟨s(i, j), by simp [hij]⟩ = k := by rfl

@[simp]
theorem mem_edgeSet_simpleGraphOfPart {N D : ℕ} (c : UndirMultigraphConfig N D) (k : Fin D)
    (e : UndirEdge N) : e.1 ∈ (simpleGraphOfPart c k).edgeSet ↔ c e = k := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ i j => simp [simpleGraphOfPart, show i ≠ j by simpa using hs]

@[simp]
theorem simpleGraphUndirEdges_simpleGraphOfPart {N D : ℕ} (c : UndirMultigraphConfig N D)
    (k : Fin D) :
    simpleGraphUndirEdges (simpleGraphOfPart c k) = (occupationSets c).part k := by ext e; simp

/-- For `D = 2` and `c = simpleGraphEquivConfig N G`, part `k = 0` is `G` itself. -/
@[simp]
theorem simpleGraphOfPart_simpleGraphEquivConfig_zero {N : ℕ} (G : SimpleGraph (Fin N)) :
    simpleGraphOfPart (simpleGraphEquivConfig N G) 0 = G := by
  ext i j; simp only [simpleGraphOfPart_adj, simpleGraphEquivConfig_apply_eq_zero_iff,
    SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- For `D = 2` and `c = simpleGraphEquivConfig N G`, part `k = 1` is `Gᶜ`. -/
@[simp]
theorem simpleGraphOfPart_simpleGraphEquivConfig_one {N : ℕ} (G : SimpleGraph (Fin N)) :
    simpleGraphOfPart (simpleGraphEquivConfig N G) 1 = Gᶜ := by
  ext i j; simp only [simpleGraphOfPart_adj, simpleGraphEquivConfig_apply_eq_one_iff,
    SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
  exact ⟨fun ⟨hij, h⟩ ↦ ⟨hij, h⟩, fun ⟨hij, h⟩ ↦ ⟨hij, h⟩⟩

/-- Total number of angle subgraphs `b(G) = ∑_v C(d_v, 2)` in `G` (Eqs. 758, 767). -/
noncomputable def angleCount {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ := by
  classical
  exact ∑ v : Fin N, (G.degree v).choose 2

/-- Explicit degree-binomial sum formula for `angleCount` for any neighbor-set finset instance. -/
theorem angleCount_eq_sum_degree {N : ℕ} (H : SimpleGraph (Fin N))
    [∀ v, Fintype (H.neighborSet v)] :
    angleCount H = ∑ v : Fin N, (H.degree v).choose 2 := by
  classical
  dsimp only [angleCount]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg (Nat.choose · 2)
    (congrArg _ (Subsingleton.elim _ _))

/-- Explicit degree-binomial sum formula for `angleCount`. -/
theorem angleCount_def {N : ℕ} (G : SimpleGraph (Fin N)) [∀ v, Fintype (G.neighborSet v)] :
    angleCount G = ∑ v : Fin N, (G.degree v).choose 2 :=
  angleCount_eq_sum_degree G

/-- Number of length-2 walks `b_{ij}(G)` between vertices `i` and `j` in `G` (Eq. 758). -/
noncomputable def twoWalkCount {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N) : ℕ := by
  classical
  exact Fintype.card {w : G.Walk i j | w.length = 2}

/-- Explicit walk-cardinality formula for `twoWalkCount`. -/
theorem twoWalkCount_def {N : ℕ} (G : SimpleGraph (Fin N)) (i j : Fin N)
    [Fintype {w : G.Walk i j | w.length = 2}] :
    twoWalkCount G i j = Fintype.card {w : G.Walk i j | w.length = 2} := by
  classical
  dsimp only [twoWalkCount]
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

private theorem two_mul_choose_two : ∀ d : ℕ, 2 * d.choose 2 = d * (d - 1)
  | 0 | 1 => rfl
  | d + 2 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, two_mul_choose_two (d + 1),
      show d + 2 - 1 = d + 1 by rfl, show d + 1 - 1 = d by rfl]
    ring

private theorem mul_self_sub_self_eq_two_mul_choose_two : ∀ d : ℕ, d * d - d = 2 * d.choose 2
  | 0 => rfl
  | d + 1 => by
    rw [two_mul_choose_two]; simp only [Nat.add_sub_cancel]
    have : (d + 1) * (d + 1) = (d + 1) * d + (d + 1) := by ring
    omega

private noncomputable def ordAngles {N : ℕ} (G : SimpleGraph (Fin N)) :
    Finset (Fin N × Fin N × Fin N) := by
  classical
  exact Finset.univ.filter (fun t ↦ t.1 ≠ t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2)

private theorem card_ordAngles_eq_two_mul_angleCount {N : ℕ} (G : SimpleGraph (Fin N)) :
    (ordAngles G).card = 2 * angleCount G := by
  classical
  have hbij : (ordAngles G).card =
      (Finset.univ.sigma (fun v : Fin N ↦ (G.neighborFinset v).offDiag)).card := by
    refine Finset.card_bij (fun t _ ↦ ⟨t.2.1, (t.1, t.2.2)⟩) ?_ ?_ ?_
    · intro ⟨i, v, j⟩ ht
      simp only [ordAngles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp [SimpleGraph.mem_neighborFinset, ht.2.1.symm, ht.2.2, ht.1]
    · intro ⟨i₁, v₁, j₁⟩ _ ⟨i₂, v₂, j₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · intro ⟨v, i, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag,
        SimpleGraph.mem_neighborFinset, true_and] at h
      exact ⟨(i, v, j), by simp [ordAngles, h.2.2, h.1.symm, h.2.1], rfl⟩
  rw [hbij, Finset.card_sigma, angleCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree,
    mul_self_sub_self_eq_two_mul_choose_two]

private theorem twoWalkCount_eq_card_common_neighbors {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (i j : Fin N) :
    twoWalkCount G i j = (Finset.univ.filter (fun v : Fin N ↦ G.Adj i v ∧ G.Adj v j)).card := by
  classical
  rw [twoWalkCount_def, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ by
        rcases w with _ | ⟨hab, _ | ⟨hbc, _ | _⟩⟩
        · simp at hw
        · simp at hw
        · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hbc⟩⟩
        · simp at hw
      invFun := fun ⟨v, hv⟩ ↦
        ⟨.cons (Finset.mem_filter.mp hv).2.1 (.cons (Finset.mem_filter.mp hv).2.2 .nil), rfl⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        rcases w with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
        · simp at hw
        · simp at hw
        · rfl
        · simp at hw
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Off-diagonal 2-walk representation `2 * b(G) = ∑_{i ≠ j} b_{ij}(G)` (Eq. 758). -/
theorem two_mul_angleCount_eq_sum_twoWalkCount {N : ℕ} (G : SimpleGraph (Fin N)) :
    2 * angleCount G = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, twoWalkCount G i j := by
  classical
  rw [← card_ordAngles_eq_two_mul_angleCount]; simp_rw [twoWalkCount_eq_card_common_neighbors]
  have hsigma : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (Finset.univ.filter (fun v : Fin N ↦ G.Adj i v ∧ G.Adj v j)).card =
      (Finset.univ.sigma (fun i : Fin N ↦ (Finset.univ.erase i).sigma (fun j ↦
        Finset.univ.filter (fun v : Fin N ↦ G.Adj i v ∧ G.Adj v j)))).card := by
    simp [Finset.card_sigma]
  rw [hsigma]; refine Finset.card_bij (fun t _ ↦ ⟨t.1, ⟨t.2.2, t.2.1⟩⟩) ?_ ?_ ?_
  · intro ⟨i, v, j⟩ ht
    simp only [ordAngles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht.1.symm, ht.2.1, ht.2.2]
  · intro ⟨i₁, v₁, j₁⟩ _ ⟨i₂, v₂, j₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨i, j, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, Finset.mem_filter,
      true_and] at h
    exact ⟨(i, v, j), by simp [ordAngles, Ne.symm h.1.1, h.2.1, h.2.2], rfl⟩

/-- Adjacency-matrix square representation `b(G) = (1 / 2) ∑_{i ≠ j} (A_G^2)_{ij}` (Eq. 762). -/
theorem angleCount_eq_half_sum_adjMatrix_sq {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    (angleCount G : ℝ) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ((G.adjMatrix ℝ ^ 2) i j) := by
  classical
  have hwalk : ∀ i j : Fin N, ((G.adjMatrix ℝ ^ 2) i j) = (twoWalkCount G i j : ℝ) := fun i j ↦ by
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, twoWalkCount_def]
  simp_rw [hwalk]
  have hsum : (2 : ℝ) * (angleCount G : ℝ) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (twoWalkCount G i j : ℝ) := by
    exact_mod_cast two_mul_angleCount_eq_sum_twoWalkCount G
  linarith

/-- Line-graph edge count identity `Nat.card G.lineGraph.edgeSet = angleCount G`. -/
theorem natCard_lineGraph_edgeSet_eq_angleCount {N : ℕ} (G : SimpleGraph (Fin N)) :
    Nat.card G.lineGraph.edgeSet = angleCount G := by
  classical
  have hdart_twice : Fintype.card G.lineGraph.Dart = 2 * Nat.card G.lineGraph.edgeSet := by
    rw [SimpleGraph.dart_card_eq_twice_card_edges, ← SimpleGraph.card_edgeSet,
      Nat.card_eq_fintype_card]
  have hdart_ord : Fintype.card {t : Fin N × Fin N × Fin N // t ∈ ordAngles G} =
      Fintype.card G.lineGraph.Dart := by
    refine Fintype.card_of_bijective (f := fun ⟨⟨i, v, j⟩, ht⟩ ↦ by
      simp only [ordAngles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(⟨s(i, v), ht.2.1⟩, ⟨s(v, j), ht.2.2⟩),
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun heq ↦ ?_, v, by simp, by simp⟩⟩
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact G.ne_of_adj ht.2.1 rfl
      · exact ht.1 rfl) ⟨?_, ?_⟩
    · rintro ⟨⟨i₁, v₁, j₁⟩, ht₁⟩ ⟨⟨i₂, v₂, j₂⟩, ht₂⟩ h
      simp only [ordAngles, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      have h1 : (s(i₁, v₁) : Sym2 (Fin N)) = s(i₂, v₂) := by
        simpa using congrArg (fun d : G.lineGraph.Dart ↦ (d.fst : Sym2 (Fin N))) h
      have h2 : (s(v₁, j₁) : Sym2 (Fin N)) = s(v₂, j₂) := by
        simpa using congrArg (fun d : G.lineGraph.Dart ↦ (d.snd : Sym2 (Fin N))) h
      have hv : v₁ = v₂ := by
        by_contra hne
        exact ht₂.1 (((Sym2.mem_iff.mp (h1 ▸ Sym2.mem_mk_right i₁ v₁)).resolve_right
          hne).symm.trans ((Sym2.mem_iff.mp (h2 ▸ Sym2.mem_mk_left v₁ j₁)).resolve_left hne))
      subst hv
      have hi : i₁ = i₂ := (Sym2.eq_iff.mp h1).elim And.left fun ⟨rfl, _⟩ ↦
        (G.ne_of_adj ht₁.2.1 rfl).elim
      have hj : j₁ = j₂ := (Sym2.eq_iff.mp h2).elim And.right fun ⟨_, h'⟩ ↦
        (G.ne_of_adj ht₁.2.2 h'.symm).elim
      subst hi hj; rfl
    · rintro ⟨⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩, hadj⟩
      rcases SimpleGraph.lineGraph_adj_iff_exists.mp hadj with ⟨hne, v, hv₁, hv₂⟩
      induction s₁ using Sym2.ind with
      | _ a b =>
        induction s₂ using Sym2.ind with
        | _ c e =>
          have hs₁' : G.Adj a b := hs₁; have hs₂' : G.Adj c e := hs₂
          obtain ⟨i, hiv, heq₁⟩ : ∃ i, G.Adj i v ∧ s(i, v) = s(a, b) :=
            (Sym2.mem_iff.mp hv₁).elim (fun h ↦ ⟨b, h ▸ hs₁'.symm, h ▸ Sym2.eq_swap⟩)
              (fun h ↦ ⟨a, h ▸ hs₁', by rw [h]⟩)
          obtain ⟨j, hvj, heq₂⟩ : ∃ j, G.Adj v j ∧ s(v, j) = s(c, e) :=
            (Sym2.mem_iff.mp hv₂).elim (fun h ↦ ⟨e, h ▸ hs₂', by rw [h]⟩)
              (fun h ↦ ⟨c, h ▸ hs₂'.symm, h ▸ Sym2.eq_swap⟩)
          have hij : i ≠ j := fun h ↦ hne <| Subtype.ext <| by
            change s(a, b) = s(c, e); rw [← heq₁, ← heq₂, h, Sym2.eq_swap]
          exact ⟨⟨(i, v, j), by simp [ordAngles, hij, hiv, hvj]⟩, by ext <;> simp [heq₁, heq₂]⟩
  rw [Fintype.card_coe, card_ordAngles_eq_two_mul_angleCount, hdart_twice] at hdart_ord; omega

private theorem sum_powersetCard_three_angles_eq_angleCount {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      (((edgesInFinset T).powersetCard 2).filter
        (fun P ↦ P ⊆ simpleGraphUndirEdges G)).card = angleCount G := by
  classical
  let S := ((Finset.univ : Finset (Fin N)).powersetCard 3).sigma
    (fun T ↦ ((edgesInFinset T).powersetCard 2).filter (fun P ↦ P ⊆ simpleGraphUndirEdges G))
  have hS : S.card = ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      (((edgesInFinset T).powersetCard 2).filter
        (fun P ↦ P ⊆ simpleGraphUndirEdges G)).card := Finset.card_sigma _ _
  rw [← hS]
  let f : Fin N × Fin N × Fin N → Σ _ : Finset (Fin N), Finset (UndirEdge N) := fun t ↦
    ⟨{t.1, t.2.1, t.2.2}, if h : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 then
      {⟨s(t.1, t.2.1), by simp [h.1]⟩, ⟨s(t.2.1, t.2.2), by simp [h.2]⟩} else ∅⟩
  have hf_maps : ∀ t ∈ ordAngles G, f t ∈ S := by
    rintro ⟨i, v, j⟩ ht
    simp only [ordAngles, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hiv : i ≠ v := G.ne_of_adj ht.2.1; have hvj : v ≠ j := G.ne_of_adj ht.2.2
    have he_ne : (⟨s(i, v), by simp [hiv]⟩ : UndirEdge N) ≠ ⟨s(v, j), by simp [hvj]⟩ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun x ↦ hiv x.1) (fun x ↦ ht.1 x.1)
    have hT_card : ({i, v, j} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hiv, ht.1]), Finset.card_pair hvj]
    dsimp only [S, f]; simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ,
      hT_card, Finset.mem_filter, true_and]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hiv, hvj⟩)]
    refine ⟨⟨fun e he ↦ ?_, Finset.card_pair he_ne⟩, fun e he ↦ ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he
      · simp [mem_edgesInFinset, Sym2.mem_iff]
      · rw [Finset.mem_singleton.mp he]; simp [mem_edgesInFinset, Sym2.mem_iff]
    · rcases Finset.mem_insert.mp he with rfl | he
      · simp [mem_simpleGraphUndirEdges, ht.2.1]
      · rw [Finset.mem_singleton.mp he]; simp [mem_simpleGraphUndirEdges, ht.2.2]
  have hfib : ∀ x ∈ S, ((ordAngles G).filter (fun t ↦ f t = x)).card = 2 := by
    rintro ⟨T, P⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter] at hx
    rcases hx with ⟨hT_card, ⟨hP_sub_T, hP_card⟩, hP_sub_G⟩
    rcases Finset.card_eq_two.mp hP_card with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, he₁₂, rfl⟩
    have he₁_T := hP_sub_T (Finset.mem_insert_self _ _)
    have he₂_T := hP_sub_T (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have he₁_G := hP_sub_G (Finset.mem_insert_self _ _)
    have he₂_G := hP_sub_G (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    induction s₁ using Sym2.ind with
    | _ a b =>
      induction s₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := by simpa using hs₁
        have hcd : c ≠ d := by simpa using hs₂
        simp only [mem_edgesInFinset, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he₁_T he₂_T
        simp only [mem_simpleGraphUndirEdges, SimpleGraph.mem_edgeSet] at he₁_G he₂_G
        rcases he₁_T with ⟨haT, hbT⟩; rcases he₂_T with ⟨hcT, hdT⟩
        have hshare : ∃ v, v ∈ (s(a, b) : Sym2 (Fin N)) ∧ v ∈ (s(c, d) : Sym2 (Fin N)) := by
          by_contra hdisj; push Not at hdisj
          have hsub4 : ({a, b, c, d} : Finset (Fin N)) ⊆ T := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hac : a ≠ c := fun h ↦ hdisj a (by simp) (by simp [h])
          have had : a ≠ d := fun h ↦ hdisj a (by simp) (by simp [h])
          have hbc : b ≠ c := fun h ↦ hdisj b (by simp) (by simp [h])
          have hbd : b ≠ d := fun h ↦ hdisj b (by simp) (by simp [h])
          have hcard4 : ({a, b, c, d} : Finset (Fin N)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
          have := Finset.card_le_card hsub4; omega
        rcases hshare with ⟨v, hv₁, hv₂⟩
        obtain ⟨i₀, hiv₀, hsi₀⟩ : ∃ i₀, G.Adj i₀ v ∧ s(i₀, v) = s(a, b) :=
          (Sym2.mem_iff.mp hv₁).elim (fun h ↦ ⟨b, h ▸ he₁_G.symm, h ▸ Sym2.eq_swap⟩)
            (fun h ↦ ⟨a, h ▸ he₁_G, by rw [h]⟩)
        obtain ⟨j₀, hv₀j, hsj₀⟩ : ∃ j₀, G.Adj v j₀ ∧ s(v, j₀) = s(c, d) :=
          (Sym2.mem_iff.mp hv₂).elim (fun h ↦ ⟨d, h ▸ he₂_G, by rw [h]⟩)
            (fun h ↦ ⟨c, h ▸ he₂_G.symm, h ▸ Sym2.eq_swap⟩)
        have hi₀v : i₀ ≠ v := G.ne_of_adj hiv₀; have hvj₀ : v ≠ j₀ := G.ne_of_adj hv₀j
        have hi₀j₀ : i₀ ≠ j₀ := fun h ↦ he₁₂ <| Subtype.ext <| by
          change s(a, b) = s(c, d); rw [← hsi₀, ← hsj₀, h, Sym2.eq_swap]
        have hi₀T : i₀ ∈ T := by
          rcases Sym2.mem_iff.mp (hsi₀ ▸ Sym2.mem_mk_left i₀ v) with rfl | rfl <;> assumption
        have hvT : v ∈ T := by rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> assumption
        have hj₀T : j₀ ∈ T := by
          rcases Sym2.mem_iff.mp (hsj₀ ▸ Sym2.mem_mk_right v j₀) with rfl | rfl <;> assumption
        have hTeq : ({i₀, v, j₀} : Finset (Fin N)) = T := by
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          · rw [hT_card, Finset.card_insert_of_notMem (by simp [hi₀v, hi₀j₀]),
              Finset.card_pair hvj₀]
        have hfilter_eq :
            (ordAngles G).filter (fun t ↦ f t = ⟨T, {⟨s(a, b), hs₁⟩, ⟨s(c, d), hs₂⟩}⟩) =
            {(i₀, v, j₀), (j₀, v, i₀)} := by
          ext ⟨i, w, j⟩
          simp only [Finset.mem_filter, ordAngles, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hij, hiw, hwj⟩, hfeq⟩
            have hiw_ne : i ≠ w := G.ne_of_adj hiw; have hwj_ne : w ≠ j := G.ne_of_adj hwj
            dsimp only [f] at hfeq
            rw [dite_eq_left_of_eq_true (eq_true ⟨hiw_ne, hwj_ne⟩)] at hfeq
            have hPeq := eq_of_heq (Sigma.mk.inj_iff.mp hfeq).2
            have hm1 : (⟨s(i, w), by simp [hiw_ne]⟩ : UndirEdge N) ∈
                ({⟨s(a, b), hs₁⟩, ⟨s(c, d), hs₂⟩} : Finset (UndirEdge N)) :=
              hPeq ▸ Finset.mem_insert_self _ _
            have hm2 : (⟨s(w, j), by simp [hwj_ne]⟩ : UndirEdge N) ∈
                ({⟨s(a, b), hs₁⟩, ⟨s(c, d), hs₂⟩} : Finset (UndirEdge N)) :=
              hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hm1 hm2
            change (s(i, w) = s(a, b) ∨ s(i, w) = s(c, d)) at hm1
            change (s(w, j) = s(a, b) ∨ s(w, j) = s(c, d)) at hm2
            rw [← hsi₀, ← hsj₀] at hm1 hm2
            rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
            · exact ((Sym2.eq_iff.mp (h1.trans h2.symm)).elim
                (fun x ↦ hiw_ne x.1) (fun x ↦ hij x.1)).elim
            · have hw : w = v := by
                by_contra hne
                have hl := (Sym2.mem_iff.mp (h1 ▸ Sym2.mem_mk_right i w)).resolve_right hne
                have hr := (Sym2.mem_iff.mp (h2 ▸ Sym2.mem_mk_left w j)).resolve_left hne
                exact hi₀j₀ (hl.symm.trans hr)
              subst hw
              exact Or.inl ⟨(Sym2.eq_iff.mp h1).elim And.left (fun ⟨rfl, _⟩ ↦ (hiw_ne rfl).elim),
                rfl, (Sym2.eq_iff.mp h2).elim And.right (fun ⟨_, h'⟩ ↦ (hwj_ne h'.symm).elim)⟩
            · have hw : w = v := by
                by_contra hne
                have hl := (Sym2.mem_iff.mp (h2 ▸ Sym2.mem_mk_left w j)).resolve_right hne
                have hr := (Sym2.mem_iff.mp (h1 ▸ Sym2.mem_mk_right i w)).resolve_left hne
                exact hi₀j₀ (hl.symm.trans hr)
              subst hw
              exact Or.inr ⟨(Sym2.eq_iff.mp h1).elim (fun ⟨rfl, _⟩ ↦ (hiw_ne rfl).elim) And.left,
                rfl, (Sym2.eq_iff.mp h2).elim (fun ⟨_, h'⟩ ↦ (hwj_ne h'.symm).elim) And.right⟩
            · exact ((Sym2.eq_iff.mp (h1.trans h2.symm)).elim
                (fun x ↦ hiw_ne x.1) (fun x ↦ hij x.1)).elim
          · rintro (⟨hi, hw, hj⟩ | ⟨hi, hw, hj⟩) <;> rw [hi, hw, hj]
            · refine ⟨⟨hi₀j₀, hiv₀, hv₀j⟩, ?_⟩; dsimp only [f]
              rw [dite_eq_left_of_eq_true (eq_true ⟨hi₀v, hvj₀⟩)]
              simp only [Sigma.mk.inj_iff, heq_eq_eq]
              refine ⟨hTeq, ?_⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
              rw [hsi₀, hsj₀]
            · refine ⟨⟨hi₀j₀.symm, hv₀j.symm, hiv₀.symm⟩, ?_⟩; dsimp only [f]
              rw [dite_eq_left_of_eq_true (eq_true ⟨hvj₀.symm, hi₀v.symm⟩)]
              simp only [Sigma.mk.inj_iff, heq_eq_eq]
              refine ⟨by rw [← hTeq]; ext z; simp [or_comm, or_left_comm], ?_⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
              rw [← hsi₀, ← hsj₀, Sym2.eq_swap (a := j₀) (b := v),
                Sym2.eq_swap (a := v) (b := i₀), or_comm]
        rw [hfilter_eq]; exact Finset.card_pair (fun h ↦ hi₀j₀ (Prod.mk.inj h).1)
  have htotal := Finset.card_eq_sum_card_fiberwise hf_maps
  rw [card_ordAngles_eq_two_mul_angleCount, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm] at htotal
  omega

/-- Eigenvalue action of `isingMultigraphHam E_lvl` on `undirKet c` (Eqs. 739, 767). -/
theorem isingMultigraphHam_undirKet {N D : ℕ} (E_lvl : Fin D → ℝ)
    (c : UndirMultigraphConfig N D) :
    isingMultigraphHam E_lvl (undirKet c) =
      ((∑ k : Fin D, E_lvl k * (angleCount (simpleGraphOfPart c k) : ℝ)) : ℂ) • undirKet c := by
  classical
  rw [isingMultigraphHam, LinearMap.sum_apply]
  have hterm : ∀ k : Fin D,
      ((E_lvl k : ℂ) •
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 3, tripleAngleOp k T) (undirKet c) =
        ((E_lvl k * (angleCount (simpleGraphOfPart c k) : ℝ) : ℝ) : ℂ) • undirKet c := by
    intro k
    have hsum_T : (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard 3, tripleAngleOp k T)
        (undirKet c) = (angleCount (simpleGraphOfPart c k) : ℂ) • undirKet c := by
      simp only [LinearMap.sum_apply, tripleAngleOp_def, subgraphIndicator_undirKet,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        ← simpleGraphUndirEdges_simpleGraphOfPart, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [← Finset.sum_smul]; congr 1
      exact_mod_cast sum_powersetCard_three_angles_eq_angleCount (simpleGraphOfPart c k)
    rw [LinearMap.smul_apply, hsum_T, smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [hterm, ← Finset.sum_smul]; push_cast; rfl

/-- Number of angle subgraphs in `K_N` is `N * (N - 1).choose 2` (line 966). -/
@[simp]
theorem angleCount_top (N : ℕ) :
    angleCount (⊤ : SimpleGraph (Fin N)) = N * (N - 1).choose 2 := by
  classical
  rw [angleCount_eq_sum_degree (⊤ : SimpleGraph (Fin N))]
  have hdeg : ∀ v : Fin N, (⊤ : SimpleGraph (Fin N)).degree v = N - 1 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : (⊤ : SimpleGraph (Fin N)).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  simp [hdeg]

/-- Number of angle subgraphs in `⊥ : SimpleGraph (Fin N)` is `0`. -/
@[simp]
theorem angleCount_bot (N : ℕ) : angleCount (⊥ : SimpleGraph (Fin N)) = 0 := by
  classical
  rw [angleCount_eq_sum_degree (⊥ : SimpleGraph (Fin N))]; simp

/-- Vertex relabelings shift degrees via `(permSimpleGraph π G).degree v = G.degree (π⁻¹ v)`. -/
theorem degree_permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N))
    [∀ v, Fintype ((permSimpleGraph π G).neighborSet v)] [∀ v, Fintype (G.neighborSet v)]
    (v : Fin N) : (permSimpleGraph π G).degree v = G.degree (π⁻¹ v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ π⁻¹ w)
    (fun w hw ↦ by simpa [SimpleGraph.mem_neighborFinset, permSimpleGraph_adj] using hw)
    (fun _ _ _ _ h ↦ π.symm.injective h)
    (fun u hu ↦ ⟨π u, by simpa [SimpleGraph.mem_neighborFinset, permSimpleGraph_adj] using hu,
      by simp⟩)

/-- `angleCount` is invariant under vertex permutations `Equiv.Perm (Fin N)`. -/
theorem angleCount_permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    angleCount (permSimpleGraph π G) = angleCount G := by
  classical
  rw [angleCount_def, angleCount_def]
  have h : ∀ v : Fin N, ((permSimpleGraph π G).degree v).choose 2 = (G.degree (π⁻¹ v)).choose 2 :=
    fun v ↦ congrArg (Nat.choose · 2) (degree_permSimpleGraph π G v)
  simp_rw [h]
  exact Equiv.sum_comp π⁻¹ (fun v ↦ (G.degree v).choose 2)

/-! ### 2. Rescaled `D = 2` Graph Ising Model & Algebraic Recastings (Section 4.2) -/

/-- Rescaled `D = 2` graph Ising energy `E_Ising(G) = J (E₀ b⁰ + E₁ b¹)` (Eq. 911). -/
noncomputable def isingGraphEnergy {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) : ℝ :=
  J * (E₀ * (angleCount G : ℝ) + E₁ * (angleCount Gᶜ : ℝ))

/-- Explicit formula for `isingGraphEnergy`. -/
theorem isingGraphEnergy_def {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G = J * (E₀ * (angleCount G : ℝ) + E₁ * (angleCount Gᶜ : ℝ)) := by
  rfl

/-- Eigenvalue of `(J : ℂ) • isingMultigraphHam ![E₀, E₁]` on binary graph kets (Eq. 911). -/
theorem isingMultigraphHam_simpleGraphEquivConfig {N : ℕ} (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    ((J : ℂ) • isingMultigraphHam ![E₀, E₁]) (undirKet (simpleGraphEquivConfig N G)) =
      (isingGraphEnergy J E₀ E₁ G : ℂ) • undirKet (simpleGraphEquivConfig N G) := by
  rw [LinearMap.smul_apply, isingMultigraphHam_undirKet, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    simpleGraphOfPart_simpleGraphEquivConfig_zero, simpleGraphOfPart_simpleGraphEquivConfig_one,
    smul_smul, isingGraphEnergy]; push_cast; rfl

/-- Graph complement commutes with vertex permutations `Equiv.Perm (Fin N)`. -/
theorem permSimpleGraph_compl {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    permSimpleGraph π Gᶜ = (permSimpleGraph π G)ᶜ := by
  ext i j; simp [SimpleGraph.compl_adj, permSimpleGraph_adj, π.symm.injective.ne_iff]

/-- `isingGraphEnergy` is invariant under vertex permutations `Equiv.Perm (Fin N)`. -/
theorem isingGraphEnergy_permSimpleGraph {N : ℕ} (J E₀ E₁ : ℝ) (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ (permSimpleGraph π G) = isingGraphEnergy J E₀ E₁ G := by
  simp [isingGraphEnergy, ← permSimpleGraph_compl, angleCount_permSimpleGraph]

/-- Real cast of `m.choose 2` as `m * (m - 1) / 2`. -/
theorem nat_choose_two_cast (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 := two_mul_choose_two m
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at h2
    have hR : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h2
    push_cast; linarith

private theorem sum_degrees_eq_two_mul_natCard_edgeSet_dec {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] : ∑ v : Fin N, H.degree v = 2 * Nat.card H.edgeSet := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges H, ← SimpleGraph.card_edgeSet,
    Nat.card_eq_fintype_card]

/-- Handshaking sum `∑ v, H.degree v = 2 * Nat.card H.edgeSet` on `SimpleGraph (Fin N)`. -/
theorem sum_degrees_eq_two_mul_natCard_edgeSet {N : ℕ} (H : SimpleGraph (Fin N))
    [∀ v, Fintype (H.neighborSet v)] : ∑ v : Fin N, H.degree v = 2 * Nat.card H.edgeSet := by
  classical
  have h := @sum_degrees_eq_two_mul_natCard_edgeSet_dec N H (Classical.decRel H.Adj)
  convert h

private theorem angleCount_cast_eq_half_sum_sq_sub_edges {N : ℕ} (H : SimpleGraph (Fin N))
    [∀ v, Fintype (H.neighborSet v)] :
    (angleCount H : ℝ) =
      (1 / 2 : ℝ) * (∑ v : Fin N, (H.degree v : ℝ) ^ 2) - (Nat.card H.edgeSet : ℝ) := by
  rw [angleCount_eq_sum_degree H, Nat.cast_sum]
  have hterm : ∀ v : Fin N, ((H.degree v).choose 2 : ℝ) =
      (1 / 2 : ℝ) * (H.degree v : ℝ) ^ 2 - (1 / 2 : ℝ) * (H.degree v : ℝ) := fun v ↦ by
    rw [nat_choose_two_cast]; ring
  simp_rw [hterm]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdeg : (∑ v : Fin N, (H.degree v : ℝ)) = 2 * (Nat.card H.edgeSet : ℝ) := by
    exact_mod_cast sum_degrees_eq_two_mul_natCard_edgeSet H
  rw [hdeg]; ring

/-- Complement angle-count identity for `2 ≤ N` (Section 4.2, Eq. 915). -/
theorem angleCount_compl {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) :
    (angleCount Gᶜ : ℝ) = (angleCount G : ℝ) - 2 * ((N : ℝ) - 2) * (Nat.card G.edgeSet : ℝ) +
      (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
  classical
  have h1 : 1 ≤ N := by omega
  have hterm : ∀ v : Fin N, ((Gᶜ.degree v).choose 2 : ℝ) = ((G.degree v).choose 2 : ℝ) -
      ((N : ℝ) - 2) * (G.degree v : ℝ) + ((N - 1).choose 2 : ℝ) := fun v ↦ by
    have hdeg_le : G.degree v ≤ N - 1 := by
      have hlt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt; omega
    have hd_compl : (Gᶜ.degree v : ℝ) = (N : ℝ) - 1 - (G.degree v : ℝ) := by
      rw [SimpleGraph.degree_compl, Fintype.card_fin, Nat.cast_sub hdeg_le, Nat.cast_sub h1]
      push_cast; ring
    rw [nat_choose_two_cast, nat_choose_two_cast, nat_choose_two_cast, hd_compl, Nat.cast_sub h1]
    push_cast; ring
  rw [angleCount_eq_sum_degree Gᶜ, angleCount_eq_sum_degree G, Nat.cast_sum, Nat.cast_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdeg : (∑ v : Fin N, (G.degree v : ℝ)) = 2 * (Nat.card G.edgeSet : ℝ) := by
    exact_mod_cast sum_degrees_eq_two_mul_natCard_edgeSet G
  rw [hdeg]; ring

/-- First algebraic recasting of the graph Ising energy (Section 4.2, Eq. 915). -/
theorem isingGraphEnergy_recast_first {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G = J * (E₀ + E₁) * (angleCount G : ℝ) -
      2 * J * ((N : ℝ) - 2) * E₁ * (Nat.card G.edgeSet : ℝ) +
      J * (N : ℝ) * ((N - 1).choose 2 : ℝ) * E₁ := by
  rw [isingGraphEnergy, angleCount_compl hN]; ring

/-- Second algebraic recasting of the graph Ising energy (Section 4.2, Eq. 916). -/
theorem isingGraphEnergy_recast_second {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N))
    [∀ v, Fintype (G.neighborSet v)] [∀ v, Fintype (Gᶜ.neighborSet v)] :
    isingGraphEnergy J E₀ E₁ G =
      J * ((E₀ / 2) * (∑ i : Fin N, (G.degree i : ℝ) ^ 2) +
          (E₁ / 2) * (∑ i : Fin N, (Gᶜ.degree i : ℝ) ^ 2)) -
        J * (E₀ * (Nat.card G.edgeSet : ℝ) + E₁ * (Nat.card Gᶜ.edgeSet : ℝ)) := by
  rw [isingGraphEnergy, angleCount_cast_eq_half_sum_sq_sub_edges G,
    angleCount_cast_eq_half_sum_sq_sub_edges Gᶜ]; ring

/-- Free-theory reduction at `E₀ = -E₁` (Section 4.2, line 918). -/
theorem isingGraphEnergy_neg_eq_free {N : ℕ} (hN : 2 ≤ N) (J E₁ : ℝ) (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J (-E₁) E₁ G = -2 * J * ((N : ℝ) - 2) * E₁ * (Nat.card G.edgeSet : ℝ) +
      J * (N : ℝ) * ((N - 1).choose 2 : ℝ) * E₁ := by
  rw [isingGraphEnergy_recast_first hN]; ring

/-- Edge partition identity `Nat.card G.edgeSet + Nat.card Gᶜ.edgeSet = N.choose 2`. -/
theorem natCard_edgeSet_add_compl {N : ℕ} (G : SimpleGraph (Fin N)) :
    Nat.card G.edgeSet + Nat.card Gᶜ.edgeSet = N.choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeSet, ← Finset.card_union_of_disjoint]
  · have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin N)).edgeFinset := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.compl_adj, SimpleGraph.top_adj]
        exact ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun huv ↦ by tauto⟩
    rw [hunion, ← SimpleGraph.card_edgeSet, card_undirEdge]
  · rw [Finset.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v => simp only [SimpleGraph.mem_edgeFinset] at he₁ he₂; exact he₂.2 he₁

private theorem angleCount_add_compl_add_sum_mul {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    angleCount G + angleCount Gᶜ + ∑ v : Fin N, G.degree v * Gᶜ.degree v =
      N * (N - 1).choose 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [angleCount_def]
  · have hterm : ∀ v : Fin N,
        (G.degree v).choose 2 + (Gᶜ.degree v).choose 2 + G.degree v * Gᶜ.degree v =
          (N - 1).choose 2 := fun v ↦ by
      have hdeg_le : G.degree v ≤ N - 1 := by
        have hlt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt; omega
      have hd_compl : (Gᶜ.degree v : ℝ) = (N : ℝ) - 1 - (G.degree v : ℝ) := by
        rw [SimpleGraph.degree_compl, Fintype.card_fin, Nat.cast_sub hdeg_le, Nat.cast_sub hN]
        push_cast; ring
      have hR : (((G.degree v).choose 2 + (Gᶜ.degree v).choose 2 +
          G.degree v * Gᶜ.degree v : ℕ) : ℝ) = ((N - 1).choose 2 : ℝ) := by
        push_cast; rw [nat_choose_two_cast, nat_choose_two_cast, nat_choose_two_cast, hd_compl,
          Nat.cast_sub hN]; push_cast; ring
      exact_mod_cast hR
    have hsum : ∑ v : Fin N, ((G.degree v).choose 2 + (Gᶜ.degree v).choose 2 +
        G.degree v * Gᶜ.degree v) = N * (N - 1).choose 2 := by simp [hterm]
    rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, ← angleCount_eq_sum_degree G,
      ← angleCount_eq_sum_degree Gᶜ] at hsum

/-- Upper bound `angleCount G + angleCount Gᶜ ≤ N * (N - 1).choose 2`. -/
theorem angleCount_add_compl_le {N : ℕ} (G : SimpleGraph (Fin N)) :
    angleCount G + angleCount Gᶜ ≤ N * (N - 1).choose 2 := by
  classical
  have := angleCount_add_compl_add_sum_mul G; omega

/-- Equality `angleCount G + angleCount Gᶜ = N * (N - 1).choose 2` holds iff `G = ⊤ ∨ G = ⊥`. -/
theorem angleCount_add_compl_eq_iff {N : ℕ} (G : SimpleGraph (Fin N)) :
    angleCount G + angleCount Gᶜ = N * (N - 1).choose 2 ↔ G = ⊤ ∨ G = ⊥ := by
  classical
  refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hmul_zero : ∑ v : Fin N, G.degree v * Gᶜ.degree v = 0 := by
    have := angleCount_add_compl_add_sum_mul G; omega
  have hv_or : ∀ v : Fin N, G.degree v = 0 ∨ Gᶜ.degree v = 0 := fun v ↦
    mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hmul_zero v (Finset.mem_univ v))
  have hdeg0 : ∀ {H : SimpleGraph (Fin N)} {v : Fin N} [Fintype (H.neighborSet v)],
      H.degree v = 0 ↔ ∀ w : Fin N, ¬ H.Adj v w := fun {H} {v} _ ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]; simp [SimpleGraph.mem_neighborFinset]
  by_cases hex : ∃ v₀ : Fin N, Gᶜ.degree v₀ = 0
  · left; rcases hex with ⟨v₀, hv₀⟩
    have hv₀_adj : ∀ w : Fin N, w ≠ v₀ → G.Adj v₀ w := fun w hw ↦ by
      have hnot := hdeg0.mp hv₀ w; rw [SimpleGraph.compl_adj] at hnot; tauto
    ext u w; simp only [SimpleGraph.top_adj]; refine ⟨G.ne_of_adj, fun huw ↦ ?_⟩
    by_cases huv₀ : u = v₀
    · subst huv₀; exact hv₀_adj w huw.symm
    · have hu_ne : G.degree u ≠ 0 := fun h0 ↦ hdeg0.mp h0 v₀ (hv₀_adj u huv₀).symm
      have hnot := hdeg0.mp ((hv_or u).resolve_left hu_ne) w
      rw [SimpleGraph.compl_adj] at hnot; tauto
  · right; push Not at hex; ext u w; simp only [SimpleGraph.bot_adj, iff_false]
    exact hdeg0.mp ((hv_or u).resolve_right (hex u)) w

/-- Ising energy of `K_N = ⊤` is `J E₀ N C(N - 1, 2)`. -/
@[simp]
theorem isingGraphEnergy_top {N : ℕ} (J E₀ E₁ : ℝ) :
    isingGraphEnergy J E₀ E₁ (⊤ : SimpleGraph (Fin N)) =
      J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
  simp only [isingGraphEnergy, angleCount_top, compl_top, angleCount_bot, Nat.cast_mul,
    Nat.cast_zero, mul_zero, add_zero]; ring

/-- Ising energy of `⊥` is `J E₁ N C(N - 1, 2)`. -/
@[simp]
theorem isingGraphEnergy_bot {N : ℕ} (J E₀ E₁ : ℝ) :
    isingGraphEnergy J E₀ E₁ (⊥ : SimpleGraph (Fin N)) =
      J * E₁ * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
  simp only [isingGraphEnergy, angleCount_bot, compl_bot, angleCount_top, Nat.cast_mul,
    Nat.cast_zero, mul_zero, zero_add]; ring

/-- Fig. 6 (Left, `IsingHamiltonianDemo.pdf`, line 745): in `K_5`, the edge `e₀ = {0, 1}` has
`6` adjacent edges in `L(K_5)` and `3` non-adjacent edges distinct from `e₀`. -/
theorem fig6_five_neighbor_edge_count :
    let e₀ : UndirEdge 5 := ⟨s(0, 1), by decide⟩
    Nat.card {e : UndirEdge 5 // (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e₀ e} = 6 ∧
    Nat.card {e : UndirEdge 5 // e ≠ e₀ ∧ ¬ (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e₀ e} = 3 := by
  intro e₀
  let f : {p : Fin 5 × Fin 5 // p.1 < p.2} → UndirEdge 5 :=
    fun p ↦ ⟨s(p.1.1, p.1.2), by simp [ne_of_lt p.2]⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
      have hs := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (lt_asymm h₁ h₂).elim
    · rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using hs
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨⟨(a, b), hlt⟩, rfl⟩
        · exact (hab rfl).elim
        · exact ⟨⟨(b, a), hgt⟩, Subtype.ext Sym2.eq_swap⟩
  let eqv := Equiv.ofBijective f hf_bij
  have hadj_iff : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
      (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e₀ (eqv p) ↔
        s((0 : Fin 5), 1) ≠ s(p.1.1, p.1.2) ∧
          ((0 : Fin 5) ∈ s(p.1.1, p.1.2) ∨ (1 : Fin 5) ∈ s(p.1.1, p.1.2)) := fun p ↦ by
    change (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e₀ (f p) ↔ _
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, v, hv₀, hv⟩
      have hne_s : s((0 : Fin 5), 1) ≠ s(p.1.1, p.1.2) := fun h ↦ hne (Subtype.ext h)
      have hv01 : v = 0 ∨ v = 1 := by simpa [e₀, Sym2.mem_iff] using hv₀
      have hv' : v ∈ s(p.1.1, p.1.2) := hv
      refine ⟨hne_s, ?_⟩
      rcases hv01 with rfl | rfl
      · exact Or.inl hv'
      · exact Or.inr hv'
    · rintro ⟨hne_s, hmem⟩
      refine ⟨fun h ↦ hne_s (congrArg Subtype.val h), ?_⟩
      rcases hmem with h0 | h1
      · exact ⟨0, by simp [e₀], h0⟩
      · exact ⟨1, by simp [e₀], h1⟩
  have hne_iff : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
      eqv p ≠ e₀ ↔ s((0 : Fin 5), 1) ≠ s(p.1.1, p.1.2) := fun p ↦ by
    change f p ≠ e₀ ↔ _
    rw [ne_comm, ne_eq, ne_eq, Subtype.ext_iff]
  have h6 : Nat.card {e : UndirEdge 5 // (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e₀ e} = 6 := by
    have hcard : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2 ∧
        s((0 : Fin 5), 1) ≠ s(p.1, p.2) ∧
        ((0 : Fin 5) ∈ s(p.1, p.2) ∨ (1 : Fin 5) ∈ s(p.1, p.2))} = 6 := by decide
    refine (Nat.card_congr ?_).trans (Nat.card_eq_fintype_card.trans hcard)
    exact
      { toFun := fun ⟨e, he⟩ ↦
          ⟨(eqv.symm e).1, (eqv.symm e).2, (hadj_iff (eqv.symm e)).mp (by simpa using he)⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨eqv ⟨p, hp.1⟩, (hadj_iff ⟨p, hp.1⟩).mpr hp.2⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (eqv.apply_symm_apply e)
        right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by simp) }
  have h3 : Nat.card {e : UndirEdge 5 //
      e ≠ e₀ ∧ ¬ (⊤ : SimpleGraph (Fin 5)).lineGraph.Adj e₀ e} = 3 := by
    have hcard : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2 ∧
        s((0 : Fin 5), 1) ≠ s(p.1, p.2) ∧
        ¬ (s((0 : Fin 5), 1) ≠ s(p.1, p.2) ∧
            ((0 : Fin 5) ∈ s(p.1, p.2) ∨ (1 : Fin 5) ∈ s(p.1, p.2)))} = 3 := by decide
    refine (Nat.card_congr ?_).trans (Nat.card_eq_fintype_card.trans hcard)
    exact
      { toFun := fun ⟨e, he⟩ ↦
          ⟨(eqv.symm e).1, (eqv.symm e).2,
            (hne_iff (eqv.symm e)).mp (by simpa using he.1),
            fun h ↦ he.2 (by simpa using (hadj_iff (eqv.symm e)).mpr h)⟩
        invFun := fun ⟨p, hp⟩ ↦
          ⟨eqv ⟨p, hp.1⟩, (hne_iff ⟨p, hp.1⟩).mpr hp.2.1,
            fun h ↦ hp.2.2 ((hadj_iff ⟨p, hp.1⟩).mp h)⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (eqv.apply_symm_apply e)
        right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by simp) }
  exact ⟨h6, h3⟩

end Papers.arxiv_2509_08296
