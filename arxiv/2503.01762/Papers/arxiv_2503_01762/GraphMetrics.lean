module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Nzongani, Andrea Simonetto, Giuseppe Di
   Molfetta, "Non-unitary enhanced transfer efficiency in quantum walk search on complex
   networks", arXiv:2503.01762, https://arxiv.org/abs/2503.01762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree
public import Papers.arxiv_2503_01762.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Global and Local Graph Metrics for SQWS Topologies (Table 1)

This module formalizes the global density, normalized degree centrality, and eccentricity metrics
reported in Section III.A and Table 1 (`main.tex:238-275`) of Nzongani, Simonetto, and Di Molfetta
(`arXiv:2503.01762`), reusing canonical graph families and eccentricity theorems from `Mathlib`,
`TauCeti`, `PaperLib.Combinatorics.VertexSpan.Metric`, and
`PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`.

## Main results

- `graphDensity_eq_normalizedDegreeCentrality_of_isRegular`,
  `IsVertexTransitive.graphDensity_eq_normalizedDegreeCentrality`:
  every regular (and hence every vertex-transitive) graph has equal global density and normalized
  degree centrality (`main.tex:244`, repaired statement).
- `vertexTransitive_density_ne_eccent_counterexample`:
  explicit disproof on $C_4$ and Table 1's own instance $C_{64}$ of the literal prose claim at
  `main.tex:244` that *"density and eccentricity are equal quantities for vertex transitive
  graphs"*.
- Exact density, degree centrality, and eccentricity formulas for Table 1's standard graph
  families: Complete $K_N$, Cycle $C_N$ (`eccent_cycleGraph_eq`), $d$-Hypercube $Q_d$
  (`eccent_hypercubeGraph_eq`), Star $S_{N-1}$, Wheel $W_{m+1}$, Perfect Binary Tree $PBT_d$
  (`eccent_perfectBinaryTree_eq`), Path $P_N$ (`eccent_pathGraph_zero`), and 2D Square Grid
  $G_{s \times s}$.
-/

open Finset SimpleGraph

namespace Papers.arxiv_2503_01762

public section

section RegularAndVertexTransitive

variable {V : Type*} [Fintype V]

/-- For any $k$-regular finite graph, global density equals normalized degree centrality at every
vertex (`main.tex:244`, Table 1). -/
theorem graphDensity_eq_normalizedDegreeCentrality_of_isRegular
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (v : V) :
    graphDensity G = normalizedDegreeCentrality G v := by
  rw [graphDensity_eq, normalizedDegreeCentrality_eq]
  have hhand : (2 * G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
    have hnat : ∑ u : V, G.degree u = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : V, G.degree u = Fintype.card V * k := by
      simp [hreg.degree_eq]
    have hEq : 2 * G.edgeFinset.card = Fintype.card V * k := hnat.symm.trans hsum
    exact_mod_cast hEq
  rw [hhand, hreg v]
  have hN : (Fintype.card V : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)).ne'
  rw [mul_div_mul_left _ _ hN]

/-- Every automorphism of a simple graph preserves vertex degrees. -/
theorem degree_aut_eq {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G ≃g G) (v : V) :
    G.degree (φ v) = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    have h : G.Adj (φ.symm (φ v)) (φ.symm w) := φ.symm.map_rel_iff.mpr hw
    simpa using h
  · intro w₁ _ w₂ _ h; exact φ.symm.injective h
  · intro u hu
    refine ⟨φ u, ?_, φ.symm_apply_apply u⟩
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact φ.map_rel_iff.mpr hu

/-- All vertices of a vertex-transitive graph have the same degree. -/
theorem IsVertexTransitive.degree_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvt : IsVertexTransitive G) (u v : V) :
    G.degree u = G.degree v := by
  rw [isVertexTransitive_iff] at hvt
  obtain ⟨φ, hφ⟩ := hvt u v
  rw [← hφ, degree_aut_eq φ u]

/-- **Repaired Vertex-Transitivity Metric Identity (`main.tex:244`)**: For every vertex-transitive
finite graph $G$ and every vertex $v$, global density equals normalized degree centrality
(`graphDensity G = normalizedDegreeCentrality G v`). -/
theorem IsVertexTransitive.graphDensity_eq_normalizedDegreeCentrality
    {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : IsVertexTransitive G) (v : V) :
    graphDensity G = normalizedDegreeCentrality G v :=
  graphDensity_eq_normalizedDegreeCentrality_of_isRegular
    (fun u ↦ hvt.degree_eq u v) v

/-- Every complete graph is vertex-transitive (`main.tex:238`). -/
theorem isVertexTransitive_top (V : Type*) :
    IsVertexTransitive (⊤ : SimpleGraph V) := by
  classical
  rw [isVertexTransitive_iff]
  intro u v
  refine ⟨⟨Equiv.swap u v, ?_⟩, Equiv.swap_apply_left u v⟩
  intro a b
  simp [(Equiv.swap u v).injective.ne_iff]

/-- Every cycle graph $C_N$ is vertex-transitive (`main.tex:238`). -/
theorem isVertexTransitive_cycleGraph (N : ℕ) :
    IsVertexTransitive (SimpleGraph.cycleGraph N) := by
  rw [isVertexTransitive_iff]
  intro u v
  cases N with
  | zero => exact u.elim0
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    let d : Fin (m + 1) := v - u
    refine ⟨⟨Equiv.addRight d, ?_⟩, ?_⟩
    · intro a b
      simp only [Equiv.coe_addRight, SimpleGraph.cycleGraph_adj']
      have h1 : (a + d) - (b + d) = a - b := by abel
      have h2 : (b + d) - (a + d) = b - a := by abel
      rw [h1, h2]
    · change u + (v - u) = v
      abel

/-- Every $d$-dimensional hypercube $Q_d$ is vertex-transitive (`main.tex:238`). -/
theorem isVertexTransitive_hypercubeGraph (d : ℕ) :
    IsVertexTransitive (SimpleGraph.hypercubeGraph d) := by
  rw [isVertexTransitive_iff]
  intro u v
  let mask : Fin d → Bool := fun i ↦ xor (u i) (v i)
  let f : (Fin d → Bool) → (Fin d → Bool) := fun x i ↦ xor (x i) (mask i)
  have hf_inv : ∀ x, f (f x) = x := by
    intro x; ext i; simp only [f, mask]
    cases x i <;> cases u i <;> cases v i <;> rfl
  let e : (Fin d → Bool) ≃ (Fin d → Bool) := ⟨f, f, hf_inv, hf_inv⟩
  refine ⟨⟨e, ?_⟩, ?_⟩
  · intro x y
    simp only [SimpleGraph.hypercubeGraph_adj, e, Equiv.coe_fn_mk, f]
    have hne : ∀ i : Fin d, (xor (x i) (mask i) ≠ xor (y i) (mask i)) ↔ x i ≠ y i := by
      intro i; cases x i <;> cases y i <;> cases mask i <;> decide
    have heq : ∀ j : Fin d, (xor (x j) (mask j) = xor (y j) (mask j)) ↔ x j = y j := by
      intro j; cases x j <;> cases y j <;> cases mask j <;> decide
    simp only [hne, heq]
  · ext i
    simp only [RelIso.coe_fn_mk, e, Equiv.coe_fn_mk, f, mask]
    cases u i <;> cases v i <;> rfl

end RegularAndVertexTransitive

section StandardFamilies

/-- Every vertex of $K_N$ (`N ≥ 2`) has degree $N - 1$. -/
theorem degree_complete {N : ℕ} (v : Fin N) :
    (⊤ : SimpleGraph (Fin N)).degree v = N - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (⊤ : SimpleGraph (Fin N)).neighborFinset v = Finset.univ.erase v := by
    ext u; simp [Finset.mem_erase, eq_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Global density of the complete graph $K_N$ (`N ≥ 2`) equals $1$ (`main.tex:244, 255`). -/
theorem graphDensity_complete {N : ℕ} (hN : 2 ≤ N) :
    graphDensity (⊤ : SimpleGraph (Fin N)) = 1 := by
  rw [graphDensity_eq_normalizedDegreeCentrality_of_isRegular
    (fun v ↦ degree_complete v) ⟨0, by omega⟩, normalizedDegreeCentrality_eq,
    degree_complete, Fintype.card_fin]
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, div_self hpos.ne']

/-- Normalized degree centrality of every vertex in $K_N$ (`N ≥ 2`) equals $1$
(`main.tex:255`). -/
theorem normalizedDegreeCentrality_complete {N : ℕ} (hN : 2 ≤ N) (v : Fin N) :
    normalizedDegreeCentrality (⊤ : SimpleGraph (Fin N)) v = 1 := by
  rw [← (isVertexTransitive_top (Fin N)).graphDensity_eq_normalizedDegreeCentrality v]
  exact graphDensity_complete hN

/-- Eccentricity of every vertex in $K_N$ (`N ≥ 2`) equals $1$ (`main.tex:255`). -/
theorem eccent_complete {N : ℕ} (hN : 2 ≤ N) (v : Fin N) :
    (⊤ : SimpleGraph (Fin N)).eccent v = 1 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have huniv : (⊤ : SimpleGraph (Fin N)).IsUniversal v := fun u huv ↦ huv
  exact huniv.eccent_eq_one

/-- Every vertex of the cycle graph $C_N$ (`N ≥ 3`) has degree $2$ (`main.tex:256`). -/
theorem degree_cycleGraph {N : ℕ} (hN : 3 ≤ N) (v : Fin N) :
    (SimpleGraph.cycleGraph N).degree v = 2 := by
  have : NeZero N := ⟨by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.cycleGraph N).neighborFinset v = {v + 1, v - 1} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact Or.inl h
      · exact Or.inr (eq_sub_of_add_eq h.symm)
    · rintro (rfl | rfl)
      · exact TauCeti.cycleGraph_adj_add_one hN v
      · have h := TauCeti.cycleGraph_adj_add_one hN (v - 1)
        simpa [sub_add_cancel] using h.symm
  rw [hset, Finset.card_pair]
  intro heq
  have h2 : (1 : Fin N) + 1 = 0 := by
    calc
      (1 : Fin N) + 1 = (v + 1) - (v - 1) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hval := congrArg Fin.val h2
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < N),
    Nat.mod_eq_of_lt (by omega : 2 < N)] at hval

/-- Normalized degree centrality of every vertex in $C_N$ (`N ≥ 3`) equals $2 / (N - 1)$
(`main.tex:256`). -/
theorem normalizedDegreeCentrality_cycleGraph {N : ℕ} (hN : 3 ≤ N) (v : Fin N) :
    normalizedDegreeCentrality (SimpleGraph.cycleGraph N) v = 2 / ((N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_cycleGraph hN v, Fintype.card_fin]
  norm_num

/-- Global density of $C_N$ (`N ≥ 3`) equals $2 / (N - 1)$ (`main.tex:256`). -/
theorem graphDensity_cycleGraph {N : ℕ} (hN : 3 ≤ N) :
    graphDensity (SimpleGraph.cycleGraph N) = 2 / ((N : ℝ) - 1) := by
  rw [(isVertexTransitive_cycleGraph N).graphDensity_eq_normalizedDegreeCentrality ⟨0, by omega⟩]
  exact normalizedDegreeCentrality_cycleGraph hN _

/-- Eccentricity of every vertex in $C_N$ equals $\lfloor N / 2 \rfloor$ (`main.tex:256`),
recalled directly from `PaperLib.Combinatorics.VertexSpan.Metric`. -/
theorem eccent_cycleGraph_eq (N : ℕ) (v : Fin N) :
    (SimpleGraph.cycleGraph N).eccent v = ↑(N / 2) :=
  SimpleGraph.eccent_cycleGraph v

/-- **Disproof of Literal `main.tex:244`**: The prose sentence at `main.tex:244` asserts that
*"density and eccentricity are equal quantities for vertex transitive graphs"*. This is false:
both the 4-cycle $C_4$ (`density = 2/3`, `eccentricity = 2`) and Table 1's own 64-cycle $C_{64}$
(`density = 2/63`, `eccentricity = 32`) are vertex-transitive graphs whose global density strictly
differs from their vertex eccentricity (while equaling normalized degree centrality). -/
theorem vertexTransitive_density_ne_eccent_counterexample :
    (IsVertexTransitive (SimpleGraph.cycleGraph 4) ∧
      graphDensity (SimpleGraph.cycleGraph 4) = 2 / 3 ∧
      ((SimpleGraph.cycleGraph 4).eccent 0).toNat = 2 ∧
      graphDensity (SimpleGraph.cycleGraph 4) ≠
        (((SimpleGraph.cycleGraph 4).eccent 0).toNat : ℝ)) ∧
    (IsVertexTransitive (SimpleGraph.cycleGraph 64) ∧
      graphDensity (SimpleGraph.cycleGraph 64) = 2 / 63 ∧
      normalizedDegreeCentrality (SimpleGraph.cycleGraph 64) 0 = 2 / 63 ∧
      ((SimpleGraph.cycleGraph 64).eccent 0).toNat = 32 ∧
      graphDensity (SimpleGraph.cycleGraph 64) ≠
        (((SimpleGraph.cycleGraph 64).eccent 0).toNat : ℝ)) := by
  have h4d : graphDensity (SimpleGraph.cycleGraph 4) = 2 / 3 := by
    rw [graphDensity_cycleGraph (by omega)]; norm_num
  have h4e : ((SimpleGraph.cycleGraph 4).eccent 0).toNat = 2 := by
    rw [eccent_cycleGraph_eq]; rfl
  have h64d : graphDensity (SimpleGraph.cycleGraph 64) = 2 / 63 := by
    rw [graphDensity_cycleGraph (by omega)]; norm_num
  have h64c : normalizedDegreeCentrality (SimpleGraph.cycleGraph 64) 0 = 2 / 63 := by
    rw [normalizedDegreeCentrality_cycleGraph (by omega)]; norm_num
  have h64e : ((SimpleGraph.cycleGraph 64).eccent 0).toNat = 32 := by
    rw [eccent_cycleGraph_eq]; rfl
  refine ⟨⟨isVertexTransitive_cycleGraph 4, h4d, h4e, ?_⟩,
    ⟨isVertexTransitive_cycleGraph 64, h64d, h64c, h64e, ?_⟩⟩
  · rw [h4d, h4e]; norm_num
  · rw [h64d, h64e]; norm_num

/-- Every vertex of the $d$-hypercube $Q_d$ has degree $d$ (`main.tex:257`). -/
theorem degree_hypercubeGraph (d : ℕ) (x : Fin d → Bool) :
    (SimpleGraph.hypercubeGraph d).degree x = d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let flip : Fin d → (Fin d → Bool) := fun i j ↦ if j = i then !x i else x j
  have hbij : ((SimpleGraph.hypercubeGraph d).neighborFinset x).card =
      (Finset.univ : Finset (Fin d)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ flip i) ?_ ?_ ?_
    · intro i _
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.hypercubeGraph_adj]
      refine ⟨i, ?_, fun j hj ↦ by simp [flip, hj]⟩
      simp only [flip, ↓reduceIte]
      cases x i <;> decide
    · intro i₁ _ i₂ _ h
      by_contra hne
      have h1 := congrFun h i₁
      simp only [flip, ↓reduceIte, hne] at h1
      cases x i₁ <;> simp at h1
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.hypercubeGraph_adj] at hy
      obtain ⟨i, hxi, hrest⟩ := hy
      refine ⟨i, Finset.mem_univ i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [flip, ↓reduceIte]
        cases hx : x j <;> cases hyj : y j <;> simp_all
      · simp [flip, hji, hrest j hji]
  rw [hbij]
  simp

/-- Normalized degree centrality of every vertex in $Q_d$ equals $d / (2^d - 1)$
(`main.tex:257`). -/
theorem normalizedDegreeCentrality_hypercubeGraph (d : ℕ) (x : Fin d → Bool) :
    normalizedDegreeCentrality (SimpleGraph.hypercubeGraph d) x =
      (d : ℝ) / ((2 : ℝ) ^ d - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_hypercubeGraph d x]
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [hcard]
  push_cast
  rfl

/-- Global density of $Q_d$ equals $d / (2^d - 1)$ (`main.tex:257`). -/
theorem graphDensity_hypercubeGraph (d : ℕ) :
    graphDensity (SimpleGraph.hypercubeGraph d) = (d : ℝ) / ((2 : ℝ) ^ d - 1) := by
  rw [(isVertexTransitive_hypercubeGraph d).graphDensity_eq_normalizedDegreeCentrality
    (fun _ ↦ false)]
  exact normalizedDegreeCentrality_hypercubeGraph d _

/-- Eccentricity of every vertex in $Q_d$ equals $d$ (`main.tex:257`), recalled directly from
`PaperLib.Combinatorics.VertexSpan.Metric`. -/
theorem eccent_hypercubeGraph_eq (d : ℕ) (x : Fin d → Bool) :
    (SimpleGraph.hypercubeGraph d).eccent x = d :=
  SimpleGraph.eccent_hypercubeGraph d x

/-- Center degree in the star graph $S_{N-1}$ equals $N - 1$ (`main.tex:261`). -/
theorem degree_starGraph_center {N : ℕ} (r : Fin N) :
    (SimpleGraph.starGraph r).degree r = N - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.starGraph r).neighborFinset r = Finset.univ.erase r := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_erase, eq_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]

/-- Leaf/border degree in the star graph $S_{N-1}$ equals $1$ (`main.tex:262`). -/
theorem degree_starGraph_border {N : ℕ} {r v : Fin N} (hv : v ≠ r) :
    (SimpleGraph.starGraph r).degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.starGraph r).neighborFinset v = {r} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hvr | hwr⟩
      · exact (hv hvr).elim
      · exact hwr
    · rintro rfl; exact ⟨hv, Or.inr rfl⟩
  rw [hset, Finset.card_singleton]

/-- Global density of the star graph $S_{N-1}$ (`N ≥ 2`) equals $2 / N$ (`main.tex:261`). -/
theorem graphDensity_starGraph {N : ℕ} (hN : 2 ≤ N) (r : Fin N) :
    graphDensity (SimpleGraph.starGraph r) = 2 / (N : ℝ) := by
  rw [graphDensity_eq, Fintype.card_fin]
  have h2E : 2 * (SimpleGraph.starGraph r).edgeFinset.card = 2 * (N - 1) := by
    rw [← (SimpleGraph.starGraph r).sum_degrees_eq_twice_card_edges]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), degree_starGraph_center r]
    have hrest : ∑ v ∈ Finset.univ.erase r, (SimpleGraph.starGraph r).degree v = N - 1 := by
      have h1 : ∑ v ∈ Finset.univ.erase r, (SimpleGraph.starGraph r).degree v =
          ∑ _ ∈ Finset.univ.erase r, (1 : ℕ) :=
        Finset.sum_congr rfl fun v hv ↦ degree_starGraph_border (Finset.mem_erase.mp hv).1
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  have h2E_R : (2 * ((SimpleGraph.starGraph r).edgeFinset.card : ℝ)) = 2 * ((N : ℝ) - 1) := by
    have h : (2 * (SimpleGraph.starGraph r).edgeFinset.card : ℝ) = (2 * (N - 1) : ℕ) := by
      exact_mod_cast h2E
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
    exact h
  rw [h2E_R]
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp [hNm1, hN0]

/-- Center normalized degree centrality of $S_{N-1}$ (`N ≥ 2`) equals $1$ (`main.tex:261`). -/
theorem normalizedDegreeCentrality_starGraph_center {N : ℕ} (hN : 2 ≤ N) (r : Fin N) :
    normalizedDegreeCentrality (SimpleGraph.starGraph r) r = 1 := by
  rw [normalizedDegreeCentrality_eq, degree_starGraph_center r, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact div_self hNm1

/-- Border normalized degree centrality of $S_{N-1}$ equals $1 / (N - 1)$ (`main.tex:262`). -/
theorem normalizedDegreeCentrality_starGraph_border {N : ℕ} {r v : Fin N} (hv : v ≠ r) :
    normalizedDegreeCentrality (SimpleGraph.starGraph r) v = 1 / ((N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_starGraph_border hv, Fintype.card_fin, Nat.cast_one]

/-- Center eccentricity of $S_{N-1}$ (`N ≥ 2`) equals $1$ (`main.tex:261`). -/
theorem eccent_starGraph_center {N : ℕ} (hN : 2 ≤ N) (r : Fin N) :
    (SimpleGraph.starGraph r).eccent r = 1 := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have huniv : (SimpleGraph.starGraph r).IsUniversal r := fun u hu ↦
    SimpleGraph.starGraph_adj.mpr ⟨hu, Or.inl rfl⟩
  exact huniv.eccent_eq_one

/-- Border eccentricity of $S_{N-1}$ (`N ≥ 3`) equals $2$ (`main.tex:262`). -/
theorem eccent_starGraph_border {N : ℕ} (hN : 3 ≤ N) {r v : Fin N} (hv : v ≠ r) :
    (SimpleGraph.starGraph r).eccent v = 2 := by
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro u
    by_cases hur : u = r
    · subst hur
      have hadj : (SimpleGraph.starGraph u).Adj v u :=
        SimpleGraph.starGraph_adj.mpr ⟨hv, Or.inr rfl⟩
      calc
        (SimpleGraph.starGraph u).edist v u ≤ 1 :=
          SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
        _ ≤ 2 := by norm_num
    · by_cases huv : u = v
      · subst huv; simp
      · have h1 : (SimpleGraph.starGraph r).Adj v r :=
          SimpleGraph.starGraph_adj.mpr ⟨hv, Or.inr rfl⟩
        have h2 : (SimpleGraph.starGraph r).Adj r u :=
          SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hur, Or.inl rfl⟩
        exact SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
  · have hex : ∃ w : Fin N, w ≠ r ∧ w ≠ v := by
      have hcard : ({r, v} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      have hlt : ({r, v} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw.1, hw.2⟩
    obtain ⟨w, hwr, hwv⟩ := hex
    refine le_iSup_of_le w ?_
    have hnot_adj : ¬(SimpleGraph.starGraph r).Adj v w := by
      rw [SimpleGraph.starGraph_adj]
      rintro ⟨_, h | h⟩
      · exact hv h
      · exact hwr h
    have hne : v ≠ w := Ne.symm hwv
    have hgt1 : 1 < (SimpleGraph.starGraph r).edist v w := by
      by_contra hle
      push Not at hle
      have hle1 : (SimpleGraph.starGraph r).edist v w ≤ 1 := hle
      rcases eq_or_lt_of_le hle1 with h1 | h0
      · exact hnot_adj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
      · have hzero : (SimpleGraph.starGraph r).edist v w = 0 := by
          cases hd : (SimpleGraph.starGraph r).edist v w with
          | top => rw [hd] at h0; exact (not_lt_of_ge le_top h0).elim
          | coe k =>
            rw [hd] at h0
            have hk : k < 1 := by exact_mod_cast h0
            have hk0 : k = 0 := by omega
            simp [hk0]
        exact hne (SimpleGraph.edist_eq_zero_iff.mp hzero)
    exact Order.add_one_le_of_lt hgt1

/-- Center degree in the wheel graph $W_{m+1}$ (`wheelGraph m`) equals $m$ (`main.tex:263`). -/
theorem degree_wheelGraph_center (m : ℕ) :
    (SimpleGraph.wheelGraph m).degree none = m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.wheelGraph m).neighborFinset none = Finset.univ.erase none := by
    ext x
    cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.wheelGraph_adj]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ none), Finset.card_univ,
    Fintype.card_option, Fintype.card_fin]
  omega

/-- Rim/border degree in the wheel graph $W_{m+1}$ (`m ≥ 3`) equals $3$ (`main.tex:264`). -/
theorem degree_wheelGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (SimpleGraph.wheelGraph m).degree (some i) = 3 := by
  have : NeZero m := ⟨by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.wheelGraph m).neighborFinset (some i) =
      {none, some (i + 1), some (i - 1)} := by
    ext x
    cases x with
    | none => simp [SimpleGraph.mem_neighborFinset, SimpleGraph.wheelGraph_adj]
    | some j =>
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.wheelGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Option.some.injEq, reduceCtorEq, false_or]
      constructor
      · intro hadj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · exact Or.inl h
        · exact Or.inr (eq_sub_of_add_eq h.symm)
      · rintro (rfl | rfl)
        · exact TauCeti.cycleGraph_adj_add_one hm i
        · have h := TauCeti.cycleGraph_adj_add_one hm (i - 1)
          simpa [sub_add_cancel] using h.symm
  have hne : i + 1 ≠ i - 1 := by
    intro heq
    have h2 : (1 : Fin m) + 1 = 0 := by
      calc (1 : Fin m) + 1 = (i + 1) - (i - 1) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hval := congrArg Fin.val h2
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : 2 < m)] at hval
  rw [hset, Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by intro h; exact hne (Option.some.inj h))]

/-- Global density of the wheel graph $W_{m+1}$ (`m ≥ 3`, $N = m + 1$) equals $4 / (m + 1)$
(`main.tex:263`). -/
theorem graphDensity_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    graphDensity (SimpleGraph.wheelGraph m) = 4 / ((m : ℝ) + 1) := by
  rw [graphDensity_eq, Fintype.card_option, Fintype.card_fin]
  have h2E : 2 * (SimpleGraph.wheelGraph m).edgeFinset.card = 4 * m := by
    rw [← (SimpleGraph.wheelGraph m).sum_degrees_eq_twice_card_edges, Fintype.sum_option,
      degree_wheelGraph_center m]
    have hrim : ∑ i : Fin m, (SimpleGraph.wheelGraph m).degree (some i) = 3 * m := by
      have h3 : ∑ i : Fin m, (SimpleGraph.wheelGraph m).degree (some i) = ∑ _ : Fin m, (3 : ℕ) :=
        Finset.sum_congr rfl fun i _ ↦ degree_wheelGraph_rim hm i
      rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  have h2E_R : (2 * ((SimpleGraph.wheelGraph m).edgeFinset.card : ℝ)) = 4 * (m : ℝ) := by
    exact_mod_cast h2E
  rw [h2E_R, Nat.cast_add, Nat.cast_one]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm0, hm1]
  ring

/-- Center normalized degree centrality of $W_{m+1}$ (`m ≥ 1`) equals $1$ (`main.tex:263`). -/
theorem normalizedDegreeCentrality_wheelGraph_center {m : ℕ} (hm : 1 ≤ m) :
    normalizedDegreeCentrality (SimpleGraph.wheelGraph m) none = 1 := by
  rw [normalizedDegreeCentrality_eq, degree_wheelGraph_center m, Fintype.card_option,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  exact div_self hm0

/-- Rim normalized degree centrality of $W_{m+1}$ (`m ≥ 3`) equals $3 / m$ (`main.tex:264`). -/
theorem normalizedDegreeCentrality_wheelGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    normalizedDegreeCentrality (SimpleGraph.wheelGraph m) (some i) = 3 / (m : ℝ) := by
  rw [normalizedDegreeCentrality_eq, degree_wheelGraph_rim hm i, Fintype.card_option,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  norm_num

/-- Center eccentricity of $W_{m+1}$ (`m ≥ 1`) equals $1$ (`main.tex:263`). -/
theorem eccent_wheelGraph_center {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.wheelGraph m).eccent none = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact (SimpleGraph.isUniversal_wheelGraph_none m).eccent_eq_one

/-- Rim eccentricity of $W_{m+1}$ (`m ≥ 4`) equals $2$ (`main.tex:264`). -/
theorem eccent_wheelGraph_rim {m : ℕ} (hm : 4 ≤ m) (i : Fin m) :
    (SimpleGraph.wheelGraph m).eccent (some i) = 2 := by
  have : NeZero m := ⟨by omega⟩
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro x
    cases x with
    | none =>
      have hadj : (SimpleGraph.wheelGraph m).Adj (some i) none := by
        simp [SimpleGraph.wheelGraph_adj]
      calc
        (SimpleGraph.wheelGraph m).edist (some i) none ≤ 1 :=
          SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
        _ ≤ 2 := by norm_num
    | some j =>
      have h1 : (SimpleGraph.wheelGraph m).Adj (some i) none := by
        simp [SimpleGraph.wheelGraph_adj]
      have h2 : (SimpleGraph.wheelGraph m).Adj none (some j) := by
        simp [SimpleGraph.wheelGraph_adj]
      exact SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
  · refine le_iSup_of_le (some (i + 2)) ?_
    have hnot_adj : ¬(SimpleGraph.wheelGraph m).Adj (some i) (some (i + 2)) := by
      simp only [SimpleGraph.wheelGraph_adj, SimpleGraph.cycleGraph_adj']
      push Not
      have h1 : ((i + 2) - i).val = 2 := by
        have h : (i + 2) - i = (2 : Fin m) := by abel
        rw [h]; simp [Nat.mod_eq_of_lt (by omega : 2 < m)]
      have h2 : (i - (i + 2)).val = m - 2 := by
        have h : i - (i + 2) = -(2 : Fin m) := by abel
        rw [h, Fin.val_neg']
        have h2val : (2 : Fin m).val = 2 := by
          simp [Nat.mod_eq_of_lt (by omega : 2 < m)]
        rw [h2val, Nat.mod_eq_of_lt (by omega : m - 2 < m)]
      constructor <;> omega
    have hne : (some i : Option (Fin m)) ≠ some (i + 2) := by
      intro h
      have hi := Option.some.inj h
      have h0 : (2 : Fin m) = 0 := by
        calc (2 : Fin m) = (i + 2) - i := by abel
          _ = 0 := sub_eq_zero.mpr hi.symm
      have hv := congrArg Fin.val h0
      simp [Nat.mod_eq_of_lt (by omega : 2 < m)] at hv
    have hgt1 : 1 < (SimpleGraph.wheelGraph m).edist (some i) (some (i + 2)) := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with h1 | h0
      · exact hnot_adj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
      · have hzero : (SimpleGraph.wheelGraph m).edist (some i) (some (i + 2)) = 0 := by
          cases hd : (SimpleGraph.wheelGraph m).edist (some i) (some (i + 2)) with
          | top => rw [hd] at h0; exact (not_lt_of_ge le_top h0).elim
          | coe k =>
            rw [hd] at h0
            have hk : k < 1 := by exact_mod_cast h0
            have hk0 : k = 0 := by omega
            simp [hk0]
        exact hne (SimpleGraph.edist_eq_zero_iff.mp hzero)
    exact Order.add_one_le_of_lt hgt1

/-- Global density of the perfect binary tree $PBT_d$ (`d ≥ 1`, size $N = 2^{d+1} - 1$) equals
$2 / (2^{d+1} - 1)$ (`main.tex:265`). -/
theorem graphDensity_perfectBinaryTree {d : ℕ} (hd : 1 ≤ d) :
    graphDensity (SimpleGraph.perfectBinaryTree d) = 2 / ((2 : ℝ) ^ (d + 1) - 1) := by
  rw [graphDensity_eq, SimpleGraph.card_edgeFinset_perfectBinaryTree,
    SimpleGraph.card_perfectBinaryTreeVertex]
  have hpow : 4 ≤ 2 ^ (d + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : ((2 ^ (d + 1) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [h1, h2]
  have hpowR : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by exact_mod_cast hpow
  have hd1 : (2 : ℝ) ^ (d + 1) - 1 ≠ 0 := by linarith
  have hd2 : (2 : ℝ) ^ (d + 1) - 1 - 1 ≠ 0 := by linarith
  field_simp [hd1, hd2]
  ring

/-- Normalized degree centrality of the root of $PBT_d$ (`d ≥ 1`) equals $2 / (2^{d+1} - 2)$
(`main.tex:265`). -/
theorem normalizedDegreeCentrality_perfectBinaryTree_root {d : ℕ} (hd : 1 ≤ d) :
    normalizedDegreeCentrality (SimpleGraph.perfectBinaryTree d) .root =
      2 / ((2 : ℝ) ^ (d + 1) - 2) := by
  rw [normalizedDegreeCentrality_eq, SimpleGraph.degree_perfectBinaryTree_root,
    ite_eq_right (by omega : d ≠ 0), SimpleGraph.card_perfectBinaryTreeVertex]
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Normalized degree centrality of an internal non-root vertex ($0 < d_m < d$) of $PBT_d$ equals
$3 / (2^{d+1} - 2)$ (`main.tex:266`). -/
theorem normalizedDegreeCentrality_perfectBinaryTree_internal {d : ℕ} (hd : 1 ≤ d)
    {v : SimpleGraph.PerfectBinaryTreeVertex d} (hpos : 0 < v.depth) (hlt : v.depth < d) :
    normalizedDegreeCentrality (SimpleGraph.perfectBinaryTree d) v =
      3 / ((2 : ℝ) ^ (d + 1) - 2) := by
  rw [normalizedDegreeCentrality_eq,
    (SimpleGraph.degree_perfectBinaryTree_eq_three_iff hd).mpr ⟨hpos, hlt⟩,
    SimpleGraph.card_perfectBinaryTreeVertex]
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Normalized degree centrality of a leaf ($d_m = d$) of $PBT_d$ (`d ≥ 1`) equals
$1 / (2^{d+1} - 2)$ (`main.tex:267`). -/
theorem normalizedDegreeCentrality_perfectBinaryTree_leaf {d : ℕ} (hd : 1 ≤ d)
    {v : SimpleGraph.PerfectBinaryTreeVertex d} (hleaf : v.depth = d) :
    normalizedDegreeCentrality (SimpleGraph.perfectBinaryTree d) v =
      1 / ((2 : ℝ) ^ (d + 1) - 2) := by
  rw [normalizedDegreeCentrality_eq,
    (SimpleGraph.degree_perfectBinaryTree_eq_one_iff hd).mpr hleaf,
    SimpleGraph.card_perfectBinaryTreeVertex]
  have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_one, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Eccentricity of any vertex $v$ at depth $d_m$ in $PBT_d$ equals $d + d_m$ (`main.tex:265-267`),
recalled directly from `PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree`. -/
theorem eccent_perfectBinaryTree_eq {d : ℕ} (v : SimpleGraph.PerfectBinaryTreeVertex d) :
    (SimpleGraph.perfectBinaryTree d).eccent v = ↑(d + v.depth) :=
  SimpleGraph.eccent_perfectBinaryTree v

/-- Endpoint degree in the path graph $P_N$ (`N ≥ 2`) equals $1$ (`main.tex:269`). -/
theorem degree_pathGraph_zero {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph N).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

/-- Far-endpoint degree in the path graph $P_N$ (`N ≥ 2`) equals $1$ (`main.tex:269`). -/
theorem degree_pathGraph_last {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).degree ⟨N - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph N).neighborFinset ⟨N - 1, by omega⟩ =
      {⟨N - 2, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

/-- Interior degree in the path graph $P_N$ (`0 < i.val`, `i.val + 1 < N`) equals $2$
(`main.tex:268`). -/
theorem degree_pathGraph_interior {N : ℕ} {i : Fin N} (h0 : 0 < i.val) (h1 : i.val + 1 < N) :
    (SimpleGraph.pathGraph N).degree i = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph N).neighborFinset i =
      {⟨i.val - 1, by omega⟩, ⟨i.val + 1, h1⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- Endpoint normalized degree centrality of $P_N$ (`N ≥ 2`) equals $1 / (N - 1)$
(`main.tex:269`). -/
theorem normalizedDegreeCentrality_pathGraph_zero {N : ℕ} (hN : 2 ≤ N) :
    normalizedDegreeCentrality (SimpleGraph.pathGraph N) ⟨0, by omega⟩ =
      1 / ((N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_pathGraph_zero hN, Fintype.card_fin, Nat.cast_one]

/-- Interior normalized degree centrality of $P_N$ (`0 < i.val`, `i.val + 1 < N`) equals
$2 / (N - 1)$ (`main.tex:268`). -/
theorem normalizedDegreeCentrality_pathGraph_interior {N : ℕ} {i : Fin N} (h0 : 0 < i.val)
    (h1 : i.val + 1 < N) :
    normalizedDegreeCentrality (SimpleGraph.pathGraph N) i = 2 / ((N : ℝ) - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_pathGraph_interior h0 h1, Fintype.card_fin,
    Nat.cast_ofNat]

/-- Global density of the path graph $P_N$ (`N ≥ 2`) equals $2 / N$ (`main.tex:268`). -/
theorem graphDensity_pathGraph {N : ℕ} (hN : 2 ≤ N) :
    graphDensity (SimpleGraph.pathGraph N) = 2 / (N : ℝ) := by
  rw [graphDensity_eq, Fintype.card_fin]
  have h2E : 2 * (SimpleGraph.pathGraph N).edgeFinset.card = 2 * (N - 1) := by
    rw [← (SimpleGraph.pathGraph N).sum_degrees_eq_twice_card_edges]
    let e0 : Fin N := ⟨0, by omega⟩
    let e1 : Fin N := ⟨N - 1, by omega⟩
    have hne : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    have hsplit : ∑ v : Fin N, (SimpleGraph.pathGraph N).degree v =
        (SimpleGraph.pathGraph N).degree e0 + (SimpleGraph.pathGraph N).degree e1 +
          ∑ v ∈ (Finset.univ.erase e0).erase e1, (SimpleGraph.pathGraph N).degree v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
      have hm : e1 ∈ Finset.univ.erase e0 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e1⟩
      rw [← Finset.add_sum_erase _ _ hm]
      ring
    rw [hsplit, degree_pathGraph_zero hN, degree_pathGraph_last hN]
    have hint : ∑ v ∈ (Finset.univ.erase e0).erase e1, (SimpleGraph.pathGraph N).degree v =
        2 * (N - 2) := by
      have h2 : ∑ v ∈ (Finset.univ.erase e0).erase e1, (SimpleGraph.pathGraph N).degree v =
          ∑ _ ∈ (Finset.univ.erase e0).erase e1, (2 : ℕ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv1 : v ≠ e1 := (Finset.mem_erase.mp hv).1
        have hv0 : v ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hpos : 0 < v.val := by
          by_contra h; exact hv0 (Fin.ext (by dsimp [e0]; omega))
        have hlt : v.val + 1 < N := by
          by_contra h; exact hv1 (Fin.ext (by dsimp [e1]; omega))
        exact degree_pathGraph_interior hpos hlt
      rw [h2, Finset.sum_const, smul_eq_mul, mul_comm,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  have h2E_R : (2 * ((SimpleGraph.pathGraph N).edgeFinset.card : ℝ)) = 2 * ((N : ℝ) - 1) := by
    have h : (2 * (SimpleGraph.pathGraph N).edgeFinset.card : ℝ) = (2 * (N - 1) : ℕ) := by
      exact_mod_cast h2E
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
    exact h
  rw [h2E_R]
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp [hNm1, hN0]

/-- Endpoint eccentricity of $P_N$ (`N ≥ 1`) equals $N - 1$ (`main.tex:269`). -/
theorem eccent_pathGraph_zero {N : ℕ} (hN : 1 ≤ N) :
    (SimpleGraph.pathGraph N).eccent ⟨0, by omega⟩ = ↑(N - 1) := by
  rw [SimpleGraph.eccent_pathGraph]; simp

/-- Center eccentricity of an odd path $P_{2r+1}$ equals $r = \lfloor N / 2 \rfloor$
(`main.tex:268`). -/
theorem eccent_pathGraph_center (r : ℕ) :
    (SimpleGraph.pathGraph (2 * r + 1)).eccent ⟨r, by omega⟩ = ↑r := by
  rw [SimpleGraph.eccent_pathGraph]
  have h : max r (2 * r + 1 - 1 - r) = r := by omega
  rw [h]

end StandardFamilies

section GridGraph

/-- 2D square grid graph $G_{s \times s} = P_s \mathbin{\square} P_s$ on `Fin s × Fin s`
(`main.tex:259-260`). -/
@[nolint defsWithUnderscore]
def gridGraph (s : ℕ) : SimpleGraph (Fin s × Fin s) :=
  SimpleGraph.pathGraph s □ SimpleGraph.pathGraph s

/-- Adjacency characterization of `gridGraph s`. -/
theorem gridGraph_adj {s : ℕ} {p q : Fin s × Fin s} :
    (gridGraph s).Adj p q ↔
      ((SimpleGraph.pathGraph s).Adj p.1 q.1 ∧ p.2 = q.2) ∨
        ((SimpleGraph.pathGraph s).Adj p.2 q.2 ∧ p.1 = q.1) := by
  exact SimpleGraph.boxProd_adj

/-- Decidability of adjacency on `gridGraph s`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelGridGraphAdj (s : ℕ) : DecidableRel (gridGraph s).Adj :=
  fun _ _ ↦ decidable_of_iff _ gridGraph_adj.symm

private lemma degree_gridGraph_eq (s : ℕ) (p : Fin s × Fin s) :
    (gridGraph s).degree p =
      (SimpleGraph.pathGraph s).degree p.1 + (SimpleGraph.pathGraph s).degree p.2 := by
  rw [← (gridGraph s).card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph s).card_neighborFinset_eq_degree,
    ← (SimpleGraph.pathGraph s).card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin s × Fin s) := ((SimpleGraph.pathGraph s).neighborFinset p.1).map
    ⟨fun a ↦ (a, p.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let S₂ : Finset (Fin s × Fin s) := ((SimpleGraph.pathGraph s).neighborFinset p.2).map
    ⟨fun b ↦ (p.1, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S₁, S₂, Finset.mem_map, SimpleGraph.mem_neighborFinset] at hq1 hq2
    obtain ⟨a, ha, rfl⟩ := hq1
    obtain ⟨b, _, hEq⟩ := hq2
    exact (SimpleGraph.pathGraph s).ne_of_adj ha (Prod.mk.inj hEq).1
  have hunion : (gridGraph s).neighborFinset p = S₁ ∪ S₂ := by
    ext q
    simp only [SimpleGraph.mem_neighborFinset, gridGraph_adj, Finset.mem_union,
      S₁, S₂, Finset.mem_map]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨q.1, h1, Prod.ext rfl h2⟩
      · exact Or.inr ⟨q.2, h1, Prod.ext h2 rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr ⟨hb, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Corner/border degree of $G_{s \times s}$ (`s ≥ 2`) equals $2$ (`main.tex:260`). -/
theorem degree_gridGraph_corner {s : ℕ} (hs : 2 ≤ s) :
    (gridGraph s).degree (⟨0, by omega⟩, ⟨0, by omega⟩) = 2 := by
  rw [degree_gridGraph_eq, degree_pathGraph_zero hs]

/-- Interior/center degree of $G_{s \times s}$ equals $4$ (`main.tex:259`). -/
theorem degree_gridGraph_interior {s : ℕ} {i j : Fin s}
    (hi0 : 0 < i.val) (hi1 : i.val + 1 < s) (hj0 : 0 < j.val) (hj1 : j.val + 1 < s) :
    (gridGraph s).degree (i, j) = 4 := by
  rw [degree_gridGraph_eq, degree_pathGraph_interior hi0 hi1, degree_pathGraph_interior hj0 hj1]

/-- Corner/border normalized degree centrality of $G_{s \times s}$ (`s ≥ 2`) equals
$2 / (s^2 - 1)$ (`main.tex:260`). -/
theorem normalizedDegreeCentrality_gridGraph_corner {s : ℕ} (hs : 2 ≤ s) :
    normalizedDegreeCentrality (gridGraph s) (⟨0, by omega⟩, ⟨0, by omega⟩) =
      2 / ((s : ℝ) ^ 2 - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_gridGraph_corner hs, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, ← sq]
  norm_num

/-- Interior/center normalized degree centrality of $G_{s \times s}$ equals $4 / (s^2 - 1)$
(`main.tex:259`). -/
theorem normalizedDegreeCentrality_gridGraph_interior {s : ℕ} {i j : Fin s}
    (hi0 : 0 < i.val) (hi1 : i.val + 1 < s) (hj0 : 0 < j.val) (hj1 : j.val + 1 < s) :
    normalizedDegreeCentrality (gridGraph s) (i, j) = 4 / ((s : ℝ) ^ 2 - 1) := by
  rw [normalizedDegreeCentrality_eq, degree_gridGraph_interior hi0 hi1 hj0 hj1, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, ← sq]
  norm_num

/-- Global density of the 2D grid $G_{s \times s}$ (`s ≥ 2`, $N = s^2$) equals
$4 / (s (s + 1))$ (`main.tex:259`). -/
theorem graphDensity_gridGraph {s : ℕ} (hs : 2 ≤ s) :
    graphDensity (gridGraph s) = 4 / ((s : ℝ) * ((s : ℝ) + 1)) := by
  rw [graphDensity_eq, Fintype.card_prod, Fintype.card_fin]
  have hpath_sum : ∑ i : Fin s, (SimpleGraph.pathGraph s).degree i = 2 * (s - 1) := by
    have h := (SimpleGraph.pathGraph s).sum_degrees_eq_twice_card_edges
    have hd := graphDensity_pathGraph hs
    rw [graphDensity_eq, Fintype.card_fin] at hd
    have hsm1 : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hs0 : (s : ℝ) ≠ 0 := by positivity
    have hR : (2 * ((SimpleGraph.pathGraph s).edgeFinset.card : ℝ)) = 2 * ((s : ℝ) - 1) := by
      field_simp [hsm1, hs0] at hd
      linarith
    have hnat : 2 * (SimpleGraph.pathGraph s).edgeFinset.card = 2 * (s - 1) := by
      have hcast : ((2 * (SimpleGraph.pathGraph s).edgeFinset.card : ℕ) : ℝ) =
          ((2 * (s - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
        exact hR
      exact_mod_cast hcast
    exact h.trans hnat
  have h2E : 2 * (gridGraph s).edgeFinset.card = 4 * s * (s - 1) := by
    rw [← (gridGraph s).sum_degrees_eq_twice_card_edges, Fintype.sum_prod_type]
    simp_rw [degree_gridGraph_eq, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin s, ∑ _ : Fin s, (SimpleGraph.pathGraph s).degree i =
        s * (2 * (s - 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, hpath_sum]
    have h2 : ∑ _ : Fin s, ∑ j : Fin s, (SimpleGraph.pathGraph s).degree j =
        s * (2 * (s - 1)) := by
      simp only [hpath_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [h1, h2]
    ring
  have h2E_R : (2 * ((gridGraph s).edgeFinset.card : ℝ)) = 4 * (s : ℝ) * ((s : ℝ) - 1) := by
    have h : ((2 * (gridGraph s).edgeFinset.card : ℕ) : ℝ) = ((4 * s * (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2E
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at h
    exact h
  rw [h2E_R, Nat.cast_mul]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hsp1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hsm1 : (s : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hsq : (s : ℝ) * (s : ℝ) - 1 = ((s : ℝ) - 1) * ((s : ℝ) + 1) := by ring
  rw [hsq]
  field_simp [hs0, hsp1, hsm1]

private lemma edist_boxProd_eq {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    (p q : α × β) :
    (G □ H).edist p q = G.edist p.1 q.1 + H.edist p.2 q.2 := by
  apply le_antisymm
  · cases h1 : G.edist p.1 q.1 with
    | top => simp
    | coe d₁ =>
      cases h2 : H.edist p.2 q.2 with
      | top => simp
      | coe d₂ =>
        obtain ⟨w₁, hw₁⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [h1]; simp)
        obtain ⟨w₂, hw₂⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [h2]; simp)
        let w₁' : (G □ H).Walk (p.1, p.2) (q.1, p.2) :=
          w₁.map ⟨fun a ↦ (a, p.2), fun hadj ↦ Or.inl ⟨hadj, rfl⟩⟩
        let w₂' : (G □ H).Walk (q.1, p.2) (q.1, q.2) :=
          w₂.map ⟨fun b ↦ (q.1, b), fun hadj ↦ Or.inr ⟨hadj, rfl⟩⟩
        have hle := SimpleGraph.edist_le (w₁'.append w₂')
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_map,
          SimpleGraph.Walk.length_map, Nat.cast_add, hw₁, hw₂, h1, h2] at hle
        exact hle
  · refine le_iInf fun w ↦ ?_
    induction w with
    | nil => simp
    | @cons u v z hadj w ih =>
      have hlen : ((SimpleGraph.Walk.cons hadj w).length : ℕ∞) = (w.length : ℕ∞) + 1 := by
        simp [SimpleGraph.Walk.length_cons]
      rw [hlen]
      rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hG, hEq⟩ | ⟨hH, hEq⟩
      · have hstep : G.edist u.1 z.1 ≤ 1 + G.edist v.1 z.1 := by
          calc
            G.edist u.1 z.1 ≤ G.edist u.1 v.1 + G.edist v.1 z.1 := SimpleGraph.edist_triangle
            _ ≤ 1 + G.edist v.1 z.1 :=
              add_le_add (SimpleGraph.edist_le (SimpleGraph.Walk.cons hG .nil)) le_rfl
        rw [hEq]
        calc
          G.edist u.1 z.1 + H.edist v.2 z.2 ≤ (1 + G.edist v.1 z.1) + H.edist v.2 z.2 :=
            add_le_add hstep le_rfl
          _ = G.edist v.1 z.1 + H.edist v.2 z.2 + 1 := by ac_rfl
          _ ≤ (w.length : ℕ∞) + 1 := add_le_add ih le_rfl
      · have hstep : H.edist u.2 z.2 ≤ 1 + H.edist v.2 z.2 := by
          calc
            H.edist u.2 z.2 ≤ H.edist u.2 v.2 + H.edist v.2 z.2 := SimpleGraph.edist_triangle
            _ ≤ 1 + H.edist v.2 z.2 :=
              add_le_add (SimpleGraph.edist_le (SimpleGraph.Walk.cons hH .nil)) le_rfl
        rw [hEq]
        calc
          G.edist v.1 z.1 + H.edist u.2 z.2 ≤ G.edist v.1 z.1 + (1 + H.edist v.2 z.2) :=
            add_le_add le_rfl hstep
          _ = G.edist v.1 z.1 + H.edist v.2 z.2 + 1 := by ac_rfl
          _ ≤ (w.length : ℕ∞) + 1 := add_le_add ih le_rfl

/-- Exact eccentricity on the 2D grid $G_{s \times s}$ equals the sum of the 1D path
eccentricities (`main.tex:259-260`). -/
theorem eccent_gridGraph {s : ℕ} (p : Fin s × Fin s) :
    (gridGraph s).eccent p =
      ↑(max p.1.val (s - 1 - p.1.val) + max p.2.val (s - 1 - p.2.val)) := by
  have : Nonempty (Fin s) := ⟨p.1⟩
  have h1 : (SimpleGraph.pathGraph s).eccent p.1 = ↑(max p.1.val (s - 1 - p.1.val)) :=
    SimpleGraph.eccent_pathGraph p.1
  have h2 : (SimpleGraph.pathGraph s).eccent p.2 = ↑(max p.2.val (s - 1 - p.2.val)) :=
    SimpleGraph.eccent_pathGraph p.2
  rw [Nat.cast_add, ← h1, ← h2]
  apply le_antisymm
  · rw [SimpleGraph.eccent, iSup_le_iff]
    intro q
    change (SimpleGraph.pathGraph s □ SimpleGraph.pathGraph s).edist p q ≤ _
    rw [edist_boxProd_eq]
    exact add_le_add (le_iSup (fun a ↦ (SimpleGraph.pathGraph s).edist p.1 a) q.1)
      (le_iSup (fun b ↦ (SimpleGraph.pathGraph s).edist p.2 b) q.2)
  · rw [SimpleGraph.eccent, SimpleGraph.eccent, ENat.iSup_add, iSup_le_iff]
    intro a
    rw [ENat.add_iSup, iSup_le_iff]
    intro b
    have hle := le_iSup (fun q : Fin s × Fin s ↦ (gridGraph s).edist p q) (a, b)
    change (SimpleGraph.pathGraph s).edist p.1 a + (SimpleGraph.pathGraph s).edist p.2 b ≤
      (gridGraph s).eccent p
    rw [SimpleGraph.eccent]
    have heq : (gridGraph s).edist p (a, b) =
        (SimpleGraph.pathGraph s).edist p.1 a + (SimpleGraph.pathGraph s).edist p.2 b :=
      edist_boxProd_eq (SimpleGraph.pathGraph s) (SimpleGraph.pathGraph s) p (a, b)
    rwa [← heq]

/-- Corner eccentricity of $G_{s \times s}$ (`s ≥ 1`) equals $2(s - 1)$ (`main.tex:260`). -/
theorem eccent_gridGraph_corner {s : ℕ} (hs : 1 ≤ s) :
    (gridGraph s).eccent (⟨0, by omega⟩, ⟨0, by omega⟩) = ↑(2 * (s - 1)) := by
  rw [eccent_gridGraph]
  have h : max 0 (s - 1 - 0) + max 0 (s - 1 - 0) = 2 * (s - 1) := by omega
  rw [h]

/-- Center eccentricity of an odd grid $G_{(2r+1) \times (2r+1)}$ equals $2r = \sqrt{N} - 1$
(`main.tex:259`). -/
theorem eccent_gridGraph_center (r : ℕ) :
    (gridGraph (2 * r + 1)).eccent (⟨r, by omega⟩, ⟨r, by omega⟩) = ↑(2 * r) := by
  rw [eccent_gridGraph]
  have h : max r (2 * r + 1 - 1 - r) + max r (2 * r + 1 - 1 - r) = 2 * r := by omega
  rw [h]

end GridGraph

end

end Papers.arxiv_2503_01762
