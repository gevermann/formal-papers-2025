module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.Defs
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Neighborhood Balanced $k$-Colorings Under Graph Operations

Formalizes Section 3 (`main_results.tex:1-210, 308-379`) of Almeida, Gupta, Pawar, and Singh,
*Neighborhood Balanced $k$-Coloring of Graphs* (`arXiv:2509.06003v2`):

- **Lexicographic product**: `isKNBC_lexProd_shift`, `admitsKNBC_lexProd`,
  `isKNBC_lexProd_of_equicard`, and `admitsKNBC_lexProd_of_equicard` (`main_results.tex:16-64`).
- **Direct (tensor) product**: `isKNBC_tensorProd_add`, `isKNBC_tensorProd_left`,
  `isKNBC_tensorProd_right`, `admitsKNBC_tensorProd_of_left`,
  `admitsKNBC_tensorProd_of_right`, `admitsKNBC_tensorProd` (`\label{directproduct}`,
  `main_results.tex:66-72`), `tensorProdMulColor`, `isKNBC_tensorProd_mul`, and
  `admitsKNBC_tensorProd_mul` (`main_results.tex:308-379`).
- **Cartesian (box) product**: `isKNBC_boxProd_add` and `admitsKNBC_boxProd`
  (`\label{th:cartesian}`, `main_results.tex:86-102`).
- **Strong product**: `isKNBC_strongProd_add` and `admitsKNBC_strongProd`
  (`main_results.tex:105-118`).
- **Join**: `isKNBC_join`, `admitsKNBC_join` (`\label{th:join}`, `main_results.tex:120-132`),
  literal `r = 0` counterexample `join_regular_zero_counterexample`, and sharp `0 < r₁, 0 < r₂`
  repair `admitsKNBC_join_of_regular` (`main_results.tex:136-138`).
- **Disjoint union**: `isKNBC_sum` and `admitsKNBC_sum` (`main_results.tex:141`).
- **Nondisjoint copy union**: `copyUnion` and its adjacency API (`main_results.tex:145-148`),
  `isKNBC_copyUnion_of_indep`, `admitsKNBC_copyUnion_of_indep` (`\label{th:nGs}`,
  `main_results.tex:156-158`), `degree_copyUnion_inl`, `degree_copyUnion_inr`,
  `card_edgeFinset_copyUnion` (`main_results.tex:176-179`), `copyUnion_modEq_lcm_of_admitsKNBC`
  (`\label{th: unionoversepset}`, `main_results.tex:172-174`), and `one_edge_copyUnion_modEq_sq`
  (`main_results.tex:208-210`).

## Formalization notes

- `main_results.tex:136-138` omits `0 < r` when applying the regular-graph equicardinality
  corollary to the join of two regular $k$-NBC graphs; at $r = 0$, $E_3$ admits a $2$-NBC while
  $E_3 + E_3 = K_{3,3}$ is $3$-regular and admits no $2$-NBC (`join_regular_zero_counterexample`).
  Restoring `0 < r₁` and `0 < r₂` makes the corollary valid (`admitsKNBC_join_of_regular`).
-/

public section

namespace Papers.arxiv_2509_06003

open SimpleGraph

/-! ### Section 1: Lexicographic Product -/

section LexicographicProduct

private lemma colorNeighborCount_lexProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ} (c : V × W → Fin k)
    (i : Fin k) (u : V) (v : W) :
    let _ := Classical.decRel G.Adj
    colorNeighborCount (G.lexProd H) c i (u, v) =
      colorNeighborCount H (fun w ↦ c (u, w)) i v +
        ∑ u' ∈ G.neighborFinset u, (Finset.univ.filter fun w ↦ c (u', w) = i).card := by
  classical
  let f : W ↪ V × W := ⟨Prod.mk u, Prod.mk_right_injective u⟩
  have hdisj : Disjoint ((H.neighborFinset v).map f) (G.neighborFinset u ×ˢ Finset.univ) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨w, _, rfl⟩
    simp only [Finset.mem_product, SimpleGraph.mem_neighborFinset] at hp2
    exact G.loopless.irrefl u hp2.1
  have hnbr : (G.lexProd H).neighborFinset (u, v) =
      ((H.neighborFinset v).map f).disjUnion (G.neighborFinset u ×ˢ Finset.univ) hdisj := by
    ext ⟨u', v'⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.lexProd_adj, Finset.mem_disjUnion,
      Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true, f,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro (hu | ⟨rfl, hv⟩)
      · exact Or.inr hu
      · exact Or.inl ⟨v', hv, rfl, rfl⟩
    · rintro (⟨w, hw, rfl, rfl⟩ | hu)
      · exact Or.inr ⟨rfl, hw⟩
      · exact Or.inl hu
  rw [colorNeighborCount_eq_card_filter, hnbr, Finset.filter_disjUnion, Finset.card_disjUnion,
    Finset.filter_map, Finset.card_map]
  have hleft : ((H.neighborFinset v).filter ((fun q ↦ c q = i) ∘ f)).card =
      colorNeighborCount H (fun w ↦ c (u, w)) i v := by
    rw [colorNeighborCount_eq_card_filter]
    rfl
  rw [hleft]
  congr 1
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

/-- If `g` is a $k$-NBC of `G` and `h` is a $k$-NBC of `H`, then `(u, v) ↦ h v + g u` is a
$k$-NBC of the lexicographic product `G.lexProd H` (`main_results.tex:16-54`). -/
theorem isKNBC_lexProd_shift {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {g : V → Fin k} {h : W → Fin k}
    (hg : IsKNBC G g) (hh : IsKNBC H h) :
    IsKNBC (G.lexProd H) (fun p ↦ h p.2 + g p.1) := by
  classical
  rw [isKNBC_iff] at hg ⊢
  intro ⟨u, v⟩ i j
  have : NeZero k := ⟨(Fin.pos i).ne'⟩
  rw [colorNeighborCount_lexProd, colorNeighborCount_lexProd]
  have hshift := hh.cyclicShift (g u)
  rw [isKNBC_iff] at hshift
  have hfn : (fun w ↦ h w + g u) = cyclicShift h (g u) := by
    ext w; rw [cyclicShift_apply]
  have h1 : colorNeighborCount H (fun w ↦ h w + g u) i v =
      colorNeighborCount H (fun w ↦ h w + g u) j v := by
    rw [hfn]
    exact hshift v i j
  have hsum : ∀ r : Fin k,
      ∑ u' ∈ G.neighborFinset u, (Finset.univ.filter fun w ↦ h w + g u' = r).card =
        ∑ w : W, colorNeighborCount G g (r - h w) u := by
    intro r
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [colorNeighborCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have heq : (h w + g u' = r) ↔ (g u' = r - h w) := by
      rw [add_comm, eq_sub_iff_add_eq]
    simp [heq]
  rw [h1, hsum i, hsum j]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ hg u (i - h w) (j - h w)

/-- If both `G` and `H` admit a $k$-NBC, then so does their lexicographic product `G.lexProd H`
(`main_results.tex:16-18`). -/
theorem admitsKNBC_lexProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : AdmitsKNBC G k) (hH : AdmitsKNBC H k) :
    AdmitsKNBC (G.lexProd H) k := by
  rw [admitsKNBC_iff] at hG hH ⊢
  rcases hG with ⟨g, hg⟩
  rcases hH with ⟨h, hh⟩
  exact ⟨_, isKNBC_lexProd_shift hg hh⟩

/-- If `h` is a $k$-NBC of `H` with all color classes of equal cardinality, then `(u, v) ↦ h v`
is a $k$-NBC of `G.lexProd H` for every graph `G` (`main_results.tex:56-64`). -/
theorem isKNBC_lexProd_of_equicard {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {h : W → Fin k}
    (hh : IsKNBC H h) (heq : ∀ i j : Fin k, colorVertexCount h i = colorVertexCount h j) :
    IsKNBC (G.lexProd H) (fun p ↦ h p.2) := by
  classical
  rw [isKNBC_iff] at hh ⊢
  intro ⟨u, v⟩ i j
  rw [colorNeighborCount_lexProd, colorNeighborCount_lexProd, hh v i j]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simpa [colorVertexCount_def, colorClassFinset_def] using heq i j

/-- If `H` admits a $k$-NBC whose color classes all have equal cardinality, then `G.lexProd H`
admits a $k$-NBC for every graph `G` (`main_results.tex:56-58`). -/
theorem admitsKNBC_lexProd_of_equicard {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hH : ∃ h : W → Fin k, IsKNBC H h ∧
      ∀ i j : Fin k, colorVertexCount h i = colorVertexCount h j) :
    AdmitsKNBC (G.lexProd H) k := by
  rw [admitsKNBC_iff]
  rcases hH with ⟨h, hh, heq⟩
  exact ⟨_, isKNBC_lexProd_of_equicard hh heq⟩

end LexicographicProduct

/-! ### Section 2: Direct (Tensor) Product -/

section TensorProduct

private lemma neighborFinset_tensorProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u : V) (v : W) :
    (G.tensorProd H).neighborFinset (u, v) = G.neighborFinset u ×ˢ H.neighborFinset v := by
  ext ⟨u', v'⟩
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.tensorProd_adj]

private lemma isKNBC_tensorProd_add_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (g : V → Fin k) (h : W → Fin k)
    (hg : IsKNBC G g) :
    IsKNBC (G.tensorProd H) (fun p ↦ g p.1 + h p.2) := by
  classical
  rw [isKNBC_iff] at hg ⊢
  intro ⟨u, v⟩ i j
  have : NeZero k := ⟨(Fin.pos i).ne'⟩
  have hcount : ∀ r : Fin k,
      colorNeighborCount (G.tensorProd H) (fun p ↦ g p.1 + h p.2) r (u, v) =
        ∑ v' ∈ H.neighborFinset v, colorNeighborCount G g (r - h v') u := by
    intro r
    rw [colorNeighborCount_eq_card_filter, neighborFinset_tensorProd, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [colorNeighborCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have heq : (g u' + h v' = r) ↔ (g u' = r - h v') := eq_sub_iff_add_eq.symm
    simp [heq]
  rw [hcount i, hcount j]
  refine Finset.sum_congr rfl fun v' _ ↦ hg u (i - h v') (j - h v')

private lemma isKNBC_tensorProd_add_right {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (g : V → Fin k) (h : W → Fin k)
    (hh : IsKNBC H h) :
    IsKNBC (G.tensorProd H) (fun p ↦ g p.1 + h p.2) := by
  classical
  rw [isKNBC_iff] at hh ⊢
  intro ⟨u, v⟩ i j
  have : NeZero k := ⟨(Fin.pos i).ne'⟩
  have hcount : ∀ r : Fin k,
      colorNeighborCount (G.tensorProd H) (fun p ↦ g p.1 + h p.2) r (u, v) =
        ∑ u' ∈ G.neighborFinset u, colorNeighborCount H h (r - g u') v := by
    intro r
    rw [colorNeighborCount_eq_card_filter, neighborFinset_tensorProd, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [colorNeighborCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    have heq : (g u' + h v' = r) ↔ (h v' = r - g u') := by
      rw [add_comm, eq_sub_iff_add_eq]
    simp [heq]
  rw [hcount i, hcount j]
  refine Finset.sum_congr rfl fun u' _ ↦ hh v (i - g u') (j - g u')

/-- If either `g` is a $k$-NBC of `G` or `h` is a $k$-NBC of `H`, then `(u, v) ↦ g u + h v`
is a $k$-NBC of `G.tensorProd H`. -/
theorem isKNBC_tensorProd_add {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (g : V → Fin k) (h : W → Fin k)
    (hgh : IsKNBC G g ∨ IsKNBC H h) :
    IsKNBC (G.tensorProd H) (fun p ↦ g p.1 + h p.2) :=
  hgh.elim (isKNBC_tensorProd_add_left g h) (isKNBC_tensorProd_add_right g h)

/-- Coloring each `G`-layer by a $k$-NBC `g` of `G` gives a $k$-NBC of `G.tensorProd H`
(`\label{directproduct}`, `main_results.tex:66-72`). -/
theorem isKNBC_tensorProd_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {g : V → Fin k} (hg : IsKNBC G g) :
    IsKNBC (G.tensorProd H) (fun p ↦ g p.1) := by
  rw [isKNBC_iff]
  intro p i j
  have : NeZero k := ⟨(Fin.pos i).ne'⟩
  have hfun : (fun q : V × W ↦ g q.1) = fun q ↦ g q.1 + (0 : W → Fin k) q.2 := by
    ext q; simp
  rw [hfun]
  exact (isKNBC_iff _).mp (isKNBC_tensorProd_add g 0 (Or.inl hg)) p i j

/-- Coloring each `H`-layer by a $k$-NBC `h` of `H` gives a $k$-NBC of `G.tensorProd H`
(`\label{directproduct}`, `main_results.tex:66-72`). -/
theorem isKNBC_tensorProd_right {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {h : W → Fin k} (hh : IsKNBC H h) :
    IsKNBC (G.tensorProd H) (fun p ↦ h p.2) := by
  rw [isKNBC_iff]
  intro p i j
  have : NeZero k := ⟨(Fin.pos i).ne'⟩
  have hfun : (fun q : V × W ↦ h q.2) = fun q ↦ (0 : V → Fin k) q.1 + h q.2 := by
    ext q; simp
  rw [hfun]
  exact (isKNBC_iff _).mp (isKNBC_tensorProd_add 0 h (Or.inr hh)) p i j

/-- If `G` admits a $k$-NBC, then `G.tensorProd H` admits a $k$-NBC (`\label{directproduct}`,
`main_results.tex:66-68`). -/
theorem admitsKNBC_tensorProd_of_left {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (hG : AdmitsKNBC G k) :
    AdmitsKNBC (G.tensorProd H) k := by
  rw [admitsKNBC_iff] at hG ⊢
  rcases hG with ⟨g, hg⟩
  exact ⟨_, isKNBC_tensorProd_left hg⟩

/-- If `H` admits a $k$-NBC, then `G.tensorProd H` admits a $k$-NBC (`\label{directproduct}`,
`main_results.tex:66-68`). -/
theorem admitsKNBC_tensorProd_of_right {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (hH : AdmitsKNBC H k) :
    AdmitsKNBC (G.tensorProd H) k := by
  rw [admitsKNBC_iff] at hH ⊢
  rcases hH with ⟨h, hh⟩
  exact ⟨_, isKNBC_tensorProd_right hh⟩

/-- Theorem (`\label{directproduct}`, `main_results.tex:66-68`): if either `G` or `H` admits a
$k$-NBC, then so does the direct product `G.tensorProd H`. -/
theorem admitsKNBC_tensorProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hGH : AdmitsKNBC G k ∨ AdmitsKNBC H k) :
    AdmitsKNBC (G.tensorProd H) k :=
  hGH.elim admitsKNBC_tensorProd_of_left admitsKNBC_tensorProd_of_right

/-- Multiplicative product coloring `(u, v) ↦ k₁ * g(v) + f(u)` in `Fin (k₁ * k₂)`
(`main_results.tex:325`). -/
def tensorProdMulColor {V₁ V₂ : Type*} {k₁ k₂ : ℕ} (f : V₁ → Fin k₁) (g : V₂ → Fin k₂)
    (p : V₁ × V₂) : Fin (k₁ * k₂) :=
  ⟨k₁ * (g p.2).1 + (f p.1).1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f p.1).2 (k₁ * (g p.2).1))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ k₁ (g p.2).1).symm)
        (Nat.mul_le_mul_left k₁ (g p.2).2))⟩

/-- Definitional unfolding of `tensorProdMulColor`. -/
lemma tensorProdMulColor_def {V₁ V₂ : Type*} {k₁ k₂ : ℕ}
    (f : V₁ → Fin k₁) (g : V₂ → Fin k₂) :
    tensorProdMulColor f g = fun p ↦
      ⟨k₁ * (g p.2).1 + (f p.1).1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f p.1).2 (k₁ * (g p.2).1))
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ k₁ (g p.2).1).symm)
            (Nat.mul_le_mul_left k₁ (g p.2).2))⟩ := by
  rfl

/-- Pointwise evaluation of `tensorProdMulColor`. -/
@[simp]
lemma tensorProdMulColor_apply {V₁ V₂ : Type*} {k₁ k₂ : ℕ}
    (f : V₁ → Fin k₁) (g : V₂ → Fin k₂) (p : V₁ × V₂) :
    tensorProdMulColor f g p =
      ⟨k₁ * (g p.2).1 + (f p.1).1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (f p.1).2 (k₁ * (g p.2).1))
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ k₁ (g p.2).1).symm)
            (Nat.mul_le_mul_left k₁ (g p.2).2))⟩ := by
  rfl

/-- If `f` is a $k₁$-NBC of `G₁` and `g` is a $k₂$-NBC of `G₂`, then `tensorProdMulColor f g`
is a `(k₁ * k₂)`-NBC of `G₁.tensorProd G₂` (`main_results.tex:308-379`). -/
theorem isKNBC_tensorProd_mul {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    {f : V₁ → Fin k₁} {g : V₂ → Fin k₂}
    (hf : IsKNBC G₁ f) (hg : IsKNBC G₂ g) :
    IsKNBC (G₁.tensorProd G₂) (tensorProdMulColor f g) := by
  classical
  rw [isKNBC_iff] at hf hg ⊢
  rintro ⟨x, y⟩ r s
  have hk₁ : 0 < k₁ := Fin.pos (f x)
  have hk₂ : 0 < k₂ := Fin.pos (g y)
  have hcount : ∀ q : Fin (k₁ * k₂),
      colorNeighborCount (G₁.tensorProd G₂) (tensorProdMulColor f g) q (x, y) =
        colorNeighborCount G₁ f ⟨0, hk₁⟩ x * colorNeighborCount G₂ g ⟨0, hk₂⟩ y := by
    intro q
    let j : Fin k₂ := ⟨q.1 / k₁, Nat.div_lt_of_lt_mul q.2⟩
    let i : Fin k₁ := ⟨q.1 % k₁, Nat.mod_lt q.1 hk₁⟩
    have hiff : ∀ u : V₁, ∀ v : V₂,
        tensorProdMulColor f g (u, v) = q ↔ f u = i ∧ g v = j := by
      intro u v
      rw [Fin.ext_iff, tensorProdMulColor_apply]
      dsimp only
      constructor
      · intro hval
        refine ⟨Fin.ext ?_, Fin.ext ?_⟩
        · dsimp only [i]
          rw [← hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (f u).2]
        · dsimp only [j]
          rw [← hval, Nat.mul_add_div hk₁, Nat.div_eq_of_lt (f u).2, add_zero]
      · rintro ⟨hfu, hgv⟩
        rw [hfu, hgv]
        exact Nat.div_add_mod q.1 k₁
    have hflt :
        ((G₁.neighborFinset x ×ˢ G₂.neighborFinset y).filter
          fun p ↦ tensorProdMulColor f g p = q) =
          ((G₁.neighborFinset x).filter fun u ↦ f u = i) ×ˢ
            ((G₂.neighborFinset y).filter fun v ↦ g v = j) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, hiff]
      tauto
    rw [colorNeighborCount_eq_card_filter, neighborFinset_tensorProd, hflt, Finset.card_product,
      ← colorNeighborCount_eq_card_filter G₁ f i x,
      ← colorNeighborCount_eq_card_filter G₂ g j y,
      hf x i ⟨0, hk₁⟩, hg y j ⟨0, hk₂⟩]
  rw [hcount r, hcount s]

/-- If `G₁` admits a $k₁$-NBC and `G₂` admits a $k₂$-NBC, then `G₁.tensorProd G₂` admits a
`(k₁ * k₂)`-NBC (`main_results.tex:308-309`). -/
theorem admitsKNBC_tensorProd_mul {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    (hG₁ : AdmitsKNBC G₁ k₁) (hG₂ : AdmitsKNBC G₂ k₂) :
    AdmitsKNBC (G₁.tensorProd G₂) (k₁ * k₂) := by
  rw [admitsKNBC_iff] at hG₁ hG₂ ⊢
  rcases hG₁ with ⟨f, hf⟩
  rcases hG₂ with ⟨g, hg⟩
  exact ⟨_, isKNBC_tensorProd_mul hf hg⟩

end TensorProduct

/-! ### Section 3: Cartesian (Box) and Strong Products -/

section BoxAndStrongProduct

private lemma colorNeighborCount_eq_card_filter_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) (i : Fin k) (v : V)
    [DecidablePred fun u ↦ G.Adj v u ∧ c u = i] :
    colorNeighborCount G c i v =
      (Finset.univ.filter fun u ↦ G.Adj v u ∧ c u = i).card := by
  classical
  rw [colorNeighborCount_eq_card_filter]
  refine Finset.card_bij (fun u _ ↦ u) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro u hu
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    simp [hu.1, hu.2]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, by simp [SimpleGraph.mem_neighborFinset, hu.1, hu.2], rfl⟩

private lemma colorNeighborCount_boxProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ} (c : V × W → Fin k)
    (i : Fin k) (u : V) (v : W) :
    colorNeighborCount (G □ H) c i (u, v) =
      colorNeighborCount G (fun u' ↦ c (u', v)) i u +
        colorNeighborCount H (fun v' ↦ c (u, v')) i v := by
  classical
  rw [colorNeighborCount_eq_card_filter_univ, colorNeighborCount_eq_card_filter_univ,
    colorNeighborCount_eq_card_filter_univ]
  let fl : V ↪ V × W := ⟨fun u' ↦ (u', v), Prod.mk_left_injective v⟩
  let fr : W ↪ V × W := ⟨Prod.mk u, Prod.mk_right_injective u⟩
  let L := (Finset.univ.filter fun u' ↦ G.Adj u u' ∧ c (u', v) = i).map fl
  let R := (Finset.univ.filter fun v' ↦ H.Adj v v' ∧ c (u, v') = i).map fr
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨v', _, heq⟩
    have huu : u' = u := (congrArg Prod.fst heq).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, huu] at hu'
    exact G.loopless.irrefl u hu'.1
  have hsub : (Finset.univ.filter fun q ↦ (G □ H).Adj (u, v) q ∧ c q = i) =
      L.disjUnion R hdisj := by
    ext ⟨u', v'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.boxProd_adj,
      Finset.mem_disjUnion, Finset.mem_map, L, R, fl, fr, Function.Embedding.coeFn_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨hu, rfl⟩ | ⟨hv, rfl⟩), hc⟩
      · exact Or.inl ⟨u', ⟨hu, hc⟩, rfl, rfl⟩
      · exact Or.inr ⟨v', ⟨hv, hc⟩, rfl, rfl⟩
    · rintro (⟨a, ⟨ha, hc⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hc⟩, rfl, rfl⟩)
      · exact ⟨Or.inl ⟨ha, rfl⟩, hc⟩
      · exact ⟨Or.inr ⟨hb, rfl⟩, hc⟩
  rw [hsub, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Theorem (`\label{th:cartesian}`, `main_results.tex:86-102`): if `g` is a $k$-NBC of `G` and
`h` is a $k$-NBC of `H`, then `(u, v) ↦ g u + h v` is a $k$-NBC of the Cartesian product
`G □ H`. -/
theorem isKNBC_boxProd_add {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {g : V → Fin k} {h : W → Fin k}
    (hg : IsKNBC G g) (hh : IsKNBC H h) :
    IsKNBC (G □ H) (fun p ↦ g p.1 + h p.2) := by
  classical
  rw [isKNBC_iff]
  intro ⟨u, v⟩ i j
  rw [colorNeighborCount_boxProd, colorNeighborCount_boxProd]
  have hgl := (isKNBC_iff _).mp (hg.cyclicShift (h v)) u i j
  have hcomm : (fun v' ↦ g u + h v') = cyclicShift h (g u) := by
    ext v'; rw [cyclicShift_apply, add_comm]
  have hhr : colorNeighborCount H (fun v' ↦ g u + h v') i v =
      colorNeighborCount H (fun v' ↦ g u + h v') j v := by
    rw [hcomm]
    exact (isKNBC_iff _).mp (hh.cyclicShift (g u)) v i j
  have hl_eq : (fun u' ↦ g u' + h v) = cyclicShift g (h v) := by
    ext u'; rw [cyclicShift_apply]
  rw [hl_eq, hgl, hhr]

/-- Theorem (`\label{th:cartesian}`, `main_results.tex:86-88`): if both `G` and `H` admit a
$k$-NBC, then so does their Cartesian product `G □ H`. -/
theorem admitsKNBC_boxProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : AdmitsKNBC G k) (hH : AdmitsKNBC H k) :
    AdmitsKNBC (G □ H) k := by
  rw [admitsKNBC_iff] at hG hH ⊢
  rcases hG with ⟨g, hg⟩
  rcases hH with ⟨h, hh⟩
  exact ⟨_, isKNBC_boxProd_add hg hh⟩

private lemma colorNeighborCount_strongProd {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ} (c : V × W → Fin k)
    (i : Fin k) (p : V × W) :
    colorNeighborCount (G ⊠ H) c i p =
      colorNeighborCount (G □ H) c i p + colorNeighborCount (G.tensorProd H) c i p := by
  classical
  rw [colorNeighborCount_eq_card_filter_univ, colorNeighborCount_eq_card_filter_univ,
    colorNeighborCount_eq_card_filter_univ]
  let L := Finset.univ.filter fun q ↦ (G □ H).Adj p q ∧ c q = i
  let R := Finset.univ.filter fun q ↦ (G.tensorProd H).Adj p q ∧ c q = i
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.boxProd_adj,
      SimpleGraph.tensorProd_adj, L, R] at hq1 hq2
    rcases hq1.1 with ⟨_, h2⟩ | ⟨_, h1⟩
    · exact H.loopless.irrefl p.2 (h2 ▸ hq2.1.2)
    · exact G.loopless.irrefl p.1 (h1 ▸ hq2.1.1)
  have hsub : (Finset.univ.filter fun q ↦ (G ⊠ H).Adj p q ∧ c q = i) =
      L.disjUnion R hdisj := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.strongProd_adj_iff_three_cases, Finset.mem_disjUnion, SimpleGraph.boxProd_adj,
      SimpleGraph.tensorProd_adj, L, R]
    tauto
  rw [hsub, Finset.card_disjUnion]

/-- If `g` is a $k$-NBC of `G` and `h` is a $k$-NBC of `H`, then `(u, v) ↦ g u + h v` is a
$k$-NBC of the strong product `G ⊠ H` (`main_results.tex:105-118`). -/
theorem isKNBC_strongProd_add {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {g : V → Fin k} {h : W → Fin k}
    (hg : IsKNBC G g) (hh : IsKNBC H h) :
    IsKNBC (G ⊠ H) (fun p ↦ g p.1 + h p.2) := by
  classical
  rw [isKNBC_iff]
  intro p i j
  rw [colorNeighborCount_strongProd, colorNeighborCount_strongProd,
    (isKNBC_iff _).mp (isKNBC_boxProd_add hg hh) p i j,
    (isKNBC_iff _).mp (isKNBC_tensorProd_add g h (Or.inl hg)) p i j]

/-- If both `G` and `H` admit a $k$-NBC, then so does their strong product `G ⊠ H`
(`main_results.tex:105-107`). -/
theorem admitsKNBC_strongProd {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : AdmitsKNBC G k) (hH : AdmitsKNBC H k) :
    AdmitsKNBC (G ⊠ H) k := by
  rw [admitsKNBC_iff] at hG hH ⊢
  rcases hG with ⟨g, hg⟩
  rcases hH with ⟨h, hh⟩
  exact ⟨_, isKNBC_strongProd_add hg hh⟩

end BoxAndStrongProduct

/-! ### Section 4: Graph Join and Regular-Join Formalization Notes -/

section JoinGraph

private lemma disjoint_map_inl_inr {α β : Type*} (s : Finset α) (t : Finset β) :
    Disjoint (s.map ⟨Sum.inl, Sum.inl_injective⟩) (t.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp hx2 with ⟨_, _, h2⟩
  exact Sum.inl_ne_inr h2.symm

private lemma colorNeighborCount_join_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    {k : ℕ} (g : V → Fin k) (h : W → Fin k) (i : Fin k) (u : V) :
    colorNeighborCount (G.join H) (Sum.elim g h) i (.inl u) =
      colorNeighborCount G g i u + colorVertexCount h i := by
  classical
  let fl : V ↪ V ⊕ W := ⟨Sum.inl, Sum.inl_injective⟩
  let fr : W ↪ V ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint ((G.neighborFinset u).map fl) (Finset.univ.map fr) :=
    disjoint_map_inl_inr _ _
  have hnbr : (G.join H).neighborFinset (.inl u) =
      ((G.neighborFinset u).map fl).disjUnion (Finset.univ.map fr) hdisj := by
    ext x
    rcases x with v | w
    · simp [SimpleGraph.mem_neighborFinset, SimpleGraph.join_adj_inl, fl, fr]
    · simp [SimpleGraph.mem_neighborFinset, SimpleGraph.join_adj_inl_inr, fl, fr]
  rw [colorNeighborCount_eq_card_filter, hnbr, Finset.filter_disjUnion, Finset.card_disjUnion,
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  have hl : ((G.neighborFinset u).filter ((fun x ↦ Sum.elim g h x = i) ∘ fl)).card =
      colorNeighborCount G g i u := by
    rw [colorNeighborCount_eq_card_filter]
    rfl
  have hr : (Finset.univ.filter ((fun x ↦ Sum.elim g h x = i) ∘ fr)).card =
      colorVertexCount h i := by
    rw [colorVertexCount_def, colorClassFinset_def]
    congr 2
  rw [hl, hr]

private lemma colorNeighborCount_join_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    {k : ℕ} (g : V → Fin k) (h : W → Fin k) (i : Fin k) (w : W) :
    colorNeighborCount (G.join H) (Sum.elim g h) i (.inr w) =
      colorVertexCount g i + colorNeighborCount H h i w := by
  classical
  let fl : V ↪ V ⊕ W := ⟨Sum.inl, Sum.inl_injective⟩
  let fr : W ↪ V ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint (Finset.univ.map fl) ((H.neighborFinset w).map fr) :=
    disjoint_map_inl_inr _ _
  have hnbr : (G.join H).neighborFinset (.inr w) =
      (Finset.univ.map fl).disjUnion ((H.neighborFinset w).map fr) hdisj := by
    ext x
    rcases x with v | w'
    · simp [SimpleGraph.mem_neighborFinset, SimpleGraph.join_adj_inr_inl, fl, fr]
    · simp [SimpleGraph.mem_neighborFinset, SimpleGraph.join_adj_inr, fl, fr]
  rw [colorNeighborCount_eq_card_filter, hnbr, Finset.filter_disjUnion, Finset.card_disjUnion,
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  have hl : (Finset.univ.filter ((fun x ↦ Sum.elim g h x = i) ∘ fl)).card =
      colorVertexCount g i := by
    rw [colorVertexCount_def, colorClassFinset_def]
    congr 2
  have hr : ((H.neighborFinset w).filter ((fun x ↦ Sum.elim g h x = i) ∘ fr)).card =
      colorNeighborCount H h i w := by
    rw [colorNeighborCount_eq_card_filter]
    rfl
  rw [hl, hr]

/-- Theorem (`\label{th:join}`, `main_results.tex:120-132`): if `g` and `h` are $k$-NBCs of `G` and
`H` with equicardinal color classes, then `Sum.elim g h` is a $k$-NBC of `G.join H`. -/
theorem isKNBC_join {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {g : V → Fin k} {h : W → Fin k}
    (hg : IsKNBC G g) (hg_eq : ∀ i j : Fin k, colorVertexCount g i = colorVertexCount g j)
    (hh : IsKNBC H h) (hh_eq : ∀ i j : Fin k, colorVertexCount h i = colorVertexCount h j) :
    IsKNBC (G.join H) (Sum.elim g h) := by
  classical
  rw [isKNBC_iff] at hg hh ⊢
  intro x i j
  rcases x with u | w
  · rw [colorNeighborCount_join_inl, colorNeighborCount_join_inl, hg u i j, hh_eq i j]
  · rw [colorNeighborCount_join_inr, colorNeighborCount_join_inr, hg_eq i j, hh w i j]

/-- Theorem (`\label{th:join}`, `main_results.tex:120-123`): if `G` and `H` each admit an
equicardinal $k$-NBC, then `G.join H` admits a $k$-NBC. -/
theorem admitsKNBC_join {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : ∃ g : V → Fin k, IsKNBC G g ∧
      ∀ i j : Fin k, colorVertexCount g i = colorVertexCount g j)
    (hH : ∃ h : W → Fin k, IsKNBC H h ∧
      ∀ i j : Fin k, colorVertexCount h i = colorVertexCount h j) :
    AdmitsKNBC (G.join H) k := by
  rw [admitsKNBC_iff]
  rcases hG with ⟨g, hg, hg_eq⟩
  rcases hH with ⟨h, hh, hh_eq⟩
  exact ⟨_, isKNBC_join hg hg_eq hh hh_eq⟩

/-- Counterexample showing `main_results.tex:136-138` fails without `0 < r`: `(⊥ : SimpleGraph
(Fin 3))` is `0`-regular and admits a `2`-NBC, yet its self-join `K_{3,3}` is `3`-regular and
admits no `2`-NBC. -/
theorem join_regular_zero_counterexample :
    let E3 : SimpleGraph (Fin 3) := ⊥
    E3.IsRegularOfDegree 0 ∧ AdmitsKNBC E3 2 ∧
      (E3.join E3).IsRegularOfDegree 3 ∧ ¬ AdmitsKNBC (E3.join E3) 2 := by
  dsimp only
  have hreg0 : (⊥ : SimpleGraph (Fin 3)).IsRegularOfDegree 0 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    simp
  have hadm : AdmitsKNBC (⊥ : SimpleGraph (Fin 3)) 2 := by
    rw [admitsKNBC_iff]
    refine ⟨![0, 0, 1], (isKNBC_iff _).mpr fun v i j ↦ ?_⟩
    simp [colorNeighborCount_eq_card_filter]
  have hreg3 : ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))).IsRegularOfDegree 3 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases x with u | w
    · have hnbr : ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))).neighborFinset
          (.inl u) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext y
        rcases y with a | b <;> simp [SimpleGraph.mem_neighborFinset]
      rw [hnbr, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hnbr : ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))).neighborFinset
          (.inr w) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext y
        rcases y with a | b <;> simp [SimpleGraph.mem_neighborFinset]
      rw [hnbr, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hnot : ¬ AdmitsKNBC ((⊥ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 3))) 2 := by
    intro h
    have hdvd := admitsKNBC_dvd_degree h (.inl 0)
    rw [hreg3 (.inl 0)] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨hreg0, hadm, hreg3, hnot⟩

/-- Repaired join corollary (`main_results.tex:136-138` with `0 < r₁, 0 < r₂`): the join of two
regular graphs of positive degrees admitting $k$-NBCs admits a $k$-NBC. -/
theorem admitsKNBC_join_of_regular {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hreg₁ : G.IsRegularOfDegree r₁)
    (hr₂ : 0 < r₂) (hreg₂ : H.IsRegularOfDegree r₂) {k : ℕ}
    (hG : AdmitsKNBC G k) (hH : AdmitsKNBC H k) :
    AdmitsKNBC (G.join H) k := by
  rw [admitsKNBC_iff] at hG hH
  obtain ⟨g, hg⟩ := hG
  obtain ⟨h, hh⟩ := hH
  exact admitsKNBC_join
    ⟨g, hg, colorVertexCount_eq_of_regular hr₁ hreg₁ hg⟩
    ⟨h, hh, colorVertexCount_eq_of_regular hr₂ hreg₂ hh⟩

end JoinGraph

/-! ### Section 5: Disjoint Union -/

section DisjointUnion

private lemma colorNeighborCount_sum_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ} (g : V → Fin k) (h : W → Fin k)
    (i : Fin k) (u : V) :
    colorNeighborCount (G ⊕g H) (Sum.elim g h) i (.inl u) = colorNeighborCount G g i u := by
  classical
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl v => v | .inr _ => u) ?_ ?_ ?_
  · rintro (v | w) hx
    · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.sum_adj_inl,
        Sum.elim_inl] at hx ⊢
      exact hx
    · simp at hx
  · rintro (v₁ | w₁) h1 (v₂ | w₂) h2 heq
    · cases heq; rfl
    · simp at h2
    · simp at h1
    · simp at h1
  · intro v hv
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv
    exact ⟨.inl v, by simp [hv], rfl⟩

private lemma colorNeighborCount_sum_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {k : ℕ} (g : V → Fin k) (h : W → Fin k)
    (i : Fin k) (w : W) :
    colorNeighborCount (G ⊕g H) (Sum.elim g h) i (.inr w) = colorNeighborCount H h i w := by
  classical
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl _ => w | .inr y => y) ?_ ?_ ?_
  · rintro (v | y) hx
    · simp at hx
    · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.sum_adj_inr,
        Sum.elim_inr] at hx ⊢
      exact hx
  · rintro (v₁ | y₁) h1 (v₂ | y₂) h2 heq
    · simp at h1
    · simp at h1
    · simp at h2
    · cases heq; rfl
  · intro y hy
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
    exact ⟨.inr y, by simp [hy], rfl⟩

/-- If `g` is a $k$-NBC of `G` and `h` is a $k$-NBC of `H`, then `Sum.elim g h` is a $k$-NBC of
the disjoint union `G ⊕g H` (`main_results.tex:141`). -/
theorem isKNBC_sum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {g : V → Fin k} {h : W → Fin k}
    (hg : IsKNBC G g) (hh : IsKNBC H h) :
    IsKNBC (G ⊕g H) (Sum.elim g h) := by
  rw [isKNBC_iff] at hg hh ⊢
  intro x i j
  rcases x with u | w
  · rw [colorNeighborCount_sum_inl, colorNeighborCount_sum_inl]
    exact hg u i j
  · rw [colorNeighborCount_sum_inr, colorNeighborCount_sum_inr]
    exact hh w i j

/-- Disjoint union of two graphs admitting $k$-NBCs admits a $k$-NBC (`main_results.tex:141`). -/
theorem admitsKNBC_sum {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hG : AdmitsKNBC G k) (hH : AdmitsKNBC H k) :
    AdmitsKNBC (G ⊕g H) k := by
  rw [admitsKNBC_iff] at hG hH ⊢
  rcases hG with ⟨g, hg⟩
  rcases hH with ⟨h, hh⟩
  exact ⟨_, isKNBC_sum hg hh⟩

end DisjointUnion

/-! ### Section 6: Nondisjoint Copy Union -/

section CopyUnion

variable {V : Type*}

/-- The nondisjoint union `nG_S` (`main_results.tex:145-148`) of `n` copies of `G` identified
along the vertex subset `S : Finset V`. -/
def copyUnion (G : SimpleGraph V) (S : Finset V) (n : ℕ) :
    SimpleGraph ({v : V // v ∈ S} ⊕ (Fin n × {v : V // v ∉ S})) where
  Adj
    | .inl u, .inl v => G.Adj u.1 v.1
    | .inl u, .inr q => G.Adj u.1 q.2.1
    | .inr p, .inl v => G.Adj p.2.1 v.1
    | .inr p, .inr q => p.1 = q.1 ∧ G.Adj p.2.1 q.2.1
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => G.adj_symm
    | .inr _, .inl _ => G.adj_symm
    | .inr _, .inr _ => fun ⟨hi, ha⟩ ↦ ⟨hi.symm, G.adj_symm ha⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u.1
    | .inr p => fun ⟨_, ha⟩ ↦ G.loopless.irrefl p.2.1 ha

/-- Definitional unfolding of adjacency in `copyUnion`. -/
lemma copyUnion_def (G : SimpleGraph V) (S : Finset V) (n : ℕ) :
    (copyUnion G S n).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u.1 v.1
      | .inl u, .inr q => G.Adj u.1 q.2.1
      | .inr p, .inl v => G.Adj p.2.1 v.1
      | .inr p, .inr q => p.1 = q.1 ∧ G.Adj p.2.1 q.2.1 := by
  rfl

/-- Adjacency between two shared vertices in `copyUnion G S n`. -/
@[simp, grind =]
lemma copyUnion_adj_inl_inl {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {u v : {v : V // v ∈ S}} :
    (copyUnion G S n).Adj (.inl u) (.inl v) ↔ G.Adj u.1 v.1 := by
  rfl

/-- Adjacency between a shared vertex and a copied vertex in `copyUnion G S n`. -/
@[simp, grind =]
lemma copyUnion_adj_inl_inr {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {u : {v : V // v ∈ S}} {q : Fin n × {v : V // v ∉ S}} :
    (copyUnion G S n).Adj (.inl u) (.inr q) ↔ G.Adj u.1 q.2.1 := by
  rfl

/-- Adjacency between a copied vertex and a shared vertex in `copyUnion G S n`. -/
@[simp, grind =]
lemma copyUnion_adj_inr_inl {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p : Fin n × {v : V // v ∉ S}} {v : {v : V // v ∈ S}} :
    (copyUnion G S n).Adj (.inr p) (.inl v) ↔ G.Adj p.2.1 v.1 := by
  rfl

/-- Adjacency between two copied vertices in `copyUnion G S n`. -/
@[simp, grind =]
lemma copyUnion_adj_inr_inr {G : SimpleGraph V} {S : Finset V} {n : ℕ}
    {p q : Fin n × {v : V // v ∉ S}} :
    (copyUnion G S n).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ G.Adj p.2.1 q.2.1 := by
  rfl

/-- Decidability of adjacency in `copyUnion G S n` when adjacency in `G` is decidable. -/
instance instDecidableRelCopyUnionAdj (G : SimpleGraph V) (S : Finset V) (n : ℕ)
    [DecidableRel G.Adj] : DecidableRel (copyUnion G S n).Adj
  | .inl _, .inl _ => decidable_of_iff' _ copyUnion_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff' _ copyUnion_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ copyUnion_adj_inr_inl
  | .inr _, .inr _ => decidable_of_iff' _ copyUnion_adj_inr_inr

private lemma colorNeighborCount_copyUnion_inr_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (n : ℕ)
    {k : ℕ} (c : V → Fin k) (i : Fin k) (p : Fin n × {v : V // v ∉ S}) :
    colorNeighborCount (copyUnion G S n)
        (Sum.elim (fun v ↦ c v.1) (fun q ↦ c q.2.1)) i (.inr p) =
      colorNeighborCount G c i p.2.1 := by
  classical
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
  refine Finset.card_bij
    (fun x _ ↦ Sum.elim (fun u : {v : V // v ∈ S} ↦ u.1)
      (fun q : Fin n × {v : V // v ∉ S} ↦ q.2.1) x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx ⊢
    rcases x with u | q
    · exact ⟨hx.1, hx.2⟩
    · exact ⟨hx.1.2, hx.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    rcases x₁ with u₁ | q₁ <;> rcases x₂ with u₂ | q₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact False.elim (q₂.2.2 (heq ▸ u₁.2))
    · exact False.elim (q₁.2.2 (heq.symm ▸ u₂.2))
    · have hfst : q₁.1 = q₂.1 := hx₁.1.1.symm.trans hx₂.1.1
      exact congrArg Sum.inr (Prod.ext hfst (Subtype.ext heq))
  · intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    by_cases hwS : w ∈ S
    · exact ⟨.inl ⟨w, hwS⟩, by simp [hw.1, hw.2], rfl⟩
    · exact ⟨.inr (p.1, ⟨w, hwS⟩), by simp [hw.1, hw.2], rfl⟩

/-- Theorem (`\label{th:nGs}`, `main_results.tex:156-168`): replicating a $k$-NBC `c` of `G` across
all `n` copies over an independent set `S` gives a $k$-NBC of `copyUnion G S n`. -/
theorem isKNBC_copyUnion_of_indep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (n : ℕ)
    {k : ℕ} {c : V → Fin k} (hc : IsKNBC G c) :
    IsKNBC (copyUnion G S n) (Sum.elim (fun v ↦ c v.1) (fun p ↦ c p.2.1)) := by
  classical
  let c' := Sum.elim (fun v : {v : V // v ∈ S} ↦ c v.1)
    (fun q : Fin n × {v : V // v ∉ S} ↦ c q.2.1)
  have hpair : (S : Set V).Pairwise fun a b ↦ ¬ G.Adj a b :=
    (SimpleGraph.isIndepSet_iff (G := G) (s := (S : Set V))).mp hS
  rw [isKNBC_iff] at hc ⊢
  intro x i j
  rcases x with v | p
  · have hcount : ∀ r : Fin k,
        colorNeighborCount (copyUnion G S n) c' r (.inl v) =
          n * colorNeighborCount G c r v.1 := by
      intro r
      rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
      have hcard :
          ((Finset.univ : Finset (Fin n)) ×ˢ
              ((G.neighborFinset v.1).filter fun w ↦ c w = r)).card =
            (((copyUnion G S n).neighborFinset (.inl v)).filter fun y ↦ c' y = r).card := by
        refine Finset.card_bij (fun (q : Fin n × V) hq ↦
            Sum.inr (q.1, ⟨q.2, fun hwS ↦ by
              simp only [Finset.mem_product, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                at hq
              exact hpair v.2 hwS (G.ne_of_adj hq.2.1) hq.2.1⟩))
          ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_product, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hq
          simp [c', hq.2.1, hq.2.2]
        · intro q₁ _ q₂ _ heq
          have hin := Sum.inr.inj heq
          have h1 := (Prod.ext_iff.mp hin).1
          have h2 := congrArg Subtype.val (Prod.ext_iff.mp hin).2
          exact Prod.ext h1 h2
        · intro y hy
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
          rcases y with u | q
          · rw [copyUnion_adj_inl_inl] at hy
            exact False.elim (hpair v.2 u.2 (G.ne_of_adj hy.1) hy.1)
          · rw [copyUnion_adj_inl_inr] at hy
            exact ⟨(q.1, q.2.1),
              by simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
                SimpleGraph.mem_neighborFinset, true_and]; exact ⟨hy.1, hy.2⟩, rfl⟩
      rw [← hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcount i, hcount j, hc v.1 i j]
  · rw [colorNeighborCount_copyUnion_inr_eq, colorNeighborCount_copyUnion_inr_eq]
    exact hc p.2.1 i j

/-- Theorem (`\label{th:nGs}`, `main_results.tex:156-158`): the nondisjoint union `copyUnion G S n`
of `n` copies of a $k$-NBC graph `G` over an independent set `S` admits a $k$-NBC. -/
theorem admitsKNBC_copyUnion_of_indep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (n : ℕ)
    {k : ℕ} (hG : AdmitsKNBC G k) :
    AdmitsKNBC (copyUnion G S n) k := by
  rw [admitsKNBC_iff] at hG ⊢
  rcases hG with ⟨c, hc⟩
  exact ⟨_, isKNBC_copyUnion_of_indep hS n hc⟩

private lemma induce_degree_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : {v : V // v ∈ S}) :
    (G.induce (S : Set V)).degree v = ((G.neighborFinset v.1).filter fun w ↦ w ∈ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro u hu
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hu
    simp [hu]
  · intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨⟨w, hw.2⟩, by simp [hw.1], rfl⟩

private lemma induce_degree_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : {v : V // v ∈ S}) :
    (G.induce (S : Set V)).degree v ≤ G.degree v.1 := by
  classical
  rw [induce_degree_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Degree of a shared vertex `.inl v` in `copyUnion G S n` (`main_results.tex:176`):
`n * (deg_G(v) - deg_{G<S>}(v)) + deg_{G<S>}(v)`. -/
theorem degree_copyUnion_inl [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (n : ℕ)
    (v : {v : V // v ∈ S}) :
    (copyUnion G S n).degree (.inl v) =
      n * (G.degree v.1 - (G.induce (S : Set V)).degree v) +
        (G.induce (S : Set V)).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let fl : {x : V // x ∈ S} ↪ {x : V // x ∈ S} ⊕ (Fin n × {x : V // x ∉ S}) :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let fr : Fin n × {x : V // x ∉ S} ↪ {x : V // x ∈ S} ⊕ (Fin n × {x : V // x ∉ S}) :=
    ⟨Sum.inr, Sum.inr_injective⟩
  let outNbrs : Finset {x : V // x ∉ S} := (G.neighborFinset v.1).subtype fun w ↦ w ∉ S
  have hdisj : Disjoint (((G.induce (S : Set V)).neighborFinset v).map fl)
      ((Finset.univ ×ˢ outNbrs).map fr) :=
    disjoint_map_inl_inr _ _
  have hnbr : (copyUnion G S n).neighborFinset (.inl v) =
      (((G.induce (S : Set V)).neighborFinset v).map fl).disjUnion
        ((Finset.univ ×ˢ outNbrs).map fr) hdisj := by
    ext x
    rcases x with u | ⟨m, w⟩
    · simp [SimpleGraph.mem_neighborFinset, fl, fr]
    · simp only [SimpleGraph.mem_neighborFinset, copyUnion_adj_inl_inr, Finset.mem_disjUnion,
        Finset.mem_map, fl, fr, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        false_or, Sum.inr.injEq, Prod.exists, Finset.mem_product, Finset.mem_univ, true_and,
        outNbrs, Finset.mem_subtype]
      constructor
      · intro h
        refine ⟨m, w, ?_, rfl⟩
        simpa using h
      · rintro ⟨a, b, hb, hab⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
        exact hb
  have hout : outNbrs.card = G.degree v.1 - (G.induce (S : Set V)).degree v := by
    have hsplit : ((G.neighborFinset v.1).filter fun w ↦ w ∈ S).card +
        ((G.neighborFinset v.1).filter fun w ↦ w ∉ S).card = G.degree v.1 := by
      rw [Finset.card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree]
    rw [← induce_degree_eq_card_filter] at hsplit
    have hsub : outNbrs.card = ((G.neighborFinset v.1).filter fun w ↦ w ∉ S).card :=
      Finset.card_subtype _ _
    omega
  rw [hnbr, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    SimpleGraph.card_neighborFinset_eq_degree, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, hout]
  exact Nat.add_comm _ _

/-- Degree of a copied vertex `.inr p` in `copyUnion G S n` equals its degree in `G`. -/
theorem degree_copyUnion_inr [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (n : ℕ)
    (p : Fin n × {v : V // v ∉ S}) :
    (copyUnion G S n).degree (.inr p) = G.degree p.2.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun x _ ↦ Sum.elim (fun u : {v : V // v ∈ S} ↦ u.1)
      (fun q : Fin n × {v : V // v ∉ S} ↦ q.2.1) x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    rcases x with u | q
    · exact hx
    · exact hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    rcases x₁ with u₁ | q₁ <;> rcases x₂ with u₂ | q₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact False.elim (q₂.2.2 (heq ▸ u₁.2))
    · exact False.elim (q₁.2.2 (heq.symm ▸ u₂.2))
    · have hfst : q₁.1 = q₂.1 := hx₁.1.symm.trans hx₂.1
      exact congrArg Sum.inr (Prod.ext hfst (Subtype.ext heq))
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases hwS : w ∈ S
    · exact ⟨.inl ⟨w, hwS⟩, by simp [hw], rfl⟩
    · exact ⟨.inr (p.1, ⟨w, hwS⟩), by simp [hw], rfl⟩

/-- Number of edges in `copyUnion G S n` (`main_results.tex:179`):
`n * (|E(G)| - |E(G<S>)|) + |E(G<S>)|`. -/
theorem card_edgeFinset_copyUnion [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (n : ℕ) :
    (copyUnion G S n).edgeFinset.card =
      n * (G.edgeFinset.card - (G.induce (S : Set V)).edgeFinset.card) +
        (G.induce (S : Set V)).edgeFinset.card := by
  let q : {v : V // v ∈ S} → ℕ := fun v ↦ (G.induce (S : Set V)).degree v
  let p : ℕ := (G.induce (S : Set V)).edgeFinset.card
  have hhandU := (copyUnion G S n).sum_degrees_eq_twice_card_edges
  have hhandS := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have hhandG := G.sum_degrees_eq_twice_card_edges
  have hle : ∀ v : {v : V // v ∈ S}, q v ≤ G.degree v.1 := fun v ↦ induce_degree_le G S v
  have hsum_split : (∑ v : {v : V // v ∈ S}, G.degree v.1) +
      (∑ v : {v : V // v ∉ S}, G.degree v.1) = ∑ v : V, G.degree v := by
    have h1 : ∑ v : {v : V // v ∈ S}, G.degree v.1 =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ S), G.degree v := by
      refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ by simp [v.2])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have h2 : ∑ v : {v : V // v ∉ S}, G.degree v.1 =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), G.degree v := by
      refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ by simp [v.2])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
  have hsum_sub : (∑ v : {v : V // v ∈ S}, (G.degree v.1 - q v)) +
      (∑ v : {v : V // v ∈ S}, q v) = ∑ v : {v : V // v ∈ S}, G.degree v.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hle v)
  have hSq_le : ∑ v : {v : V // v ∈ S}, q v ≤ ∑ v : {v : V // v ∈ S}, G.degree v.1 :=
    Finset.sum_le_sum fun v _ ↦ hle v
  have hp_le : p ≤ G.edgeFinset.card := by
    have : 2 * p ≤ 2 * G.edgeFinset.card := by
      dsimp only [p]
      rw [← hhandS, ← hhandG, ← hsum_split]
      exact le_add_right hSq_le
    omega
  have hsumU : ∑ x, (copyUnion G S n).degree x =
      n * (2 * G.edgeFinset.card - 2 * p) + 2 * p := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [degree_copyUnion_inl S n, degree_copyUnion_inr S n]
    have hconst : (∑ _ : Fin n, ∑ v : {v : V // v ∉ S}, G.degree v.1) =
        n * ∑ v : {v : V // v ∉ S}, G.degree v.1 := by
      simp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hconst]
    have hq2p : ∑ v : {v : V // v ∈ S}, q v = 2 * p := hhandS
    have hdiff : ∑ v : {v : V // v ∈ S}, (G.degree v.1 - q v) +
        ∑ v : {v : V // v ∉ S}, G.degree v.1 = 2 * G.edgeFinset.card - 2 * p := by
      omega
    calc
      n * (∑ v : {v : V // v ∈ S}, (G.degree v.1 - q v)) +
          (∑ v : {v : V // v ∈ S}, q v) +
          n * (∑ v : {v : V // v ∉ S}, G.degree v.1)
        = n * ((∑ v : {v : V // v ∈ S}, (G.degree v.1 - q v)) +
            ∑ v : {v : V // v ∉ S}, G.degree v.1) + (∑ v : {v : V // v ∈ S}, q v) := by
          ring
      _ = n * (2 * G.edgeFinset.card - 2 * p) + 2 * p := by rw [hdiff, hq2p]
  rw [hhandU] at hsumU
  have h2eq : 2 * (copyUnion G S n).edgeFinset.card =
      2 * (n * (G.edgeFinset.card - p) + p) := by
    rw [hsumU]
    have h2sub : 2 * G.edgeFinset.card - 2 * p = 2 * (G.edgeFinset.card - p) := by omega
    rw [h2sub]
    ring
  dsimp only [p] at h2eq
  omega

private lemma dvd_div_gcd_of_dvd_mul {a b : ℕ} (hb : 0 < b) {m : ℤ}
    (h : (b : ℤ) ∣ m * (a : ℤ)) : ((b / Nat.gcd a b : ℕ) : ℤ) ∣ m := by
  let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a hb
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hcop : Nat.Coprime (a / d) (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hb_eq : b = d * (b / d) := (Nat.mul_div_cancel' hdb).symm
  have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
  have h' : (d : ℤ) * ((b / d : ℕ) : ℤ) ∣ (d : ℤ) * (m * ((a / d : ℕ) : ℤ)) := by
    calc
      (d : ℤ) * ((b / d : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast hb_eq.symm
      _ ∣ m * (a : ℤ) := h
      _ = (d : ℤ) * (m * ((a / d : ℕ) : ℤ)) := by
          have haZ : (a : ℤ) = (d : ℤ) * ((a / d : ℕ) : ℤ) := by exact_mod_cast ha_eq
          rw [haZ]
          ring
  have hdiv : ((b / d : ℕ) : ℤ) ∣ m * ((a / d : ℕ) : ℤ) :=
    Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr hd_pos.ne') h'
  exact hcop.symm.isCoprime.dvd_of_dvd_mul_right hdiv

/-- Theorem (`\label{th: unionoversepset}`, `main_results.tex:172-205`): if both `G` and
`copyUnion G S n` admit a $k$-NBC (`0 < k`), then `n ≡ 1 [MOD Nat.lcm L M]`, where `L` is the
LCM of `k / gcd(q_v, k)` over `v ∈ S` and `M = k^2 / gcd(p, k^2)`. -/
theorem copyUnion_modEq_lcm_of_admitsKNBC {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {n k : ℕ}
    (hk : 0 < k) (hG : AdmitsKNBC G k) (hU : AdmitsKNBC (copyUnion G S n) k) :
    let q : {v : V // v ∈ S} → ℕ := fun v ↦ (G.induce (S : Set V)).degree v
    let p : ℕ := (G.induce (S : Set V)).edgeFinset.card
    let L : ℕ := S.attach.lcm fun v ↦ k / Nat.gcd (q v) k
    let M : ℕ := k ^ 2 / Nat.gcd p (k ^ 2)
    n ≡ 1 [MOD Nat.lcm L M] := by
  intro q p L M
  have hv_dvd : ∀ v : {v : V // v ∈ S}, k / Nat.gcd (q v) k ∣ ((n : ℤ) - 1).natAbs := by
    intro v
    have hkG : (k : ℤ) ∣ (G.degree v.1 : ℤ) :=
      Int.natCast_dvd_natCast.mpr (admitsKNBC_dvd_degree (G := G) hG v.1)
    have hkU : (k : ℤ) ∣ ((copyUnion G S n).degree (.inl v) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (admitsKNBC_dvd_degree (G := copyUnion G S n) hU (.inl v))
    have hle : q v ≤ G.degree v.1 := induce_degree_le G S v
    have hdeg : ((copyUnion G S n).degree (.inl v) : ℤ) =
        (n : ℤ) * (G.degree v.1 : ℤ) - ((n : ℤ) - 1) * (q v : ℤ) := by
      have hn := congrArg (Nat.cast (R := ℤ)) (degree_copyUnion_inl (G := G) S n v)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle] at hn
      change ((copyUnion G S n).degree (.inl v) : ℤ) =
        (n : ℤ) * ((G.degree v.1 : ℤ) - (q v : ℤ)) + (q v : ℤ) at hn
      linarith
    have hmul : (k : ℤ) ∣ ((n : ℤ) - 1) * (q v : ℤ) := by
      have hsub : (k : ℤ) ∣
          (n : ℤ) * (G.degree v.1 : ℤ) - ((copyUnion G S n).degree (.inl v) : ℤ) :=
        dvd_sub (dvd_mul_of_dvd_right hkG _) hkU
      have heq : (n : ℤ) * (G.degree v.1 : ℤ) - ((copyUnion G S n).degree (.inl v) : ℤ) =
          ((n : ℤ) - 1) * (q v : ℤ) := by linarith
      rwa [← heq]
    exact Int.natCast_dvd.mp (dvd_div_gcd_of_dvd_mul hk hmul)
  have hL_dvd : L ∣ ((n : ℤ) - 1).natAbs :=
    Finset.lcm_dvd fun v _ ↦ hv_dvd v
  have hM_dvd : M ∣ ((n : ℤ) - 1).natAbs := by
    have hk2G : ((k ^ 2 : ℕ) : ℤ) ∣ (G.edgeFinset.card : ℤ) :=
      Int.natCast_dvd_natCast.mpr (sq_dvd_card_edgeFinset_of_regular (G := G) hG)
    have hk2U : ((k ^ 2 : ℕ) : ℤ) ∣ ((copyUnion G S n).edgeFinset.card : ℤ) :=
      Int.natCast_dvd_natCast.mpr (sq_dvd_card_edgeFinset_of_regular (G := copyUnion G S n) hU)
    have hp_le : p ≤ G.edgeFinset.card := by
      have hhandS := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
      have hhandG := G.sum_degrees_eq_twice_card_edges
      have hsum_le : ∑ v : {v : V // v ∈ S}, (G.induce (S : Set V)).degree v ≤
          ∑ v : V, G.degree v := by
        have h1 : ∑ v : {v : V // v ∈ S}, (G.induce (S : Set V)).degree v ≤
            ∑ v : {v : V // v ∈ S}, G.degree v.1 :=
          Finset.sum_le_sum fun v _ ↦ induce_degree_le G S v
        have h2 : ∑ v : {v : V // v ∈ S}, G.degree v.1 =
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ S), G.degree v := by
          refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ by simp [v.2])
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have h3 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ S), G.degree v ≤
            ∑ v : V, G.degree v :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        exact h1.trans (h2.symm ▸ h3)
      have h2le : 2 * p ≤ 2 * G.edgeFinset.card := by
        dsimp only [p]
        rw [← hhandS, ← hhandG]
        exact hsum_le
      omega
    have hedge : ((copyUnion G S n).edgeFinset.card : ℤ) =
        (n : ℤ) * (G.edgeFinset.card : ℤ) - ((n : ℤ) - 1) * (p : ℤ) := by
      have hn := congrArg (Nat.cast (R := ℤ)) (card_edgeFinset_copyUnion (G := G) S n)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp_le] at hn
      change ((copyUnion G S n).edgeFinset.card : ℤ) =
        (n : ℤ) * ((G.edgeFinset.card : ℤ) - (p : ℤ)) + (p : ℤ) at hn
      linarith
    have hmul : ((k ^ 2 : ℕ) : ℤ) ∣ ((n : ℤ) - 1) * (p : ℤ) := by
      have hsub : ((k ^ 2 : ℕ) : ℤ) ∣
          (n : ℤ) * (G.edgeFinset.card : ℤ) - ((copyUnion G S n).edgeFinset.card : ℤ) :=
        dvd_sub (dvd_mul_of_dvd_right hk2G _) hk2U
      have heq : (n : ℤ) * (G.edgeFinset.card : ℤ) - ((copyUnion G S n).edgeFinset.card : ℤ) =
          ((n : ℤ) - 1) * (p : ℤ) := by linarith
      rwa [← heq]
    exact Int.natCast_dvd.mp (dvd_div_gcd_of_dvd_mul (pow_pos hk 2) hmul)
  have hlcm_dvd : Nat.lcm L M ∣ ((n : ℤ) - 1).natAbs := Nat.lcm_dvd hL_dvd hM_dvd
  have hdvdZ : ((Nat.lcm L M : ℕ) : ℤ) ∣ (1 : ℤ) - (n : ℤ) := by
    have h1 := Int.natCast_dvd.mpr hlcm_dvd
    simpa [neg_sub] using dvd_neg.mpr h1
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvdZ)

/-- Corollary (`main_results.tex:208-210`): if the union of `n` copies of a $k$-NBC graph `G`
over a single edge `{u, v}` admits a $k$-NBC (`0 < k`), then `n ≡ 1 [MOD k ^ 2]`. -/
theorem one_edge_copyUnion_modEq_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {n k : ℕ} (hk : 0 < k) (hG : AdmitsKNBC G k)
    (hU : AdmitsKNBC (copyUnion G {u, v} n) k) :
    n ≡ 1 [MOD k ^ 2] := by
  classical
  have hmod := copyUnion_modEq_lcm_of_admitsKNBC hk hG hU
  dsimp only at hmod
  have hu : u ∈ ({u, v} : Finset V) := by simp
  have hv : v ∈ ({u, v} : Finset V) := by simp
  have hedge : (G.induce (({u, v} : Finset V) : Set V)).edgeFinset =
      {s(⟨u, hu⟩, ⟨v, hv⟩)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        Finset.mem_singleton, Sym2.eq_iff, Subtype.ext_iff]
      constructor
      · intro hab
        rcases a with ⟨a, ha⟩
        rcases b with ⟨b, hb⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        have hne : a ≠ b := G.ne_of_adj hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2]; exact hadj
        · rw [h1, h2]; exact hadj.symm
  have hp1 : (G.induce (({u, v} : Finset V) : Set V)).edgeFinset.card = 1 := by
    rw [hedge, Finset.card_singleton]
  have hM : k ^ 2 / Nat.gcd (G.induce (({u, v} : Finset V) : Set V)).edgeFinset.card (k ^ 2) =
      k ^ 2 := by
    rw [hp1, Nat.gcd_one_left, Nat.div_one]
  let L := ({u, v} : Finset V).attach.lcm fun x ↦
    k / Nat.gcd ((G.induce (({u, v} : Finset V) : Set V)).degree x) k
  let M := k ^ 2 / Nat.gcd (G.induce (({u, v} : Finset V) : Set V)).edgeFinset.card (k ^ 2)
  have hdvd : k ^ 2 ∣ Nat.lcm L M := by
    rw [← hM]
    exact Nat.dvd_lcm_right L M
  exact hmod.of_dvd hdvd

end CopyUnion

end Papers.arxiv_2509_06003
