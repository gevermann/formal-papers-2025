module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "Bounds on
   Elliptic Sombor and Euler Sombor indices of join and corona product of graphs",
   arXiv:2502.06277, https://arxiv.org/abs/2502.06277. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.Corona
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic Sombor and Euler Sombor Indices, Join and Corona Edge Decompositions

Definitions and structural edge-sum infrastructure for Bishal Sonar and Ravi Srivastava,
*"Bounds on Elliptic Sombor and Euler Sombor indices of join and corona product of graphs"*
(`arXiv:2502.06277`).

## Main declarations

- **Degree kernels and graph invariants**: `Papers.arxiv_2502_06277.ellipticSomborWeight`,
  `Papers.arxiv_2502_06277.eulerSomborWeight`,
  `Papers.arxiv_2502_06277.ellipticSomborIndex`,
  `Papers.arxiv_2502_06277.eulerSomborIndex`, with `_def`, `_comm`, `_self`, `_nonneg`, `_mono`,
  `_bot`, `Iso.*_eq`, `IsRegularOfDegree.*_eq`, and `[δ, Δ]` bounds.
- **Corona base-vertex degree**: `Papers.arxiv_2502_06277.degree_corona_inl`.
- **Edge-degree sum decompositions and monotone/regular laws**:
  `Papers.arxiv_2502_06277.edgeDegreeSum_join`,
  `Papers.arxiv_2502_06277.le_edgeDegreeSum_join_of_monotone`,
  `Papers.arxiv_2502_06277.edgeDegreeSum_join_le_of_monotone`,
  `Papers.arxiv_2502_06277.edgeDegreeSum_join_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2502_06277.edgeDegreeSum_corona`,
  `Papers.arxiv_2502_06277.le_edgeDegreeSum_corona_of_monotone`,
  `Papers.arxiv_2502_06277.edgeDegreeSum_corona_le_of_monotone`,
  `Papers.arxiv_2502_06277.edgeDegreeSum_corona_eq_of_isRegularOfDegree`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2502_06277

/-! ### 1. Elliptic Sombor and Euler Sombor Weights and Indices -/

section WeightsAndIndices

/-- The **elliptic Sombor degree weight** $(x + y)\sqrt{x^2 + y^2}$ on natural numbers. -/
noncomputable def ellipticSomborWeight (x y : ℕ) : ℝ :=
  ((x : ℝ) + (y : ℝ)) * Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)

/-- Definitional unfolding of `ellipticSomborWeight`. -/
theorem ellipticSomborWeight_def (x y : ℕ) :
    ellipticSomborWeight x y = ((x : ℝ) + (y : ℝ)) * Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) :=
  rfl

/-- Symmetry of `ellipticSomborWeight`. -/
theorem ellipticSomborWeight_comm (x y : ℕ) :
    ellipticSomborWeight x y = ellipticSomborWeight y x := by
  rw [ellipticSomborWeight_def, ellipticSomborWeight_def, add_comm (x : ℝ), add_comm ((x : ℝ) ^ 2)]

/-- Diagonal evaluation of `ellipticSomborWeight`: $(d + d)\sqrt{d^2 + d^2} = 2\sqrt{2}\, d^2$. -/
@[simp]
theorem ellipticSomborWeight_self (d : ℕ) :
    ellipticSomborWeight d d = 2 * Real.sqrt 2 * (d : ℝ) ^ 2 := by
  rw [ellipticSomborWeight_def, ← two_mul (d : ℝ), ← two_mul ((d : ℝ) ^ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg d)]
  ring

/-- Nonnegativity of `ellipticSomborWeight`. -/
theorem ellipticSomborWeight_nonneg (x y : ℕ) : 0 ≤ ellipticSomborWeight x y := by
  rw [ellipticSomborWeight_def]
  positivity

/-- Coordinatewise monotonicity of `ellipticSomborWeight`. -/
theorem ellipticSomborWeight_mono (x : ℕ) : Monotone (ellipticSomborWeight x) := by
  intro a b hab
  rw [ellipticSomborWeight_def, ellipticSomborWeight_def]
  have habr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  refine mul_le_mul (add_le_add le_rfl habr) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (by positivity)
  exact add_le_add le_rfl (pow_le_pow_left₀ (Nat.cast_nonneg a) habr 2)

/-- The **Euler Sombor degree weight** $\sqrt{x^2 + y^2 + xy}$ on natural numbers. -/
noncomputable def eulerSomborWeight (x y : ℕ) : ℝ :=
  Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (x : ℝ) * (y : ℝ))

/-- Definitional unfolding of `eulerSomborWeight`. -/
theorem eulerSomborWeight_def (x y : ℕ) :
    eulerSomborWeight x y = Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (x : ℝ) * (y : ℝ)) :=
  rfl

/-- Symmetry of `eulerSomborWeight`. -/
theorem eulerSomborWeight_comm (x y : ℕ) :
    eulerSomborWeight x y = eulerSomborWeight y x := by
  rw [eulerSomborWeight_def, eulerSomborWeight_def, add_comm ((x : ℝ) ^ 2), mul_comm (x : ℝ)]

/-- Diagonal evaluation of `eulerSomborWeight`: $\sqrt{d^2 + d^2 + d^2} = \sqrt{3}\, d$. -/
@[simp]
theorem eulerSomborWeight_self (d : ℕ) :
    eulerSomborWeight d d = Real.sqrt 3 * (d : ℝ) := by
  rw [eulerSomborWeight_def]
  have h : (d : ℝ) ^ 2 + (d : ℝ) ^ 2 + (d : ℝ) * (d : ℝ) = 3 * (d : ℝ) ^ 2 := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (Nat.cast_nonneg d)]

/-- Nonnegativity of `eulerSomborWeight`. -/
theorem eulerSomborWeight_nonneg (x y : ℕ) : 0 ≤ eulerSomborWeight x y := by
  rw [eulerSomborWeight_def]
  exact Real.sqrt_nonneg _

/-- Coordinatewise monotonicity of `eulerSomborWeight`. -/
theorem eulerSomborWeight_mono (x : ℕ) : Monotone (eulerSomborWeight x) := by
  intro a b hab
  rw [eulerSomborWeight_def, eulerSomborWeight_def]
  have habr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul_of_nonneg_left habr (Nat.cast_nonneg x)))
  exact add_le_add le_rfl (pow_le_pow_left₀ (Nat.cast_nonneg a) habr 2)

section GraphIndices
variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **elliptic Sombor index**
$ESO(G) = \sum_{uv \in E(G)} (d_G(u) + d_G(v))\sqrt{d_G(u)^2 + d_G(v)^2}$. -/
noncomputable def ellipticSomborIndex : ℝ :=
  G.edgeDegreeSum ellipticSomborWeight ellipticSomborWeight_comm

/-- Definitional unfolding of `ellipticSomborIndex`. -/
theorem ellipticSomborIndex_def :
    ellipticSomborIndex G = G.edgeDegreeSum ellipticSomborWeight ellipticSomborWeight_comm :=
  rfl

/-- The **Euler Sombor index**
$EU(G) = \sum_{uv \in E(G)} \sqrt{d_G(u)^2 + d_G(v)^2 + d_G(u)d_G(v)}$. -/
noncomputable def eulerSomborIndex : ℝ :=
  G.edgeDegreeSum eulerSomborWeight eulerSomborWeight_comm

/-- Definitional unfolding of `eulerSomborIndex`. -/
theorem eulerSomborIndex_def :
    eulerSomborIndex G = G.edgeDegreeSum eulerSomborWeight eulerSomborWeight_comm :=
  rfl

@[simp, grind =]
theorem ellipticSomborIndex_bot : ellipticSomborIndex (⊥ : SimpleGraph V) = 0 :=
  SimpleGraph.edgeDegreeSum_bot _ _

@[simp, grind =]
theorem eulerSomborIndex_bot : eulerSomborIndex (⊥ : SimpleGraph V) = 0 :=
  SimpleGraph.edgeDegreeSum_bot _ _

/-- Nonnegativity of `ellipticSomborIndex`. -/
theorem ellipticSomborIndex_nonneg : 0 ≤ ellipticSomborIndex G :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ ellipticSomborWeight_nonneg _ _

/-- Nonnegativity of `eulerSomborIndex`. -/
theorem eulerSomborIndex_nonneg : 0 ≤ eulerSomborIndex G :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ eulerSomborWeight_nonneg _ _

/-- Graph isomorphisms preserve `ellipticSomborIndex`. -/
theorem Iso.ellipticSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : ellipticSomborIndex G = ellipticSomborIndex H :=
  e.edgeDegreeSum_eq _ _

/-- Graph isomorphisms preserve `eulerSomborIndex`. -/
theorem Iso.eulerSomborIndex_eq [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) : eulerSomborIndex G = eulerSomborIndex H :=
  e.edgeDegreeSum_eq _ _

/-- Minimum-degree lower bound for `ellipticSomborIndex`. -/
theorem card_mul_ellipticSomborWeight_minDegree_le :
    (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (G.minDegree : ℝ) ^ 2) ≤ ellipticSomborIndex G := by
  simpa only [ellipticSomborWeight_self, ellipticSomborIndex_def] using
    G.card_mul_minDegree_le_edgeDegreeSum_of_monotone _ ellipticSomborWeight_mono

/-- Maximum-degree upper bound for `ellipticSomborIndex`. -/
theorem ellipticSomborIndex_le_card_mul_maxDegree :
    ellipticSomborIndex G ≤ (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (G.maxDegree : ℝ) ^ 2) := by
  simpa only [ellipticSomborWeight_self, ellipticSomborIndex_def] using
    G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone _ ellipticSomborWeight_mono

/-- Minimum-degree lower bound for `eulerSomborIndex`. -/
theorem card_mul_eulerSomborWeight_minDegree_le :
    (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (G.minDegree : ℝ)) ≤ eulerSomborIndex G := by
  simpa only [eulerSomborWeight_self, eulerSomborIndex_def] using
    G.card_mul_minDegree_le_edgeDegreeSum_of_monotone _ eulerSomborWeight_mono

/-- Maximum-degree upper bound for `eulerSomborIndex`. -/
theorem eulerSomborIndex_le_card_mul_maxDegree :
    eulerSomborIndex G ≤ (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (G.maxDegree : ℝ)) := by
  simpa only [eulerSomborWeight_self, eulerSomborIndex_def] using
    G.edgeDegreeSum_le_card_mul_maxDegree_of_monotone _ eulerSomborWeight_mono

end GraphIndices

section GraphIndicesRegular
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact formula for `ellipticSomborIndex` on a `d`-regular graph. -/
theorem IsRegularOfDegree.ellipticSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    ellipticSomborIndex G = (#G.edgeFinset : ℝ) * (2 * Real.sqrt 2 * (d : ℝ) ^ 2) := by
  rw [ellipticSomborIndex_def, h.edgeDegreeSum_eq, ellipticSomborWeight_self]

/-- Exact formula for `eulerSomborIndex` on a `d`-regular graph. -/
theorem IsRegularOfDegree.eulerSomborIndex_eq {d : ℕ} (h : G.IsRegularOfDegree d) :
    eulerSomborIndex G = (#G.edgeFinset : ℝ) * (Real.sqrt 3 * (d : ℝ)) := by
  rw [eulerSomborIndex_def, h.edgeDegreeSum_eq, eulerSomborWeight_self]

end GraphIndicesRegular

end WeightsAndIndices

/-! ### 2. Shared Monotonicity Helpers -/

section Helpers

private lemma monotone_symm_pair {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : w a₁ b₁ ≤ w a₂ b₂ := by
  calc w a₁ b₁ ≤ w a₁ b₂ := hmono a₁ hb
    _ = w b₂ a₁ := hw a₁ b₂
    _ ≤ w b₂ a₂ := hmono b₂ ha
    _ = w a₂ b₂ := hw b₂ a₂

private lemma edgeFinset_lift_sum_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) (c : ℕ) :
    (#G.edgeFinset : ℝ) * w (G.minDegree + c) (G.minDegree + c) ≤
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (G.degree u + c) (G.degree v + c), fun _ _ ↦ hw _ _⟩ e := by
  calc (#G.edgeFinset : ℝ) * w (G.minDegree + c) (G.minDegree + c)
      = ∑ _e ∈ G.edgeFinset, w (G.minDegree + c) (G.minDegree + c) := by simp [nsmul_eq_mul]
    _ ≤ ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ w (G.degree u + c) (G.degree v + c), fun _ _ ↦ hw _ _⟩ e := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with | _ u v =>
          exact monotone_symm_pair hw hmono
            (Nat.add_le_add_right (G.minDegree_le_degree u) c)
            (Nat.add_le_add_right (G.minDegree_le_degree v) c)

private lemma edgeFinset_lift_sum_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) (c : ℕ) :
    (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (G.degree u + c) (G.degree v + c), fun _ _ ↦ hw _ _⟩ e) ≤
      (#G.edgeFinset : ℝ) * w (G.maxDegree + c) (G.maxDegree + c) := by
  calc ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ w (G.degree u + c) (G.degree v + c), fun _ _ ↦ hw _ _⟩ e
      ≤ ∑ _e ∈ G.edgeFinset, w (G.maxDegree + c) (G.maxDegree + c) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with | _ u v =>
          exact monotone_symm_pair hw hmono
            (Nat.add_le_add_right (G.degree_le_maxDegree u) c)
            (Nat.add_le_add_right (G.degree_le_maxDegree v) c)
    _ = (#G.edgeFinset : ℝ) * w (G.maxDegree + c) (G.maxDegree + c) := by simp [nsmul_eq_mul]

private lemma edgeFinset_lift_sum_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : G.IsRegularOfDegree r) {w : ℕ → ℕ → ℝ}
    (hw : ∀ x y, w x y = w y x) (c : ℕ) :
    (∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ w (G.degree u + c) (G.degree v + c), fun _ _ ↦ hw _ _⟩ e) =
      (#G.edgeFinset : ℝ) * w (r + c) (r + c) := by
  calc ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ w (G.degree u + c) (G.degree v + c), fun _ _ ↦ hw _ _⟩ e
      = ∑ _e ∈ G.edgeFinset, w (r + c) (r + c) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ u v => simp [hr u, hr v]
    _ = (#G.edgeFinset : ℝ) * w (r + c) (r + c) := by simp [nsmul_eq_mul]

end Helpers

/-! ### 3. Edge-Degree Sum Decomposition and Bounds for Complete Joins -/

section JoinSums

private def joinCrossEmb {V₁ V₂ : Type*} : V₁ × V₂ ↪ Sym2 (V₁ ⊕ V₂) where
  toFun p := s(.inl p.1, .inr p.2)
  inj' p₁ p₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 Sum.inl_ne_inr

@[simp]
private lemma joinCrossEmb_apply {V₁ V₂ : Type*} (p : V₁ × V₂) :
    (joinCrossEmb : V₁ × V₂ ↪ Sym2 (V₁ ⊕ V₂)) p = s(.inl p.1, .inr p.2) := rfl

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact decomposition of `(G₁.join G₂).edgeDegreeSum w hw` into `G₁`-edges, `G₂`-edges, and
cross edges `V₁ × V₂`. -/
theorem edgeDegreeSum_join (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G₁.join G₂).edgeDegreeSum w hw =
      (∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
        fun _ _ ↦ hw _ _⟩ e) +
      (∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₂.degree u + Fintype.card V₁) (G₂.degree v + Fintype.card V₁),
        fun _ _ ↦ hw _ _⟩ e) +
      (∑ u : V₁, ∑ v : V₂,
        w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁)) := by
  classical
  let s₁ : Finset (Sym2 (V₁ ⊕ V₂)) :=
    G₁.edgeFinset.map (⟨Sum.inl, Sum.inl_injective⟩ : V₁ ↪ V₁ ⊕ V₂).sym2Map
  let s₂ : Finset (Sym2 (V₁ ⊕ V₂)) :=
    G₂.edgeFinset.map (⟨Sum.inr, Sum.inr_injective⟩ : V₂ ↪ V₁ ⊕ V₂).sym2Map
  let s₃ : Finset (Sym2 (V₁ ⊕ V₂)) := (Finset.univ ×ˢ Finset.univ).map joinCrossEmb
  have h12 : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_map.mp he₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨e₂, _, hEq⟩
    induction e₁ using Sym2.ind with | _ u₁ u₂ =>
    induction e₂ using Sym2.ind with | _ v₁ v₂ =>
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl h
  have h13 : Disjoint s₁ s₃ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₃
    rcases Finset.mem_map.mp he₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp he₃ with ⟨⟨u, v⟩, _, hEq⟩
    induction e₁ using Sym2.ind with | _ u₁ u₂ =>
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
  have h23 : Disjoint s₂ s₃ := by
    rw [Finset.disjoint_left]
    intro e he₂ he₃
    rcases Finset.mem_map.mp he₂ with ⟨e₂, _, rfl⟩
    rcases Finset.mem_map.mp he₃ with ⟨⟨u, v⟩, _, hEq⟩
    induction e₂ using Sym2.ind with | _ v₁ v₂ =>
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
  have hedge : (G₁.join G₂).edgeFinset = s₁ ∪ s₂ ∪ s₃ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      s₁, s₂, s₃, Function.Embedding.sym2Map_apply, joinCrossEmb_apply]
    rcases x with u | v <;> rcases y with u' | v'
    · constructor
      · intro h
        exact Or.inl (Or.inl ⟨s(u, u'), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩)
      · rintro ((⟨e₁, he₁, heq⟩ | ⟨e₂, _, heq⟩) | ⟨⟨a, b⟩, heq⟩)
        · induction e₁ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact SimpleGraph.mem_edgeFinset.mp he₁
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact (SimpleGraph.mem_edgeFinset.mp he₁).symm
        · induction e₂ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inr_ne_inl
        · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h Sum.inr_ne_inl
    · constructor
      · intro _
        exact Or.inr ⟨(u, v'), rfl⟩
      · intro _; exact SimpleGraph.join_adj_inl_inr u v'
    · constructor
      · intro _
        exact Or.inr ⟨(u', v), Sym2.eq_swap⟩
      · intro _; exact SimpleGraph.join_adj_inr_inl v u'
    · constructor
      · intro h
        exact Or.inl (Or.inr ⟨s(v, v'), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩)
      · rintro ((⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩) | ⟨⟨a, b⟩, heq⟩)
        · induction e₁ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
        · induction e₂ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inr.inj ha; cases Sum.inr.inj hb
              exact SimpleGraph.mem_edgeFinset.mp he₂
            · cases Sum.inr.inj ha; cases Sum.inr.inj hb
              exact (SimpleGraph.mem_edgeFinset.mp he₂).symm
        · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
  rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def, hedge,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.sum_union h12]
  have hs1 : ∑ e ∈ s₁, Sym2.lift ⟨fun x y ↦
      w ((G₁.join G₂).degree x) ((G₁.join G₂).degree y), fun _ _ ↦ hw _ _⟩ e =
      ∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
        fun _ _ ↦ hw _ _⟩ e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u₁ u₂ =>
      simp [SimpleGraph.degree_join_inl]
  have hs2 : ∑ e ∈ s₂, Sym2.lift ⟨fun x y ↦
      w ((G₁.join G₂).degree x) ((G₁.join G₂).degree y), fun _ _ ↦ hw _ _⟩ e =
      ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₂.degree u + Fintype.card V₁) (G₂.degree v + Fintype.card V₁),
        fun _ _ ↦ hw _ _⟩ e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ v₁ v₂ =>
      simp [SimpleGraph.degree_join_inr]
  have hs3 : ∑ e ∈ s₃, Sym2.lift ⟨fun x y ↦
      w ((G₁.join G₂).degree x) ((G₁.join G₂).degree y), fun _ _ ↦ hw _ _⟩ e =
      ∑ u : V₁, ∑ v : V₂,
        w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁) := by
    rw [Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [SimpleGraph.degree_join_inl, SimpleGraph.degree_join_inr]
  rw [hs1, hs2, hs3]

/-- Monotone minimum-degree lower bound for `(G₁.join G₂).edgeDegreeSum w hw`. -/
theorem le_edgeDegreeSum_join_of_monotone {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) :
    (#G₁.edgeFinset : ℝ) * w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂) +
      (#G₂.edgeFinset : ℝ) * w (G₂.minDegree + Fintype.card V₁) (G₂.minDegree + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + Fintype.card V₁) ≤
      (G₁.join G₂).edgeDegreeSum w hw := by
  rw [edgeDegreeSum_join G₁ G₂ w hw]
  have h1 := edgeFinset_lift_sum_ge G₁ hw hmono (Fintype.card V₂)
  have h2 := edgeFinset_lift_sum_ge G₂ hw hmono (Fintype.card V₁)
  have h3 : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
      w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + Fintype.card V₁) ≤
      ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁) := by
    calc (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + Fintype.card V₁)
        = ∑ _u : V₁, ∑ _v : V₂,
            w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + Fintype.card V₁) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ u : V₁, ∑ v : V₂,
            w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            monotone_symm_pair hw hmono
              (Nat.add_le_add_right (G₁.minDegree_le_degree u) _)
              (Nat.add_le_add_right (G₂.minDegree_le_degree v) _)
  exact add_le_add (add_le_add h1 h2) h3

/-- Monotone maximum-degree upper bound for `(G₁.join G₂).edgeDegreeSum w hw`. -/
theorem edgeDegreeSum_join_le_of_monotone {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) :
    (G₁.join G₂).edgeDegreeSum w hw ≤
      (#G₁.edgeFinset : ℝ) * w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) +
      (#G₂.edgeFinset : ℝ) * w (G₂.maxDegree + Fintype.card V₁) (G₂.maxDegree + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + Fintype.card V₁) := by
  rw [edgeDegreeSum_join G₁ G₂ w hw]
  have h1 := edgeFinset_lift_sum_le G₁ hw hmono (Fintype.card V₂)
  have h2 := edgeFinset_lift_sum_le G₂ hw hmono (Fintype.card V₁)
  have h3 : ∑ u : V₁, ∑ v : V₂,
        w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁) ≤
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + Fintype.card V₁) := by
    calc ∑ u : V₁, ∑ v : V₂,
            w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁)
        ≤ ∑ _u : V₁, ∑ _v : V₂,
            w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + Fintype.card V₁) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            monotone_symm_pair hw hmono
              (Nat.add_le_add_right (G₁.degree_le_maxDegree u) _)
              (Nat.add_le_add_right (G₂.degree_le_maxDegree v) _)
      _ = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
            w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + Fintype.card V₁) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact add_le_add (add_le_add h1 h2) h3

end JoinSums

section JoinSumsRegular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact formula for `(G₁.join G₂).edgeDegreeSum w hw` when `G₁` is `r₁`-regular and `G₂` is
`r₂`-regular. -/
theorem edgeDegreeSum_join_eq_of_isRegularOfDegree {r₁ r₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G₁.join G₂).edgeDegreeSum w hw =
      (#G₁.edgeFinset : ℝ) * w (r₁ + Fintype.card V₂) (r₁ + Fintype.card V₂) +
      (#G₂.edgeFinset : ℝ) * w (r₂ + Fintype.card V₁) (r₂ + Fintype.card V₁) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (r₁ + Fintype.card V₂) (r₂ + Fintype.card V₁) := by
  rw [edgeDegreeSum_join G₁ G₂ w hw, edgeFinset_lift_sum_regular h₁ hw (Fintype.card V₂),
    edgeFinset_lift_sum_regular h₂ hw (Fintype.card V₁)]
  have h3 : ∑ u : V₁, ∑ v : V₂,
        w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁) =
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (r₁ + Fintype.card V₂) (r₂ + Fintype.card V₁) := by
    calc ∑ u : V₁, ∑ v : V₂,
            w (G₁.degree u + Fintype.card V₂) (G₂.degree v + Fintype.card V₁)
        = ∑ _u : V₁, ∑ _v : V₂, w (r₁ + Fintype.card V₂) (r₂ + Fintype.card V₁) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [h₁ u, h₂ v]
      _ = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
            w (r₁ + Fintype.card V₂) (r₂ + Fintype.card V₁) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [h3]

end JoinSumsRegular

/-! ### 4. Corona Base Degree, Edge-Degree Sum Decomposition, and Bounds -/

section CoronaSums

private def coronaFiberEmb {V₁ V₂ : Type*} : V₁ × Sym2 V₂ ↪ Sym2 (V₁ ⊕ (V₁ × V₂)) where
  toFun p := Sym2.map (fun w ↦ Sum.inr (p.1, w)) p.2
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨u₁, e₁⟩
    rcases p₂ with ⟨u₂, e₂⟩
    induction e₁ using Sym2.ind with | _ w₁ w₁' =>
    induction e₂ using Sym2.ind with | _ w₂ w₂' =>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hu, hw⟩ := Prod.mk.inj (Sum.inr.inj h1)
        obtain ⟨_, hw'⟩ := Prod.mk.inj (Sum.inr.inj h2)
        subst hu hw hw'; rfl
      · obtain ⟨hu, hw⟩ := Prod.mk.inj (Sum.inr.inj h1)
        obtain ⟨_, hw'⟩ := Prod.mk.inj (Sum.inr.inj h2)
        subst hu hw hw'; exact Prod.ext rfl Sym2.eq_swap

@[simp]
private lemma coronaFiberEmb_apply {V₁ V₂ : Type*} (p : V₁ × Sym2 V₂) :
    (coronaFiberEmb : V₁ × Sym2 V₂ ↪ Sym2 (V₁ ⊕ (V₁ × V₂))) p =
      Sym2.map (fun w ↦ Sum.inr (p.1, w)) p.2 := rfl

private def coronaSpokeEmb {V₁ V₂ : Type*} : V₁ × V₂ ↪ Sym2 (V₁ ⊕ (V₁ × V₂)) where
  toFun p := s(.inl p.1, .inr p)
  inj' p₁ p₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · exact absurd h1 Sum.inl_ne_inr

@[simp]
private lemma coronaSpokeEmb_apply {V₁ V₂ : Type*} (p : V₁ × V₂) :
    (coronaSpokeEmb : V₁ × V₂ ↪ Sym2 (V₁ ⊕ (V₁ × V₂))) p = s(.inl p.1, .inr p) := rfl

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- The degree of a base vertex `Sum.inl u` in `G₁.corona G₂` is `G₁.degree u + Fintype.card V₂`.
-/
theorem degree_corona_inl (u : V₁) :
    (G₁.corona G₂).degree (.inl u) = G₁.degree u + Fintype.card V₂ := by
  let emb : V₂ ↪ V₁ × V₂ := ⟨Prod.mk u, Prod.mk_right_injective u⟩
  have hnb : (G₁.corona G₂).neighborFinset (.inl u) =
      (G₁.neighborFinset u).disjSum (Finset.univ.map emb) := by
    ext (v | ⟨v, w⟩)
    · simp
    · simp [emb, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_map,
    Finset.card_univ, SimpleGraph.card_neighborFinset_eq_degree]

/-- Exact decomposition of `(G₁.corona G₂).edgeDegreeSum w hw` into `G₁`-edges, `n₁` copies of
`G₂`-edges, and crown spoke edges `V₁ × V₂`. -/
theorem edgeDegreeSum_corona (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G₁.corona G₂).edgeDegreeSum w hw =
      (∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
        fun _ _ ↦ hw _ _⟩ e) +
      (Fintype.card V₁ : ℝ) * (∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₂.degree u + 1) (G₂.degree v + 1),
        fun _ _ ↦ hw _ _⟩ e) +
      (∑ u : V₁, ∑ v : V₂,
        w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1)) := by
  classical
  let s₁ : Finset (Sym2 (V₁ ⊕ (V₁ × V₂))) :=
    G₁.edgeFinset.map (⟨Sum.inl, Sum.inl_injective⟩ : V₁ ↪ V₁ ⊕ (V₁ × V₂)).sym2Map
  let s₂ : Finset (Sym2 (V₁ ⊕ (V₁ × V₂))) := (Finset.univ ×ˢ G₂.edgeFinset).map coronaFiberEmb
  let s₃ : Finset (Sym2 (V₁ ⊕ (V₁ × V₂))) := (Finset.univ ×ˢ Finset.univ).map coronaSpokeEmb
  have h12 : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_map.mp he₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨⟨u, e₂⟩, _, hEq⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl h
  have h13 : Disjoint s₁ s₃ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₃
    rcases Finset.mem_map.mp he₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_map.mp he₃ with ⟨⟨u, v⟩, _, hEq⟩
    induction e₁ using Sym2.ind with | _ a b =>
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
  have h23 : Disjoint s₂ s₃ := by
    rw [Finset.disjoint_left]
    intro e he₂ he₃
    rcases Finset.mem_map.mp he₂ with ⟨⟨u, e₂⟩, _, rfl⟩
    rcases Finset.mem_map.mp he₃ with ⟨⟨a, b⟩, _, hEq⟩
    induction e₂ using Sym2.ind with | _ c d =>
      rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
  have hedge : (G₁.corona G₂).edgeFinset = s₁ ∪ s₂ ∪ s₃ := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      s₁, s₂, s₃, Function.Embedding.sym2Map_apply, coronaFiberEmb_apply, coronaSpokeEmb_apply]
    rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩
    · constructor
      · intro h
        exact Or.inl (Or.inl ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h, rfl⟩)
      · rintro ((⟨e₁, he₁, heq⟩ | ⟨⟨a, e₂⟩, _, heq⟩) | ⟨⟨a, b⟩, heq⟩)
        · induction e₁ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact SimpleGraph.mem_edgeFinset.mp he₁
            · cases Sum.inl.inj ha; cases Sum.inl.inj hb
              exact (SimpleGraph.mem_edgeFinset.mp he₁).symm
        · induction e₂ using Sym2.ind with | _ c d =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inr_ne_inl
        · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h Sum.inr_ne_inl
    · constructor
      · intro h
        change u = v at h
        subst h
        exact Or.inr ⟨(u, z), rfl⟩
      · rintro ((⟨e₁, _, heq⟩ | ⟨⟨a, e₂⟩, _, heq⟩) | ⟨⟨a, b⟩, heq⟩)
        · induction e₁ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
        · induction e₂ using Sym2.ind with | _ c d =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h Sum.inr_ne_inl
        · rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨h, _⟩
          · cases Sum.inl.inj ha; cases (Prod.mk.inj (Sum.inr.inj hb)).1
            rfl
          · exact absurd h Sum.inl_ne_inr
    · constructor
      · intro h
        change u = v at h
        subst h
        exact Or.inr ⟨(u, w), Sym2.eq_swap⟩
      · rintro ((⟨e₁, _, heq⟩ | ⟨⟨a, e₂⟩, _, heq⟩) | ⟨⟨a, b⟩, heq⟩)
        · induction e₁ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h Sum.inl_ne_inr
        · induction e₂ using Sym2.ind with | _ c d =>
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inr_ne_inl
        · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨ha, hb⟩
          · exact absurd h Sum.inl_ne_inr
          · cases Sum.inl.inj ha; cases (Prod.mk.inj (Sum.inr.inj hb)).1
            rfl
    · constructor
      · rintro ⟨rfl, hwz⟩
        exact Or.inl (Or.inr ⟨(u, s(w, z)), SimpleGraph.mem_edgeFinset.mpr hwz, rfl⟩)
      · rintro ((⟨e₁, _, heq⟩ | ⟨⟨a, e₂⟩, he₂, heq⟩) | ⟨⟨a, b⟩, heq⟩)
        · induction e₁ using Sym2.ind with | _ a b =>
            rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
        · induction e₂ using Sym2.ind with | _ c d =>
            rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · obtain ⟨hu, hw'⟩ := Prod.mk.inj (Sum.inr.inj ha)
              obtain ⟨hv, hz'⟩ := Prod.mk.inj (Sum.inr.inj hb)
              subst hu hv hw' hz'
              exact ⟨rfl, SimpleGraph.mem_edgeFinset.mp he₂⟩
            · obtain ⟨hu, hw'⟩ := Prod.mk.inj (Sum.inr.inj ha)
              obtain ⟨hv, hz'⟩ := Prod.mk.inj (Sum.inr.inj hb)
              subst hu hv hw' hz'
              exact ⟨rfl, (SimpleGraph.mem_edgeFinset.mp he₂).symm⟩
        · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h Sum.inl_ne_inr
  rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def, hedge,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.sum_union h12]
  have hs1 : ∑ e ∈ s₁, Sym2.lift ⟨fun x y ↦
      w ((G₁.corona G₂).degree x) ((G₁.corona G₂).degree y), fun _ _ ↦ hw _ _⟩ e =
      ∑ e ∈ G₁.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₁.degree u + Fintype.card V₂) (G₁.degree v + Fintype.card V₂),
        fun _ _ ↦ hw _ _⟩ e := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u₁ u₂ =>
      simp [degree_corona_inl]
  have hs2 : ∑ e ∈ s₂, Sym2.lift ⟨fun x y ↦
      w ((G₁.corona G₂).degree x) ((G₁.corona G₂).degree y), fun _ _ ↦ hw _ _⟩ e =
      (Fintype.card V₁ : ℝ) * (∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
        w (G₂.degree u + 1) (G₂.degree v + 1),
        fun _ _ ↦ hw _ _⟩ e) := by
    rw [Finset.sum_map, Finset.sum_product]
    calc ∑ u : V₁, ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun x y ↦
          w ((G₁.corona G₂).degree x) ((G₁.corona G₂).degree y), fun _ _ ↦ hw _ _⟩
          (coronaFiberEmb (u, e))
        = ∑ _u : V₁, ∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
            w (G₂.degree u + 1) (G₂.degree v + 1), fun _ _ ↦ hw _ _⟩ e := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ v₁ v₂ =>
            simp [PaperLib.SimpleGraph.degree_corona_inr, add_comm 1]
      _ = (Fintype.card V₁ : ℝ) * (∑ e ∈ G₂.edgeFinset, Sym2.lift ⟨fun u v ↦
            w (G₂.degree u + 1) (G₂.degree v + 1), fun _ _ ↦ hw _ _⟩ e) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hs3 : ∑ e ∈ s₃, Sym2.lift ⟨fun x y ↦
      w ((G₁.corona G₂).degree x) ((G₁.corona G₂).degree y), fun _ _ ↦ hw _ _⟩ e =
      ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1) := by
    rw [Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [degree_corona_inl, PaperLib.SimpleGraph.degree_corona_inr, add_comm 1]
  rw [hs1, hs2, hs3]

/-- Monotone minimum-degree lower bound for `(G₁.corona G₂).edgeDegreeSum w hw`. -/
theorem le_edgeDegreeSum_corona_of_monotone {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) :
    (#G₁.edgeFinset : ℝ) * w (G₁.minDegree + Fintype.card V₂) (G₁.minDegree + Fintype.card V₂) +
      (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * w (G₂.minDegree + 1) (G₂.minDegree + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + 1) ≤
      (G₁.corona G₂).edgeDegreeSum w hw := by
  rw [edgeDegreeSum_corona G₁ G₂ w hw]
  have h1 := edgeFinset_lift_sum_ge G₁ hw hmono (Fintype.card V₂)
  have h2 := mul_le_mul_of_nonneg_left (edgeFinset_lift_sum_ge G₂ hw hmono 1)
    (Nat.cast_nonneg (Fintype.card V₁))
  have h3 : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
      w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + 1) ≤
      ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1) := by
    calc (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + 1)
        = ∑ _u : V₁, ∑ _v : V₂, w (G₁.minDegree + Fintype.card V₂) (G₂.minDegree + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            monotone_symm_pair hw hmono
              (Nat.add_le_add_right (G₁.minDegree_le_degree u) _)
              (Nat.add_le_add_right (G₂.minDegree_le_degree v) _)
  rw [mul_assoc (Fintype.card V₁ : ℝ)]
  exact add_le_add (add_le_add h1 h2) h3

/-- Monotone maximum-degree upper bound for `(G₁.corona G₂).edgeDegreeSum w hw`. -/
theorem edgeDegreeSum_corona_le_of_monotone {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hmono : ∀ x, Monotone (w x)) :
    (G₁.corona G₂).edgeDegreeSum w hw ≤
      (#G₁.edgeFinset : ℝ) * w (G₁.maxDegree + Fintype.card V₂) (G₁.maxDegree + Fintype.card V₂) +
      (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * w (G₂.maxDegree + 1) (G₂.maxDegree + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + 1) := by
  rw [edgeDegreeSum_corona G₁ G₂ w hw]
  have h1 := edgeFinset_lift_sum_le G₁ hw hmono (Fintype.card V₂)
  have h2 := mul_le_mul_of_nonneg_left (edgeFinset_lift_sum_le G₂ hw hmono 1)
    (Nat.cast_nonneg (Fintype.card V₁))
  have h3 : ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1) ≤
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + 1) := by
    calc ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1)
        ≤ ∑ _u : V₁, ∑ _v : V₂, w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + 1) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            monotone_symm_pair hw hmono
              (Nat.add_le_add_right (G₁.degree_le_maxDegree u) _)
              (Nat.add_le_add_right (G₂.degree_le_maxDegree v) _)
      _ = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
            w (G₁.maxDegree + Fintype.card V₂) (G₂.maxDegree + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [mul_assoc (Fintype.card V₁ : ℝ)]
  exact add_le_add (add_le_add h1 h2) h3

end CoronaSums

section CoronaSumsRegular

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Exact formula for `(G₁.corona G₂).edgeDegreeSum w hw` when `G₁` is `r₁`-regular and `G₂` is
`r₂`-regular. -/
theorem edgeDegreeSum_corona_eq_of_isRegularOfDegree {r₁ r₂ : ℕ}
    (h₁ : G₁.IsRegularOfDegree r₁) (h₂ : G₂.IsRegularOfDegree r₂)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (G₁.corona G₂).edgeDegreeSum w hw =
      (#G₁.edgeFinset : ℝ) * w (r₁ + Fintype.card V₂) (r₁ + Fintype.card V₂) +
      (Fintype.card V₁ : ℝ) * (#G₂.edgeFinset : ℝ) * w (r₂ + 1) (r₂ + 1) +
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (r₁ + Fintype.card V₂) (r₂ + 1) := by
  rw [edgeDegreeSum_corona G₁ G₂ w hw, edgeFinset_lift_sum_regular h₁ hw (Fintype.card V₂),
    edgeFinset_lift_sum_regular h₂ hw 1, mul_assoc (Fintype.card V₁ : ℝ)]
  have h3 : ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1) =
      (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
        w (r₁ + Fintype.card V₂) (r₂ + 1) := by
    calc ∑ u : V₁, ∑ v : V₂, w (G₁.degree u + Fintype.card V₂) (G₂.degree v + 1)
        = ∑ _u : V₁, ∑ _v : V₂, w (r₁ + Fintype.card V₂) (r₂ + 1) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [h₁ u, h₂ v]
      _ = (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
            w (r₁ + Fintype.card V₂) (r₂ + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [h3]

end CoronaSumsRegular

end Papers.arxiv_2502_06277
