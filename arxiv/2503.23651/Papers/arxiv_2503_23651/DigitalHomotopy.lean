module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.HomotopyGroupIso

/-!
# Digital Second Homotopy Group `π₂(G, x₀)` and Isomorphisms via the Clique Complex

This module formalizes the digital-topology theorem from Section 9 (`\label{sec: future work}`,
`main.tex`, lines 2255–2266) of Lupton, Scoville, and Staecker
(`arXiv:2503.23651v2`) under standard Lean axioms: for any digital image modeled as a based simple
graph `(G, x₀)` and its Whitney clique complex `\mathrm{cl}(G)`, there is a canonical chain of
group isomorphisms

`π₂^{\mathrm{dig}}(G, x₀) ≃* F(\mathrm{cl}(G), x₀) ≃* π₂(|\mathrm{cl}(G)|, x₀)`.

## Main declarations

- `Papers.arxiv_2503_23651.IsDigitalMap`:
  reflexive-adjacency-preserving maps `G → H` between simple graphs (`G.Adj u v → f u = f v ∨
  H.Adj (f u) (f v)`).
- `Papers.arxiv_2503_23651.DigitalSphere`,
  `Papers.arxiv_2503_23651.digitalSphereEquivFaceSphere`:
  based digital spheres `(G_{m, n}, ∂) → (G, x₀)` on the strong rectangular grid `gridCliqueGraph`
  and their bijection with `FaceSphere G.cliqueComplex x₀ m n`.
- `Papers.arxiv_2503_23651.digitalCylinderGraph`,
  `Papers.arxiv_2503_23651.DigitalHomotopic`,
  `Papers.arxiv_2503_23651.digitalHomotopic_iff_contiguityEquiv`:
  the strong digital cylinder `G_{m, n} ⊠ I_k`, boundary-relative digital homotopy, and its exact
  equivalence with contiguity equivalence in `G.cliqueComplex`.
- `Papers.arxiv_2503_23651.DigitalExtHomotopic`,
  `Papers.arxiv_2503_23651.DigitalPi2`,
  `Papers.arxiv_2503_23651.instCommGroupDigitalPi2`:
  the digital second homotopy group `π₂(G, x₀)` modulo trivial-extension digital homotopy and its
  abelian group structure.
- `Papers.arxiv_2503_23651.digitalPi2MulEquivFaceGroup`,
  `Papers.arxiv_2503_23651.digitalPi2MulEquivPi2`:
  the group isomorphisms `DigitalPi2 G x₀ ≃* FaceGroup G.cliqueComplex x₀` and
  `DigitalPi2 G x₀ ≃* π_ 2 (Realization G.cliqueComplex) (G.cliqueComplex.vertex x₀)`.

## Source correspondence

- Section 9 `introtheorem` (`main.tex`, lines 2255–2266):
  `IsDigitalMap`, `DigitalSphere`, `digitalSphereEquivFaceSphere`, `digitalCylinderGraph`,
  `DigitalHomotopic`, `digitalHomotopic_iff_contiguityEquiv`, `DigitalExtHomotopic`,
  `DigitalPi2`, `instCommGroupDigitalPi2`, `digitalPi2MulEquivFaceGroup`, `digitalPi2MulEquivPi2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open scoped Topology
open Topology.Homotopy PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Digital Maps and Clique-Complex Simplicial Maps -/

/-- A function `f : α → β` between simple graphs `G` and `H` is a **digital map**
(reflexive-graph homomorphism / digitally continuous map) when adjacent vertices map either to
equal vertices or to adjacent vertices. -/
def IsDigitalMap {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (f : α → β) : Prop :=
  ∀ ⦃u v : α⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)

theorem isDigitalMap_def {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (f : α → β) :
    IsDigitalMap G H f = ∀ ⦃u v : α⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v) := by rfl

@[simp, grind =]
theorem isDigitalMap_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {f : α → β} :
    IsDigitalMap G H f ↔ ∀ ⦃u v : α⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v) := Iff.rfl

theorem IsDigitalMap.id {α : Type*} (G : SimpleGraph α) : IsDigitalMap G G _root_.id :=
  fun _ _ hadj ↦ Or.inr hadj

theorem IsDigitalMap.const {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (b : β) :
    IsDigitalMap G H (fun _ ↦ b) :=
  fun _ _ _ ↦ Or.inl rfl

theorem IsDigitalMap.comp {α β γ : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {K : SimpleGraph γ} {g : β → γ} {f : α → β}
    (hg : IsDigitalMap H K g) (hf : IsDigitalMap G H f) :
    IsDigitalMap G K (g ∘ f) := by
  intro u v hadj
  rcases hf hadj with heq | hadj'
  · exact Or.inl (congrArg g heq)
  · exact hg hadj'

/-- A map `f : α → β` is digital from `G` to `H` if and only if it sends every face of
`G.cliqueComplex` to a face of `H.cliqueComplex`. -/
theorem isDigitalMap_iff_image_mem_cliqueComplex {α β : Type*} [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} {f : α → β} :
    IsDigitalMap G H f ↔ ∀ ⦃σ : Finset α⦄, σ ∈ G.cliqueComplex → σ.image f ∈ H.cliqueComplex := by
  refine ⟨fun hf σ hσ ↦ (G.cliqueComplexMap f hf).map_face hσ, fun h u v hadj ↦ ?_⟩
  have hne : u ∉ ({v} : Finset α) := by simp [G.ne_of_adj hadj]
  let σ : Finset α := Finset.cons u {v} hne
  have hσ : σ ∈ G.cliqueComplex := by
    rw [SimpleGraph.mem_cliqueComplex_iff]
    refine ⟨Finset.cons_nonempty hne, fun x hx y hy hxy ↦ ?_⟩
    simp only [σ, Finset.coe_cons, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy
  obtain ⟨_, hcl⟩ := SimpleGraph.mem_cliqueComplex_iff.mp (h hσ)
  rcases eq_or_ne (f u) (f v) with heq | hne_f
  · exact Or.inl heq
  · refine Or.inr (hcl ?_ ?_ hne_f)
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_cons_self u {v}))
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f
        (Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self v))))

/-! ### 2. Based Digital Spheres and Operations -/

/-- A **based digital `2`-sphere** `(G_{m, n}, ∂G_{m, n}) → (G, x₀)` in a simple graph `G`: a
digital map out of the strong rectangular grid `gridCliqueGraph m n` sending every boundary vertex
of `rectBoundary m n` to `x₀`. -/
structure DigitalSphere {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) (m n : ℕ) where
  /-- Underlying vertex function on `Fin (m + 1) × Fin (n + 1)`. -/
  toFun : Fin (m + 1) × Fin (n + 1) → ι
  /-- Digital continuity with respect to `gridCliqueGraph m n` and `G`. -/
  isDigital : IsDigitalMap (gridCliqueGraph m n) G toFun
  /-- Every vertex on `∂(I_m × I_n)` maps to `x₀`. -/
  map_boundary :
    ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → toFun p = x₀

namespace DigitalSphere

variable {ι : Type*} {G : SimpleGraph ι} {x₀ : ι}

instance instFunLike {m n : ℕ} :
    FunLike (DigitalSphere G x₀ m n) (Fin (m + 1) × Fin (n + 1)) ι where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {m n : ℕ} {f g : DigitalSphere G x₀ m n} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_mk {m n : ℕ} (f : Fin (m + 1) × Fin (n + 1) → ι)
    (hd : IsDigitalMap (gridCliqueGraph m n) G f)
    (hb : ∀ ⦃p : Fin (m + 1) × Fin (n + 1)⦄, p ∈ (rectBoundary m n).vertices → f p = x₀) :
    ⇑(DigitalSphere.mk f hd hb) = f := by rfl

@[simp, grind =]
theorem apply_zero_left {m n : ℕ} (f : DigitalSphere G x₀ m n) (j : Fin (n + 1)) :
    f (0, j) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inl (Or.inl rfl)))

@[simp, grind =]
theorem apply_last_left {m n : ℕ} (f : DigitalSphere G x₀ m n) (j : Fin (n + 1)) :
    f (Fin.last m, j) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inl (Or.inr rfl)))

@[simp, grind =]
theorem apply_zero_right {m n : ℕ} (f : DigitalSphere G x₀ m n) (i : Fin (m + 1)) :
    f (i, 0) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inr (Or.inl rfl)))

@[simp, grind =]
theorem apply_last_right {m n : ℕ} (f : DigitalSphere G x₀ m n) (i : Fin (m + 1)) :
    f (i, Fin.last n) = x₀ :=
  f.map_boundary (mem_vertices_rectBoundary.mpr (Or.inr (Or.inr rfl)))

/-- Constant digital sphere sending every grid vertex to `x₀`. -/
def const (G : SimpleGraph ι) (x₀ : ι) (m n : ℕ) : DigitalSphere G x₀ m n where
  toFun _ := x₀
  isDigital := IsDigitalMap.const _ _ x₀
  map_boundary _ _ := rfl

@[simp, grind =]
theorem const_apply (G : SimpleGraph ι) (x₀ : ι) (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) :
    const G x₀ m n p = x₀ := by rfl

/-- Cast the domain dimensions of a digital sphere along `m = m'` and `n = n'`. -/
def cast {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (f : DigitalSphere G x₀ m n) :
    DigitalSphere G x₀ m' n' :=
  hm ▸ hn ▸ f

@[simp, grind =]
theorem cast_apply {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (f : DigitalSphere G x₀ m n)
    (p : Fin (m' + 1) × Fin (n' + 1)) :
    f.cast hm hn p = f (Fin.cast (congrArg (· + 1) hm.symm) p.1,
      Fin.cast (congrArg (· + 1) hn.symm) p.2) := by
  subst hm; subst hn; rfl

@[simp]
theorem cast_rfl {m n : ℕ} (f : DigitalSphere G x₀ m n) : f.cast rfl rfl = f := by rfl

/-- Trivial extension of a digital sphere padding `r` right columns and `s` top rows with `x₀`. -/
def trivialExt {m n : ℕ} (f : DigitalSphere G x₀ m n) (r s : ℕ) :
    DigitalSphere G x₀ (m + r) (n + s) where
  toFun p := f (intervalShrinkIter m (Fin.last m) r p.1, intervalShrinkIter n (Fin.last n) s p.2)
  isDigital := by
    refine f.isDigital.comp fun u v hadj ↦ ?_
    let u' : Fin (m + 1) × Fin (n + 1) :=
      (intervalShrinkIter m (Fin.last m) r u.1, intervalShrinkIter n (Fin.last n) s u.2)
    let v' : Fin (m + 1) × Fin (n + 1) :=
      (intervalShrinkIter m (Fin.last m) r v.1, intervalShrinkIter n (Fin.last n) s v.2)
    rcases eq_or_ne u' v' with heq | hne
    · exact Or.inl heq
    · refine Or.inr (gridCliqueGraph_adj.mpr ⟨hne, ?_⟩)
      have hmax := (gridCliqueGraph_adj.mp hadj).2
      rw [max_le_iff, abs_le, abs_le] at hmax ⊢
      simp only [val_intervalShrinkIter_last_apply]
      split_ifs <;> omega
  map_boundary p hp := by
    apply f.map_boundary
    rw [mem_vertices_rectBoundary] at hp ⊢
    rcases hp with (h | h) | (h | h)
    · exact Or.inl (Or.inl (by simp [h]))
    · exact Or.inl (Or.inr (by simp [h]))
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))

@[simp, grind =]
theorem trivialExt_apply {m n : ℕ} (f : DigitalSphere G x₀ m n) (r s : ℕ)
    (p : Fin (m + r + 1) × Fin (n + s + 1)) :
    f.trivialExt r s p =
      f (intervalShrinkIter m (Fin.last m) r p.1, intervalShrinkIter n (Fin.last n) s p.2) := by
  rfl

private def mulFun {m n r s : ℕ} (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ r s)
    (p : Fin (m + r + 2) × Fin (n + s + 2)) : ι :=
  if h₁ : p.1.val ≤ m ∧ p.2.val ≤ n then
    f (⟨p.1.val, Nat.lt_succ_of_le h₁.1⟩, ⟨p.2.val, Nat.lt_succ_of_le h₁.2⟩)
  else if h₂ : m + 1 ≤ p.1.val ∧ n + 1 ≤ p.2.val then
    g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩,
      ⟨p.2.val - (n + 1), by have := p.2.isLt; omega⟩)
  else x₀

private lemma mulFun_eq_basepoint {m n r s : ℕ}
    (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ r s)
    {p : Fin (m + r + 2) × Fin (n + s + 2)}
    (hp : ¬ (p.1.val < m ∧ p.2.val < n) ∧ ¬ (m + 2 ≤ p.1.val ∧ n + 2 ≤ p.2.val)) :
    mulFun f g p = x₀ := by
  dsimp only [mulFun]
  split_ifs with h₁ h₂
  · rcases (show p.1.val = m ∨ p.2.val = n by omega) with hm | hn
    · rw [show (⟨p.1.val, Nat.lt_succ_of_le h₁.1⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hm,
        f.apply_last_left]
    · rw [show (⟨p.2.val, Nat.lt_succ_of_le h₁.2⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hn,
        f.apply_last_right]
  · rcases (show p.1.val = m + 1 ∨ p.2.val = n + 1 by omega) with hm | hn
    · rw [show (⟨p.1.val - (m + 1), _⟩ : Fin (r + 1)) = 0 from Fin.ext (by simp [hm]),
        g.apply_zero_left]
    · rw [show (⟨p.2.val - (n + 1), _⟩ : Fin (s + 1)) = 0 from Fin.ext (by simp [hn]),
        g.apply_zero_right]
  · rfl

/-- Diagonal block product `f · g` of digital spheres. -/
def mul {m n r s : ℕ} (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ r s) :
    DigitalSphere G x₀ (m + r + 1) (n + s + 1) where
  toFun := mulFun f g
  isDigital u v hadj := by
    obtain ⟨hne_uv, hstep⟩ := gridCliqueGraph_adj.mp hadj
    rw [max_le_iff, abs_le, abs_le] at hstep
    by_cases hA : (u.1.val ≤ m ∧ u.2.val ≤ n) ∧ (v.1.val ≤ m ∧ v.2.val ≤ n)
    · dsimp only [mulFun]
      simp only [hA.1, hA.2]
      refine f.isDigital (gridCliqueGraph_adj.mpr ⟨fun heq ↦ hne_uv ?_, ?_⟩)
      · exact Prod.ext (Fin.ext (congrArg (fun q ↦ q.1.val) heq))
          (Fin.ext (congrArg (fun q ↦ q.2.val) heq))
      · rw [max_le_iff, abs_le, abs_le]; dsimp; omega
    · by_cases hB :
        (m + 1 ≤ u.1.val ∧ n + 1 ≤ u.2.val) ∧ (m + 1 ≤ v.1.val ∧ n + 1 ≤ v.2.val)
      · have hnA₁ : ¬ (u.1.val ≤ m ∧ u.2.val ≤ n) := by omega
        have hnA₂ : ¬ (v.1.val ≤ m ∧ v.2.val ≤ n) := by omega
        dsimp only [mulFun]
        simp only [hnA₁, hnA₂, hB.1, hB.2, ↓reduceDIte]
        refine g.isDigital (gridCliqueGraph_adj.mpr ⟨fun heq ↦ hne_uv ?_, ?_⟩)
        · have h1 : u.1.val - (m + 1) = v.1.val - (m + 1) := congrArg (fun q ↦ q.1.val) heq
          have h2 : u.2.val - (n + 1) = v.2.val - (n + 1) := congrArg (fun q ↦ q.2.val) heq
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · rw [max_le_iff, abs_le, abs_le]; dsimp; omega
      · left
        rw [mulFun_eq_basepoint f g ⟨by omega, by omega⟩,
          mulFun_eq_basepoint f g ⟨by omega, by omega⟩]
  map_boundary p hp := by
    have hp1lt := p.1.isLt; have hp2lt := p.2.isLt
    dsimp only [mulFun]
    rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
    · have hp1 : p.1.val = 0 := congrArg Fin.val h₁
      split_ifs with ha hb
      · rw [show (⟨p.1.val, Nat.lt_succ_of_le ha.1⟩ : Fin (m + 1)) = 0 from Fin.ext hp1,
          f.apply_zero_left]
      · omega
      · rfl
    · have hp1 : p.1.val = m + r + 1 := congrArg Fin.val h₁
      split_ifs with ha hb
      · omega
      · rw [show (⟨p.1.val - (m + 1), _⟩ : Fin (r + 1)) = Fin.last r from
          Fin.ext (by simp [hp1]), g.apply_last_left]
      · rfl
    · have hp2 : p.2.val = 0 := congrArg Fin.val h₂
      split_ifs with ha hb
      · rw [show (⟨p.2.val, Nat.lt_succ_of_le ha.2⟩ : Fin (n + 1)) = 0 from Fin.ext hp2,
          f.apply_zero_right]
      · omega
      · rfl
    · have hp2 : p.2.val = n + s + 1 := congrArg Fin.val h₂
      split_ifs with ha hb
      · omega
      · rw [show (⟨p.2.val - (n + 1), _⟩ : Fin (s + 1)) = Fin.last s from
          Fin.ext (by simp [hp2]), g.apply_last_right]
      · rfl

@[simp, grind =]
theorem mul_apply {m n r s : ℕ} (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ r s)
    (p : Fin (m + r + 2) × Fin (n + s + 2)) :
    f.mul g p =
      if h₁ : p.1.val ≤ m ∧ p.2.val ≤ n then
        f (⟨p.1.val, Nat.lt_succ_of_le h₁.1⟩, ⟨p.2.val, Nat.lt_succ_of_le h₁.2⟩)
      else if h₂ : m + 1 ≤ p.1.val ∧ n + 1 ≤ p.2.val then
        g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩,
          ⟨p.2.val - (n + 1), by have := p.2.isLt; omega⟩)
      else x₀ := by
  rfl

/-- Horizontal reflection `f̃(i, j) = f(m - i, j)` of a digital sphere. -/
def inv {m n : ℕ} (f : DigitalSphere G x₀ m n) : DigitalSphere G x₀ m n where
  toFun p := f (⟨m - p.1.val, by omega⟩, p.2)
  isDigital u v hadj := by
    have hu1 := u.1.isLt; have hv1 := v.1.isLt
    obtain ⟨hne_uv, hstep⟩ := gridCliqueGraph_adj.mp hadj
    rw [max_le_iff, abs_le, abs_le] at hstep
    refine f.isDigital (gridCliqueGraph_adj.mpr ⟨fun heq ↦ hne_uv ?_, ?_⟩)
    · have h1 : m - u.1.val = m - v.1.val := congrArg (fun q ↦ q.1.val) heq
      exact Prod.ext (Fin.ext (by omega)) (Prod.mk.inj heq).2
    · rw [max_le_iff, abs_le, abs_le]; dsimp; omega
  map_boundary p hp := by
    rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
    · rw [show (⟨m - p.1.val, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp [h₁]),
        f.apply_last_left]
    · rw [show (⟨m - p.1.val, by omega⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp [h₁]),
        f.apply_zero_left]
    · rw [h₂, f.apply_zero_right]
    · rw [h₂, f.apply_last_right]

@[simp, grind =]
theorem inv_apply {m n : ℕ} (f : DigitalSphere G x₀ m n) (p : Fin (m + 1) × Fin (n + 1)) :
    f.inv p = f (⟨m - p.1.val, by omega⟩, p.2) := by rfl

end DigitalSphere

/-! ### 3. Bijection Between `DigitalSphere G x₀ m n` and `FaceSphere G.cliqueComplex x₀ m n` -/

/-- Canonical bijection between digital spheres `(G_{m, n}, ∂) → (G, x₀)` and face spheres
`(I_m × I_n, ∂(I_m × I_n)) → (\mathrm{cl}(G), x₀)`, induced by `\mathrm{cl}(G_{m, n}) = I_m × I_n`
and functoriality of the Whitney clique complex. -/
def digitalSphereEquivFaceSphere {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι} {x₀ : ι}
    {m n : ℕ} : DigitalSphere G x₀ m n ≃ FaceSphere G.cliqueComplex x₀ m n where
  toFun f :=
    { toSimplicialMap :=
        { toFun := f
          map_face' := fun σ hσ ↦ by
            have hσ' : σ ∈ (gridCliqueGraph m n).cliqueComplex := by
              rwa [cliqueComplex_gridCliqueGraph_eq_rectComplex]
            exact ((gridCliqueGraph m n).cliqueComplexMap f f.isDigital).map_face hσ' }
      map_boundary := fun _ hp ↦ f.map_boundary hp }
  invFun g :=
    { toFun := g
      isDigital := isDigitalMap_iff_image_mem_cliqueComplex.mpr fun σ hσ ↦ by
        rw [cliqueComplex_gridCliqueGraph_eq_rectComplex] at hσ
        exact g.map_face hσ
      map_boundary := fun _ hp ↦ g.map_boundary hp }
  left_inv _ := DigitalSphere.ext fun _ ↦ rfl
  right_inv _ := FaceSphere.ext fun _ ↦ rfl

@[simp, grind =]
theorem digitalSphereEquivFaceSphere_apply {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {x₀ : ι} {m n : ℕ} (f : DigitalSphere G x₀ m n) (p : Fin (m + 1) × Fin (n + 1)) :
    digitalSphereEquivFaceSphere f p = f p := by rfl

@[simp, grind =]
theorem digitalSphereEquivFaceSphere_symm_apply {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {x₀ : ι} {m n : ℕ} (g : FaceSphere G.cliqueComplex x₀ m n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    digitalSphereEquivFaceSphere.symm g p = g p := by rfl

@[simp]
theorem digitalSphereEquivFaceSphere_const {ι : Type*} [DecidableEq ι] (G : SimpleGraph ι)
    (x₀ : ι) (m n : ℕ) :
    digitalSphereEquivFaceSphere (DigitalSphere.const G x₀ m n) =
      FaceSphere.const G.cliqueComplex x₀ m n := by
  ext p; simp

@[simp]
theorem digitalSphereEquivFaceSphere_cast {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {x₀ : ι} {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (f : DigitalSphere G x₀ m n) :
    digitalSphereEquivFaceSphere (f.cast hm hn) =
      (digitalSphereEquivFaceSphere f).cast hm hn := by
  subst hm; subst hn; rw [DigitalSphere.cast_rfl, FaceSphere.cast_rfl]

@[simp]
theorem digitalSphereEquivFaceSphere_trivialExt {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {x₀ : ι} {m n : ℕ} (f : DigitalSphere G x₀ m n) (r s : ℕ) :
    digitalSphereEquivFaceSphere (f.trivialExt r s) =
      (digitalSphereEquivFaceSphere f).trivialExt r s := by
  ext p; simp [FaceSphere.trivialExt_def]

@[simp]
theorem digitalSphereEquivFaceSphere_mul {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {x₀ : ι} {m n r s : ℕ} (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ r s) :
    digitalSphereEquivFaceSphere (f.mul g) =
      (digitalSphereEquivFaceSphere f).mul (digitalSphereEquivFaceSphere g) := by
  ext p; simp

@[simp]
theorem digitalSphereEquivFaceSphere_inv {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {x₀ : ι} {m n : ℕ} (f : DigitalSphere G x₀ m n) :
    digitalSphereEquivFaceSphere f.inv = (digitalSphereEquivFaceSphere f).inv := by
  ext p; simp

/-! ### 4. Strong Cylinder Homotopy and Equivalence with Contiguity -/

/-- The strong digital cylinder graph `G_{m, n} ⊠ I_k` on
`(Fin (m + 1) × Fin (n + 1)) × Fin (k + 1)`. -/
def digitalCylinderGraph (m n k : ℕ) :
    SimpleGraph ((Fin (m + 1) × Fin (n + 1)) × Fin (k + 1)) where
  Adj x y :=
    x ≠ y ∧ (x.1 = y.1 ∨ (gridCliqueGraph m n).Adj x.1 y.1) ∧
      (x.2.val ≤ y.2.val + 1 ∧ y.2.val ≤ x.2.val + 1)
  symm := ⟨fun _ _ ⟨hne, hg, ht1, ht2⟩ ↦
    ⟨hne.symm, hg.imp Eq.symm fun h ↦ h.symm, ht2, ht1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem digitalCylinderGraph_adj {m n k : ℕ}
    {x y : (Fin (m + 1) × Fin (n + 1)) × Fin (k + 1)} :
    (digitalCylinderGraph m n k).Adj x y ↔
      x ≠ y ∧ (x.1 = y.1 ∨ (gridCliqueGraph m n).Adj x.1 y.1) ∧
        (x.2.val ≤ y.2.val + 1 ∧ y.2.val ≤ x.2.val + 1) := by
  rfl

/-- Boundary-relative **digital homotopy** between two digital spheres `f, g : DigitalSphere G x₀
m n`: existence of `k : ℕ` and a digital map `H` on `digitalCylinderGraph m n k` from `f` at `t =
0` to `g` at `t = k` remaining stationary at `x₀` on `∂G_{m, n}`. -/
def DigitalHomotopic {ι : Type*} {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ}
    (f g : DigitalSphere G x₀ m n) : Prop :=
  ∃ (k : ℕ) (H : (Fin (m + 1) × Fin (n + 1)) × Fin (k + 1) → ι),
    IsDigitalMap (digitalCylinderGraph m n k) G H ∧
      (∀ p, H (p, 0) = f p) ∧
      (∀ p, H (p, Fin.last k) = g p) ∧
      (∀ p ∈ (rectBoundary m n).vertices, ∀ t, H (p, t) = x₀)

namespace DigitalHomotopic

variable {ι : Type*} {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ}

@[refl]
theorem refl (f : DigitalSphere G x₀ m n) : DigitalHomotopic f f :=
  ⟨0, fun x ↦ f x.1,
    fun x y ⟨hne, hg, _⟩ ↦ hg.elim
      (fun hp ↦ absurd (Prod.ext hp (Fin.ext (by have := x.2.isLt; have := y.2.isLt; omega))) hne)
      (fun hadj ↦ f.isDigital hadj),
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ hp _ ↦ f.map_boundary hp⟩

theorem symm {f g : DigitalSphere G x₀ m n} (h : DigitalHomotopic f g) : DigitalHomotopic g f := by
  obtain ⟨k, H, hH, h0, hk, hbd⟩ := h
  refine ⟨k, fun x ↦ H (x.1, ⟨k - x.2.val, by omega⟩), ?_, ?_, ?_,
    fun p hp t ↦ hbd p hp ⟨k - t.val, by omega⟩⟩
  · intro x y ⟨hne, hg, ht1, ht2⟩
    have hx2 := x.2.isLt; have hy2 := y.2.isLt
    refine hH ⟨fun heq ↦ hne ?_, hg, by dsimp; omega, by dsimp; omega⟩
    have h2 : k - x.2.val = k - y.2.val := congrArg (fun z ↦ z.2.val) heq
    exact Prod.ext (Prod.mk.inj heq).1 (Fin.ext (by omega))
  · intro p
    have hlast : (⟨k - (0 : Fin (k + 1)).val, by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (by simp)
    dsimp only
    rw [hlast]
    exact hk p
  · intro p
    have hzero : (⟨k - (Fin.last k).val, by omega⟩ : Fin (k + 1)) = 0 :=
      Fin.ext (by simp)
    dsimp only
    rw [hzero]
    exact h0 p

theorem trans {f g h : DigitalSphere G x₀ m n}
    (h₁ : DigitalHomotopic f g) (h₂ : DigitalHomotopic g h) : DigitalHomotopic f h := by
  obtain ⟨k₁, H₁, hH₁, h₁0, h₁k, hbd₁⟩ := h₁
  obtain ⟨k₂, H₂, hH₂, h₂0, h₂k, hbd₂⟩ := h₂
  let H : (Fin (m + 1) × Fin (n + 1)) × Fin (k₁ + k₂ + 1) → ι := fun x ↦
    if ht : x.2.val ≤ k₁ then H₁ (x.1, ⟨x.2.val, Nat.lt_succ_of_le ht⟩)
    else H₂ (x.1, ⟨x.2.val - k₁, by have := x.2.isLt; omega⟩)
  have hH_right : ∀ (p : Fin (m + 1) × Fin (n + 1)) (t : Fin (k₁ + k₂ + 1))
      (ht : k₁ ≤ t.val),
      H (p, t) = H₂ (p, ⟨t.val - k₁, by have := t.isLt; omega⟩) := by
    intro p t ht
    dsimp only [H]
    split_ifs with hle
    · have htk : t.val = k₁ := by omega
      rw [show (⟨t.val, Nat.lt_succ_of_le hle⟩ : Fin (k₁ + 1)) = Fin.last k₁ from Fin.ext htk,
        show (⟨t.val - k₁, _⟩ : Fin (k₂ + 1)) = 0 from Fin.ext (by simp [htk]),
        h₁k p, h₂0 p]
    · rfl
  refine ⟨k₁ + k₂, H, ?_, ?_, ?_, ?_⟩
  · intro x y ⟨hne, hg, ht1, ht2⟩
    by_cases hboth : x.2.val ≤ k₁ ∧ y.2.val ≤ k₁
    · dsimp only [H]
      simp only [hboth.1, hboth.2, ↓reduceDIte]
      refine hH₁ ⟨fun heq ↦ hne ?_, hg, ht1, ht2⟩
      have h2 : x.2.val = y.2.val := congrArg (fun z ↦ z.2.val) heq
      exact Prod.ext (Prod.mk.inj heq).1 (Fin.ext h2)
    · have hge : k₁ ≤ x.2.val ∧ k₁ ≤ y.2.val := by omega
      rw [hH_right x.1 x.2 hge.1, hH_right y.1 y.2 hge.2]
      refine hH₂ ⟨fun heq ↦ hne ?_, hg, by dsimp; omega, by dsimp; omega⟩
      have h2 : x.2.val - k₁ = y.2.val - k₁ := congrArg (fun z ↦ z.2.val) heq
      exact Prod.ext (Prod.mk.inj heq).1 (Fin.ext (by omega))
  · intro p; dsimp only [H]; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact h₁0 p
  · intro p
    rw [hH_right p (Fin.last (k₁ + k₂)) (by simp)]
    have hlast :
        (⟨(Fin.last (k₁ + k₂)).val - k₁, by have := (Fin.last (k₁ + k₂)).isLt; omega⟩ :
          Fin (k₂ + 1)) = Fin.last k₂ :=
      Fin.ext (by simp)
    rw [hlast]
    exact h₂k p
  · intro p hp t; dsimp only [H]; split_ifs <;> [exact hbd₁ p hp _; exact hbd₂ p hp _]

end DigitalHomotopic

private lemma grid_eq_or_adj_of_mem_rectComplex {m n : ℕ}
    {σ : Finset (Fin (m + 1) × Fin (n + 1))} (hσ : σ ∈ rectComplex m n)
    {p q : Fin (m + 1) × Fin (n + 1)} (hp : p ∈ σ) (hq : q ∈ σ) :
    p = q ∨ (gridCliqueGraph m n).Adj p q := by
  rw [← cliqueComplex_gridCliqueGraph_eq_rectComplex, SimpleGraph.mem_cliqueComplex_iff] at hσ
  rcases eq_or_ne p q with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (hσ.2 hp hq hne)

/-- Digital homotopy of based digital spheres in `G` is equivalent to contiguity equivalence of the
associated face spheres in `G.cliqueComplex`. -/
theorem digitalHomotopic_iff_contiguityEquiv {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ} {f g : DigitalSphere G x₀ m n} :
    DigitalHomotopic f g ↔
      (digitalSphereEquivFaceSphere f).ContiguityEquiv (digitalSphereEquivFaceSphere g) := by
  refine ⟨fun ⟨k, H, hH, h0, hk, hbd⟩ ↦ ?_, fun hce ↦ ?_⟩
  · let slice : Fin (k + 1) → DigitalSphere G x₀ m n := fun t ↦
      { toFun := fun p ↦ H (p, t)
        isDigital := fun u v hadj ↦
          hH ⟨fun heq ↦ (gridCliqueGraph_adj.mp hadj).1 (congrArg Prod.fst heq),
            Or.inr hadj, by simp, by simp⟩
        map_boundary := fun p hp ↦ hbd p hp t }
    have hstep_contig : ∀ t : Fin k,
        (digitalSphereEquivFaceSphere (slice t.castSucc)).AreContiguous
          (digitalSphereEquivFaceSphere (slice t.succ)) := by
      intro t
      rw [FaceSphere.areContiguous_iff_rectUnitBlock]
      intro i j
      let B := rectUnitBlock m n i j
      have hB_mem := rectUnitBlock_mem_rectComplex m n i j
      rw [SimpleGraph.mem_cliqueComplex_iff]
      refine ⟨((rectUnitBlock_nonempty m n i j).image _).mono Finset.subset_union_left,
        fun v₁ hv₁ v₂ hv₂ hne_v ↦ ?_⟩
      have hex : ∀ {v : ι},
          v ∈ B.image (digitalSphereEquivFaceSphere (slice t.castSucc)) ∪
            B.image (digitalSphereEquivFaceSphere (slice t.succ)) →
          ∃ p ∈ B, ∃ s : Fin (k + 1), (s = t.castSucc ∨ s = t.succ) ∧ H (p, s) = v := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvL | hvR
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvL
          exact ⟨p, hp, t.castSucc, Or.inl rfl, rfl⟩
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvR
          exact ⟨p, hp, t.succ, Or.inr rfl, rfl⟩
      obtain ⟨p₁, hp₁, s₁, hs₁, rfl⟩ := hex (Finset.mem_coe.mp hv₁)
      obtain ⟨p₂, hp₂, s₂, hs₂, rfl⟩ := hex (Finset.mem_coe.mp hv₂)
      have hne_ps : (p₁, s₁) ≠ (p₂, s₂) := fun h ↦ hne_v (congrArg H h)
      have hs_step : s₁.val ≤ s₂.val + 1 ∧ s₂.val ≤ s₁.val + 1 := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp <;> omega
      have hadj_cyl : (digitalCylinderGraph m n k).Adj (p₁, s₁) (p₂, s₂) :=
        ⟨hne_ps, grid_eq_or_adj_of_mem_rectComplex hB_mem hp₁ hp₂, hs_step⟩
      exact (hH hadj_cyl).resolve_left hne_v
    have hchain : ∀ (r : ℕ) (hr : r ≤ k),
        (digitalSphereEquivFaceSphere (slice 0)).ContiguityEquiv
          (digitalSphereEquivFaceSphere (slice ⟨r, Nat.lt_succ_of_le hr⟩)) := by
      intro r
      induction r with
      | zero => intro _; exact .refl _
      | succ r ih =>
        intro hr
        exact (ih (Nat.le_of_succ_le hr)).trans
          (.of_areContiguous (hstep_contig ⟨r, Nat.lt_of_succ_le hr⟩))
    have hslice0 : slice 0 = f := DigitalSphere.ext h0
    have hslicek : slice (Fin.last k) = g := DigitalSphere.ext hk
    have hk_eq : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
    have hchain_k := hchain k le_rfl
    rw [hk_eq, hslice0, hslicek] at hchain_k
    exact hchain_k
  · have hsingle : ∀ {a b : FaceSphere G.cliqueComplex x₀ m n},
        a.AreContiguous b →
        DigitalHomotopic (digitalSphereEquivFaceSphere.symm a)
          (digitalSphereEquivFaceSphere.symm b) := by
      intro a b hab
      let H : (Fin (m + 1) × Fin (n + 1)) × Fin 2 → ι :=
        fun x ↦ if x.2 = 0 then a x.1 else b x.1
      refine ⟨1, H, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun p hp t ↦ by
        dsimp only [H]
        split_ifs
        · exact a.map_boundary hp
        · exact b.map_boundary hp⟩
      intro x y ⟨_, hg, _⟩
      have hpair_mem : ({x.1, y.1} : Finset (Fin (m + 1) × Fin (n + 1))) ∈ rectComplex m n := by
        rw [← cliqueComplex_gridCliqueGraph_eq_rectComplex, SimpleGraph.mem_cliqueComplex_iff]
        refine ⟨Finset.insert_nonempty _ _, fun u hu v hv huv ↦ ?_⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hg.resolve_left huv
        · exact (hg.resolve_left huv.symm).symm
        · exact absurd rfl huv
      have hcl := (SimpleGraph.mem_cliqueComplex_iff.mp
        ((FaceSphere.areContiguous_def.mp hab) hpair_mem)).2
      have hmem : ∀ z : (Fin (m + 1) × Fin (n + 1)) × Fin 2,
          z.1 ∈ ({x.1, y.1} : Finset _) →
          H z ∈ ({x.1, y.1} : Finset _).image a.toSimplicialMap ∪
            ({x.1, y.1} : Finset _).image b.toSimplicialMap := by
        intro z hz; dsimp only [H]; split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
      rcases eq_or_ne (H x) (H y) with heq | hne_H
      · exact Or.inl heq
      · exact Or.inr (hcl (Finset.mem_coe.mpr (hmem x (by simp)))
          (Finset.mem_coe.mpr (hmem y (by simp))) hne_H)
    have hrt : ∀ {a b : FaceSphere G.cliqueComplex x₀ m n},
        a.ContiguityEquiv b →
        DigitalHomotopic (digitalSphereEquivFaceSphere.symm a)
          (digitalSphereEquivFaceSphere.symm b) := by
      intro a b hab
      rw [FaceSphere.contiguityEquiv_def] at hab
      induction hab with
      | refl => exact .refl _
      | tail _ hbc ih => exact ih.trans (hsingle hbc)
    simpa only [Equiv.symm_apply_apply] using hrt hce

/-! ### 5. Digital Second Homotopy Group `DigitalPi2` and Main Isomorphisms -/

/-- Sigma type of all based digital `2`-spheres across all rectangular grid sizes `(m, n)`. -/
abbrev SigmaDigitalSphere {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) :=
  Σ m n : ℕ, DigitalSphere G x₀ m n

/-- Two digital spheres `f` and `g` (of possibly different dimensions) are **extension-homotopic**
when some trivial extensions to a common grid size are digitally homotopic relative to the
boundary. -/
def DigitalExtHomotopic {ι : Type*} {G : SimpleGraph ι} {x₀ : ι} {m n m' n' : ℕ}
    (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ m' n') : Prop :=
  ∃ (r₁ r₂ s₁ s₂ : ℕ) (hm : m + r₁ = m' + r₂) (hn : n + s₁ = n' + s₂),
    DigitalHomotopic ((f.trivialExt r₁ s₁).cast hm hn) (g.trivialExt r₂ s₂)

/-- Extension-homotopy of digital spheres in `G` coincides with `ExtContiguityEquiv` of the
corresponding face spheres in `G.cliqueComplex`. -/
theorem digitalExtHomotopic_iff_extContiguityEquiv {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {x₀ : ι} {m n m' n' : ℕ}
    {f : DigitalSphere G x₀ m n} {g : DigitalSphere G x₀ m' n'} :
    DigitalExtHomotopic f g ↔
      ExtContiguityEquiv (digitalSphereEquivFaceSphere f) (digitalSphereEquivFaceSphere g) := by
  rw [DigitalExtHomotopic, extContiguityEquiv_def]
  simp only [digitalHomotopic_iff_contiguityEquiv, digitalSphereEquivFaceSphere_cast,
    digitalSphereEquivFaceSphere_trivialExt]

theorem digitalExtHomotopic_equivalence {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) :
    Equivalence (fun a b : SigmaDigitalSphere G x₀ ↦ DigitalExtHomotopic a.2.2 b.2.2) := by
  classical
  refine ⟨fun a ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩
  · exact digitalExtHomotopic_iff_extContiguityEquiv.mpr (.refl _)
  · exact digitalExtHomotopic_iff_extContiguityEquiv.mpr
      (digitalExtHomotopic_iff_extContiguityEquiv.mp h).symm
  · exact digitalExtHomotopic_iff_extContiguityEquiv.mpr
      ((digitalExtHomotopic_iff_extContiguityEquiv.mp h₁).trans
        (digitalExtHomotopic_iff_extContiguityEquiv.mp h₂))

/-- Setoid on `SigmaDigitalSphere G x₀` given by `DigitalExtHomotopic`. -/
def digitalSphereSetoid {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) :
    Setoid (SigmaDigitalSphere G x₀) where
  r a b := DigitalExtHomotopic a.2.2 b.2.2
  iseqv := digitalExtHomotopic_equivalence G x₀

theorem digitalSphereSetoid_equiv {ι : Type*} {G : SimpleGraph ι} {x₀ : ι}
    (a b : SigmaDigitalSphere G x₀) :
    @HasEquiv.Equiv (SigmaDigitalSphere G x₀)
      (@instHasEquivOfSetoid _ (digitalSphereSetoid G x₀)) a b ↔
      DigitalExtHomotopic a.2.2 b.2.2 := by rfl

/-- The **digital second homotopy group** `π₂(G, x₀)` of a based simple graph `(G, x₀)`:
equivalence classes of based digital spheres `(G_{m, n}, ∂) → (G, x₀)` across all grid sizes
modulo trivial-extension digital homotopy. -/
def DigitalPi2 {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) : Type _ :=
  Quotient (digitalSphereSetoid G x₀)

namespace DigitalPi2

variable {ι : Type*} {G : SimpleGraph ι} {x₀ : ι}

/-- Equivalence class `[f] ∈ DigitalPi2 G x₀` of a digital sphere `f : DigitalSphere G x₀ m n`. -/
def mk {m n : ℕ} (f : DigitalSphere G x₀ m n) : DigitalPi2 G x₀ :=
  Quotient.mk (digitalSphereSetoid G x₀) ⟨m, n, f⟩

@[simp]
theorem mk_eq_mk_iff {m₁ n₁ m₂ n₂ : ℕ}
    {f : DigitalSphere G x₀ m₁ n₁} {g : DigitalSphere G x₀ m₂ n₂} :
    mk f = mk g ↔ DigitalExtHomotopic f g :=
  (Quotient.eq (r := digitalSphereSetoid G x₀)).trans (digitalSphereSetoid_equiv _ _)

@[elab_as_elim]
theorem ind {motive : DigitalPi2 G x₀ → Prop}
    (h : ∀ {m n : ℕ} (f : DigitalSphere G x₀ m n), motive (mk f)) (x : DigitalPi2 G x₀) :
    motive x :=
  Quotient.inductionOn x fun ⟨_, _, f⟩ ↦ h f

/-- Lift a size-indexed function out of `DigitalPi2 G x₀`. -/
def lift {α : Type*} (F : ∀ {m n : ℕ}, DigitalSphere G x₀ m n → α)
    (hF : ∀ {m₁ n₁ m₂ n₂ : ℕ} {f : DigitalSphere G x₀ m₁ n₁}
      {g : DigitalSphere G x₀ m₂ n₂}, DigitalExtHomotopic f g → F f = F g) :
    DigitalPi2 G x₀ → α :=
  Quotient.lift (fun a : SigmaDigitalSphere G x₀ ↦ F a.2.2)
    fun a b hab ↦ hF ((digitalSphereSetoid_equiv a b).mp hab)

@[simp]
theorem lift_mk {α : Type*} (F : ∀ {m n : ℕ}, DigitalSphere G x₀ m n → α)
    (hF : ∀ {m₁ n₁ m₂ n₂ : ℕ} {f : DigitalSphere G x₀ m₁ n₁}
      {g : DigitalSphere G x₀ m₂ n₂}, DigitalExtHomotopic f g → F f = F g)
    {m n : ℕ} (f : DigitalSphere G x₀ m n) :
    lift F hF (mk f) = F f := by rfl

/-- Multiplication on `DigitalPi2 G x₀` induced by `DigitalSphere.mul`. -/
protected def mul : DigitalPi2 G x₀ → DigitalPi2 G x₀ → DigitalPi2 G x₀ :=
  Quotient.lift₂ (fun a b : SigmaDigitalSphere G x₀ ↦ mk (a.2.2.mul b.2.2))
    fun a₁ a₂ b₁ b₂ ha hb ↦ by
      classical
      rw [mk_eq_mk_iff, digitalExtHomotopic_iff_extContiguityEquiv,
        digitalSphereEquivFaceSphere_mul, digitalSphereEquivFaceSphere_mul]
      exact ExtContiguityEquiv.mul
        (digitalExtHomotopic_iff_extContiguityEquiv.mp ((digitalSphereSetoid_equiv _ _).mp ha))
        (digitalExtHomotopic_iff_extContiguityEquiv.mp ((digitalSphereSetoid_equiv _ _).mp hb))

/-- Identity element `[c_{x₀}]` of `DigitalPi2 G x₀`. -/
protected def one : DigitalPi2 G x₀ := mk (DigitalSphere.const G x₀ 0 0)

/-- Inverse `[f]⁻¹ = [f̃]` on `DigitalPi2 G x₀` induced by `DigitalSphere.inv`. -/
protected def inv : DigitalPi2 G x₀ → DigitalPi2 G x₀ :=
  Quotient.lift (fun a : SigmaDigitalSphere G x₀ ↦ mk a.2.2.inv)
    fun a b hab ↦ by
      classical
      rw [mk_eq_mk_iff, digitalExtHomotopic_iff_extContiguityEquiv,
        digitalSphereEquivFaceSphere_inv, digitalSphereEquivFaceSphere_inv,
        ← FaceGroup.mk_eq_mk_iff, ← FaceGroup.inv_mk, ← FaceGroup.inv_mk]
      exact congrArg Inv.inv (FaceGroup.mk_eq_mk_iff.mpr
        (digitalExtHomotopic_iff_extContiguityEquiv.mp ((digitalSphereSetoid_equiv a b).mp hab)))

instance instMul : Mul (DigitalPi2 G x₀) where mul := DigitalPi2.mul
instance instOne : One (DigitalPi2 G x₀) where one := DigitalPi2.one
instance instInv : Inv (DigitalPi2 G x₀) where inv := DigitalPi2.inv

@[simp]
theorem mk_mul_mk {m n r s : ℕ}
    (f : DigitalSphere G x₀ m n) (g : DigitalSphere G x₀ r s) :
    mk f * mk g = mk (f.mul g) := by rfl

theorem one_eq_mk_const : (1 : DigitalPi2 G x₀) = mk (DigitalSphere.const G x₀ 0 0) := by rfl

@[simp]
theorem mk_const (m n : ℕ) : mk (DigitalSphere.const G x₀ m n) = 1 := by
  classical
  rw [one_eq_mk_const, mk_eq_mk_iff, digitalExtHomotopic_iff_extContiguityEquiv,
    digitalSphereEquivFaceSphere_const, digitalSphereEquivFaceSphere_const]
  exact extContiguityEquiv_const G.cliqueComplex x₀ m n 0 0

@[simp]
theorem inv_mk {m n : ℕ} (f : DigitalSphere G x₀ m n) : (mk f)⁻¹ = mk f.inv := by rfl

end DigitalPi2

private lemma digitalPi2_one_mul {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) (a : DigitalPi2 G x₀) :
    1 * a = a := by
  classical
  refine DigitalPi2.ind (fun f ↦ ?_) a
  rw [DigitalPi2.one_eq_mk_const, DigitalPi2.mk_mul_mk, DigitalPi2.mk_eq_mk_iff,
    digitalExtHomotopic_iff_extContiguityEquiv, digitalSphereEquivFaceSphere_mul,
    digitalSphereEquivFaceSphere_const, ← FaceGroup.mk_eq_mk_iff, ← FaceGroup.mk_mul_mk,
    FaceGroup.mk_const]
  exact _root_.one_mul (FaceGroup.mk (digitalSphereEquivFaceSphere f))

private lemma digitalPi2_mul_comm {ι : Type*} (G : SimpleGraph ι) (x₀ : ι)
    (a b : DigitalPi2 G x₀) : a * b = b * a := by
  classical
  refine DigitalPi2.ind (fun f ↦ DigitalPi2.ind (fun g ↦ ?_) b) a
  rw [DigitalPi2.mk_mul_mk, DigitalPi2.mk_mul_mk, DigitalPi2.mk_eq_mk_iff,
    digitalExtHomotopic_iff_extContiguityEquiv, digitalSphereEquivFaceSphere_mul,
    digitalSphereEquivFaceSphere_mul, ← FaceGroup.mk_eq_mk_iff, ← FaceGroup.mk_mul_mk,
    ← FaceGroup.mk_mul_mk]
  exact _root_.mul_comm _ _

/-- The digital second homotopy group `DigitalPi2 G x₀` is an abelian group. -/
instance instCommGroupDigitalPi2 {ι : Type*} (G : SimpleGraph ι) (x₀ : ι) :
    CommGroup (DigitalPi2 G x₀) where
  mul_assoc a b c := by
    classical
    refine DigitalPi2.ind (fun f ↦ DigitalPi2.ind (fun g ↦ DigitalPi2.ind (fun h ↦ ?_) c) b) a
    rw [DigitalPi2.mk_mul_mk, DigitalPi2.mk_mul_mk, DigitalPi2.mk_mul_mk, DigitalPi2.mk_mul_mk,
      DigitalPi2.mk_eq_mk_iff, digitalExtHomotopic_iff_extContiguityEquiv,
      digitalSphereEquivFaceSphere_mul, digitalSphereEquivFaceSphere_mul,
      digitalSphereEquivFaceSphere_mul, digitalSphereEquivFaceSphere_mul,
      ← FaceGroup.mk_eq_mk_iff, ← FaceGroup.mk_mul_mk, ← FaceGroup.mk_mul_mk,
      ← FaceGroup.mk_mul_mk, ← FaceGroup.mk_mul_mk]
    exact _root_.mul_assoc _ _ _
  one_mul a := by exact digitalPi2_one_mul G x₀ a
  mul_one a := by exact (digitalPi2_mul_comm G x₀ a 1).trans (digitalPi2_one_mul G x₀ a)
  inv_mul_cancel a := by
    classical
    refine DigitalPi2.ind (fun f ↦ ?_) a
    rw [DigitalPi2.one_eq_mk_const, DigitalPi2.inv_mk, DigitalPi2.mk_mul_mk,
      DigitalPi2.mk_eq_mk_iff, digitalExtHomotopic_iff_extContiguityEquiv,
      digitalSphereEquivFaceSphere_mul, digitalSphereEquivFaceSphere_inv,
      digitalSphereEquivFaceSphere_const, ← FaceGroup.mk_eq_mk_iff, ← FaceGroup.mk_mul_mk,
      ← FaceGroup.inv_mk, FaceGroup.mk_const]
    exact _root_.inv_mul_cancel (FaceGroup.mk (digitalSphereEquivFaceSphere f))
  mul_comm a b := by exact digitalPi2_mul_comm G x₀ a b

/-- Canonical group isomorphism `π₂(G, x₀) ≃* F(\mathrm{cl}(G), x₀)` between the digital second
homotopy group of a based simple graph `(G, x₀)` and the combinatorial face group of its Whitney
clique complex `G.cliqueComplex`. -/
def digitalPi2MulEquivFaceGroup {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph ι) (x₀ : ι) :
    DigitalPi2 G x₀ ≃* FaceGroup G.cliqueComplex x₀ where
  toFun := DigitalPi2.lift (fun f ↦ FaceGroup.mk (digitalSphereEquivFaceSphere f))
    fun hab ↦ FaceGroup.mk_eq_mk_iff.mpr (digitalExtHomotopic_iff_extContiguityEquiv.mp hab)
  invFun := FaceGroup.lift (fun g ↦ DigitalPi2.mk (digitalSphereEquivFaceSphere.symm g))
    fun h ↦ DigitalPi2.mk_eq_mk_iff.mpr (digitalExtHomotopic_iff_extContiguityEquiv.mpr (by
      simpa only [Equiv.apply_symm_apply] using h))
  left_inv x := DigitalPi2.ind (fun f ↦ by
    rw [DigitalPi2.lift_mk, FaceGroup.lift_mk, Equiv.symm_apply_apply]) x
  right_inv y := FaceGroup.ind (fun g ↦ by
    rw [FaceGroup.lift_mk, DigitalPi2.lift_mk, Equiv.apply_symm_apply]) y
  map_mul' a b := DigitalPi2.ind (fun f ↦ DigitalPi2.ind (fun g ↦ by
    change DigitalPi2.lift _ _ (DigitalPi2.mk (f.mul g)) =
      DigitalPi2.lift _ _ (DigitalPi2.mk f) * DigitalPi2.lift _ _ (DigitalPi2.mk g)
    rw [DigitalPi2.lift_mk, DigitalPi2.lift_mk, DigitalPi2.lift_mk,
      digitalSphereEquivFaceSphere_mul, FaceGroup.mk_mul_mk]) b) a

@[simp]
theorem digitalPi2MulEquivFaceGroup_mk {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ} (f : DigitalSphere G x₀ m n) :
    digitalPi2MulEquivFaceGroup G x₀ (DigitalPi2.mk f) =
      FaceGroup.mk (digitalSphereEquivFaceSphere f) := by rfl

@[simp]
theorem digitalPi2MulEquivFaceGroup_symm_mk {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ} (g : FaceSphere G.cliqueComplex x₀ m n) :
    (digitalPi2MulEquivFaceGroup G x₀).symm (FaceGroup.mk g) =
      DigitalPi2.mk (digitalSphereEquivFaceSphere.symm g) :=
  (digitalPi2MulEquivFaceGroup G x₀).symm_apply_eq.mpr
    (by rw [digitalPi2MulEquivFaceGroup_mk, Equiv.apply_symm_apply])

/-- Canonical group isomorphism `π₂(G, x₀) ≃* π₂(|\mathrm{cl}(G)|, x₀)` between the digital second
homotopy group of a based simple graph `(G, x₀)` and the topological second homotopy group of the
spatial realization of its Whitney clique complex `G.cliqueComplex`. -/
noncomputable def digitalPi2MulEquivPi2 {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph ι) (x₀ : ι) :
    DigitalPi2 G x₀ ≃* π_ 2 (Realization G.cliqueComplex) (G.cliqueComplex.vertex x₀) :=
  (digitalPi2MulEquivFaceGroup G x₀).trans (faceGroupMulEquivPi2 G.cliqueComplex x₀)

@[simp]
theorem digitalPi2MulEquivPi2_mk {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ} (f : DigitalSphere G x₀ m n) :
    digitalPi2MulEquivPi2 G x₀ (DigitalPi2.mk f) =
      ⟦(digitalSphereEquivFaceSphere f).toTriangulatedSphere.toGenLoop⟧ := by
  change faceGroupMulEquivPi2 G.cliqueComplex x₀
    (digitalPi2MulEquivFaceGroup G x₀ (DigitalPi2.mk f)) = _
  rw [digitalPi2MulEquivFaceGroup_mk]
  exact faceGroupMulEquivPi2_mk (digitalSphereEquivFaceSphere f)

@[simp]
theorem digitalPi2MulEquivPi2_symm_mk {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {x₀ : ι} {m n : ℕ}
    (g : TriangulatedSphere G.cliqueComplex x₀ m n) :
    (digitalPi2MulEquivPi2 G x₀).symm ⟦g.toGenLoop⟧ =
      DigitalPi2.mk (digitalSphereEquivFaceSphere.symm (digitalize g)) := by
  change (digitalPi2MulEquivFaceGroup G x₀).symm
    ((faceGroupMulEquivPi2 G.cliqueComplex x₀).symm ⟦g.toGenLoop⟧) = _
  rw [faceGroupMulEquivPi2_symm_mk, digitalPi2MulEquivFaceGroup_symm_mk]

end Papers.arxiv_2503_23651
end
