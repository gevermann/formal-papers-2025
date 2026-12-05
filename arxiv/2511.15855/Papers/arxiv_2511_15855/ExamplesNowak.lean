module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.BoundedGeometry
public import Papers.arxiv_2511_15855.ExamplesFanGraph
public import Papers.arxiv_2511_15855.ExamplesGraphs
public import Papers.arxiv_2511_15855.PropertyA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples 5, 6, and 7 (Fan Graph) and Property A Consequences for `arXiv:2511.15855`

This module formalizes Example 5 (Section 4, p. 10), Example 6 (Section 5,
p. 11), the fan-graph part of Example 7 (Section 5, p. 11), and their Section 6 (p. 12) property
$\mathrm{A}$ and Higson–Roe consequences in V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), under standard Lean axioms:

1. **Example 5 (Section 4, p. 10)**: `example5Graph := gammaKL id 2`, the bijection
   `example5Equiv` between $P_{v_n}(\Gamma_{\mathrm{id}, 2})$ and `HammingCube n` scaling
   distances by $2$ (`example5Equiv_dist`), and the scaled isometry
   `example5_pathSpace_scaled_isometry` between $P(\Gamma_{\mathrm{id}, 2})$ and Nowak's space
   $\bigsqcup_{n \in \mathbb{N}} (\mathbb{Z}/2\mathbb{Z})^n$.
2. **Example 6 (Section 5, p. 11 & Section 6, p. 12)**:
   * General `Tendsto` criteria `gammaKL_hasBoundedGeometry_of_tendsto`,
     `gammaKL_hasPropertyA_of_tendsto`, and `gammaKL_satisfiesHigsonRoe_of_tendsto` whenever
     $k_{i+1} - k_i \to \infty$.
   * For $\mathbf{k}_1 = \mathrm{id}$ and $l \ge 2$: failure of bounded geometry, property
     $\mathrm{A}$, and the Higson–Roe condition (`example6_gammaKL_id_not_hasBoundedGeometry`,
     `example6_gammaKL_id_not_hasPropertyA`, `example6_gammaKL_id_not_satisfiesHigsonRoe`).
   * For $\mathbf{k}_2(i) = i^2$ and $l \ge 2$: `strictMono_sq`, `tendsto_sq_succ_sub`, and
     bounded geometry, property $\mathrm{A}$, and the Higson–Roe condition
     (`example6_gammaKL_sq_hasBoundedGeometry`, `example6_gammaKL_sq_hasPropertyA`,
     `example6_gammaKL_sq_satisfiesHigsonRoe`).
3. **Example 7 (fan-graph part, Section 5, p. 11 & Section 6, p. 12)**: bounded geometry,
   property $\mathrm{A}$, and the Higson–Roe condition for `example4Graph`
   (`example4Graph_hasBoundedGeometry`, `example4Graph_hasPropertyA`,
   `example4Graph_satisfiesHigsonRoe`).
4. **Non-vacuity witness**: `nonvacuity_controlledCycles_boundedDegree_examples` exhibiting
   `example4Graph` and `example5Graph` as joint witnesses to `HasControlledCycles` and
   `HasUniformlyBoundedDegree` with opposite bounded-geometry / property $\mathrm{A}$ behavior.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

/-! ## Section 1: Example 5 — $\Gamma_{\mathrm{id}, 2}$ and Nowak's Space -/

section Example5Nowak

private lemma gammaKL_id_cut_mem_vertexSet {l : ℕ} (hl : 0 < l) (n : ℕ) :
    (GammaKLVert.cut n : GammaKLVert id l) ∈ (gammaKL id l).vertexSet :=
  (gammaKL_isLink_id l n ⟨0, hl⟩).left_mem

/-- **Example 5** (Section 4, p. 10): the graph $\Gamma_{\mathbf{k}, 2}$ with $k_i = i$
(parallel pairs of edges between consecutive vertices $v_0, v_1, v_2, \ldots$). -/
abbrev example5Graph : Graph (GammaKLVert id 2) (GammaKLEdge id 2) :=
  gammaKL id 2

/-- Every vertex of `example5Graph` is a cut vertex `cut n`, yielding `V(example5Graph) ≃ ℕ`. -/
def example5VertEquiv : example5Graph.vertexSet ≃ ℕ where
  toFun v := match v.1 with
    | .cut n => n
    | .inner _ _ m => absurd m.2 (by simp)
  invFun n := ⟨.cut n, gammaKL_id_cut_mem_vertexSet (by omega) n⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | cut n => rfl
    | inner _ _ m => exact absurd m.2 (by simp)
  right_inv _ := rfl

/-- Evaluation of `example5VertEquiv` on a cut vertex `cut n`. -/
@[simp]
theorem example5VertEquiv_cut (n : ℕ) (hn : (GammaKLVert.cut n : GammaKLVert id 2) ∈
    example5Graph.vertexSet) :
    example5VertEquiv ⟨.cut n, hn⟩ = n := by rfl

/-- Every vertex of `example5Graph` equals `cut (example5VertEquiv v)`. -/
theorem example5VertEquiv_val_eq (v : example5Graph.vertexSet) :
    v.1 = .cut (example5VertEquiv v) := by
  rcases v with ⟨v, hv⟩
  cases v with
  | cut n => rfl
  | inner _ _ m => exact absurd m.2 (by simp)

/-- Simple path from `cut 0` to `cut n` in `example5Graph` determined by a bit vector
`x : Fin n → ZMod 2`. -/
def example5WalkOfBits :
    ∀ (n : ℕ) (_x : Fin n → ZMod 2), example5Graph.Walk (.cut 0) (.cut n)
  | 0, _ => Graph.Walk.nil
  | n + 1, x =>
    let j : Fin 2 := if x ⟨n, Nat.lt_succ_self n⟩ = 0 then 0 else 1
    (example5WalkOfBits n (fun i ↦ x ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).append
      (Graph.Walk.cons (.step n j ⟨0, by simp⟩) (gammaKL_isLink_id 2 n j) Graph.Walk.nil)

private lemma example5WalkOfBits_support (n : ℕ) (x : Fin n → ZMod 2)
    (v : GammaKLVert id 2) :
    v ∈ (example5WalkOfBits n x).support ↔ ∃ t ≤ n, v = .cut t := by
  induction n with
  | zero => simp [example5WalkOfBits]
  | succ n ih =>
    simp only [example5WalkOfBits, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htn : t ≤ n
      · exact Or.inl ⟨t, htn, rfl⟩
      · exact Or.inr (by congr 1; omega)

private lemma example5WalkOfBits_isPath (n : ℕ) (x : Fin n → ZMod 2) :
    (example5WalkOfBits n x).IsPath := by
  induction n with
  | zero => simp [example5WalkOfBits]
  | succ n ih =>
    rw [Graph.Walk.isPath_def]
    simp only [example5WalkOfBits, Graph.Walk.support_append, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.tail_cons, List.nodup_append, List.nodup_singleton,
      List.mem_singleton, true_and]
    refine ⟨(Graph.Walk.isPath_def _).mp (ih _), ?_⟩
    intro v hv w hw hEq
    subst hw hEq
    obtain ⟨t, ht, hvt⟩ := (example5WalkOfBits_support n _ _).mp hv
    cases hvt; omega

private lemma example5WalkOfBits_mem_edges (n : ℕ) (x : Fin n → ZMod 2)
    (e : GammaKLEdge id 2) :
    e ∈ (example5WalkOfBits n x).edges ↔
      ∃ (i : Fin n), e = .step i.1 (if x i = 0 then 0 else 1) ⟨0, by simp⟩ := by
  induction n with
  | zero => simp [example5WalkOfBits]
  | succ n ih =>
    simp only [example5WalkOfBits, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, rfl⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hin : i.1 < n
      · exact Or.inl ⟨⟨i.1, hin⟩, rfl⟩
      · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := i.2; omega)
        subst hieq; exact Or.inr rfl

private lemma example5_path_structure_aux {u v : GammaKLVert id 2}
    (p : example5Graph.Walk u v) (hp : p.IsPath) :
    ∀ {a b : ℕ}, u = .cut a → v = .cut b → a ≤ b →
      (∀ w ∈ p.support, ∀ t : ℕ, w = .cut t → a ≤ t) →
      (∀ i : ℕ, a ≤ i → i < b →
        (GammaKLEdge.step i 0 ⟨0, by simp⟩ ∈ p.edges ∧
          GammaKLEdge.step i 1 ⟨0, by simp⟩ ∉ p.edges) ∨
        (GammaKLEdge.step i 1 ⟨0, by simp⟩ ∈ p.edges ∧
          GammaKLEdge.step i 0 ⟨0, by simp⟩ ∉ p.edges)) ∧
      (∀ (i : ℕ) (j : Fin 2) (m : Fin (id (i + 1) - id i)),
        GammaKLEdge.step i j m ∈ p.edges → a ≤ i ∧ i < b) := by
  induction p with
  | nil =>
    intro a b hu hv hab _
    cases hu.symm.trans hv
    exact ⟨fun i h1 h2 ↦ by omega, fun _ _ _ h ↦ by simp at h⟩
  | @cons x y z e h p' ih =>
    intro a b hx hz hab hge
    subst hx hz
    have hcons := (Graph.Walk.isPath_cons e h p').mp hp
    rcases e with ⟨i, j, m⟩
    have hm0 : m = ⟨0, by simp⟩ := Fin.ext (by have := m.2; simp at this; omega)
    subst hm0
    have hy_step : i = a ∧ y = .cut (a + 1) := by
      have h' : ((GammaKLVert.cut a : GammaKLVert id 2) = .cut i ∧ y = .cut (i + 1)) ∨
          ((GammaKLVert.cut a : GammaKLVert id 2) = .cut (i + 1) ∧ y = .cut i) :=
        h.eq_and_eq_or_eq_and_eq (gammaKL_isLink_id 2 i j)
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases h1; exact ⟨rfl, h2⟩
      · cases h1
        have := hge y (by simp [p'.start_mem_support]) i h2; omega
    rcases hy_step with ⟨hia, hy⟩
    subst i
    have ha1_le_b : a + 1 ≤ b := by
      by_contra hlt
      have hab_eq : a = b := by omega
      subst hab_eq; exact hcons.2 p'.end_mem_support
    have hge' : ∀ w ∈ p'.support, ∀ t : ℕ, w = .cut t → a + 1 ≤ t := by
      intro w hw t hwt
      have hle := hge w (by simp [hw]) t hwt
      have hne : t ≠ a := fun hEq ↦ hcons.2 ((hEq ▸ hwt) ▸ hw)
      omega
    obtain ⟨hih_mid, hih_bd⟩ := ih hcons.1 hy rfl ha1_le_b hge'
    constructor
    · intro k hka hkb
      by_cases hka' : k = a
      · subst k
        have hnot_p' : ∀ j' : Fin 2, GammaKLEdge.step a j' ⟨0, by simp⟩ ∉ p'.edges := fun j' hm ↦
          by have := (hih_bd a j' ⟨0, by simp⟩ hm).1; omega
        fin_cases j
        · exact Or.inl ⟨by simp, by simp [hnot_p' 1]⟩
        · exact Or.inr ⟨by simp, by simp [hnot_p' 0]⟩
      · have hmem_iff : ∀ j' : Fin 2,
            GammaKLEdge.step k j' ⟨0, by simp⟩ ∈
              (Graph.Walk.cons (.step a j ⟨0, by simp⟩) h p').edges ↔
            GammaKLEdge.step k j' ⟨0, by simp⟩ ∈ p'.edges := fun j' ↦ by
          simp only [Graph.Walk.edges_cons, List.mem_cons]
          exact ⟨fun hm ↦ hm.resolve_left (by intro hEq; cases hEq; exact hka' rfl), Or.inr⟩
        simpa only [hmem_iff] using hih_mid k (by omega) hkb
    · intro k j' m' hmem
      simp only [Graph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hEq | hmem'
      · cases hEq; omega
      · have := hih_bd k j' m' hmem'; omega

private lemma example5_path_structure {a b : ℕ} (hab : a ≤ b)
    (p : example5Graph.Walk (.cut a) (.cut b)) (hp : p.IsPath)
    (hge : ∀ v ∈ p.support, ∀ t : ℕ, v = .cut t → a ≤ t) :
    (∀ i : ℕ, a ≤ i → i < b →
      (GammaKLEdge.step i 0 ⟨0, by simp⟩ ∈ p.edges ∧
        GammaKLEdge.step i 1 ⟨0, by simp⟩ ∉ p.edges) ∨
      (GammaKLEdge.step i 1 ⟨0, by simp⟩ ∈ p.edges ∧
        GammaKLEdge.step i 0 ⟨0, by simp⟩ ∉ p.edges)) ∧
    (∀ (i : ℕ) (j : Fin 2) (m : Fin (id (i + 1) - id i)),
      GammaKLEdge.step i j m ∈ p.edges → a ≤ i ∧ i < b) :=
  example5_path_structure_aux p hp rfl rfl hab hge

/-- **Example 5** (Section 4, p. 10): bijection $f_n : P_{v_n}(\Gamma_{\mathrm{id}, 2}) \simeq
(\mathbb{Z}/2\mathbb{Z})^n$ mapping a simple path to its bit sequence of branch choices. -/
def example5Equiv (n : ℕ) :
    EndpointSimplePath example5Graph (.cut 0) (.cut n) ≃ HammingCube n where
  toFun γ := Hamming.toHamming fun i : Fin n ↦
    if GammaKLEdge.step i.1 1 ⟨0, by simp⟩ ∈ γ.edgeFinset then (1 : ZMod 2) else 0
  invFun x := ⟨example5WalkOfBits n (Hamming.ofHamming x),
    example5WalkOfBits_isPath n (Hamming.ofHamming x)⟩
  left_inv γ := by
    apply EndpointSimplePath.ext_edgeFinset
    have hstr := example5_path_structure (Nat.zero_le n) γ.1 γ.2 (fun _ _ _ _ ↦ Nat.zero_le _)
    ext e
    rcases e with ⟨i, j, m⟩
    have hm0 : m = ⟨0, by simp⟩ := Fin.ext (by have := m.2; simp at this; omega)
    subst hm0
    rw [EndpointSimplePath.mem_edgeFinset_iff, EndpointSimplePath.mem_edgeFinset_iff,
      example5WalkOfBits_mem_edges]
    simp only [Hamming.ofHamming_toHamming, EndpointSimplePath.mem_edgeFinset_iff]
    constructor
    · rintro ⟨k, hEq⟩
      cases hEq
      have hk := hstr.1 k.1 (Nat.zero_le _) k.2
      by_cases h1 : GammaKLEdge.step k.1 1 ⟨0, by simp⟩ ∈ γ.1.edges
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rcases hk with ⟨h0, _⟩ | ⟨h1', _⟩
        · exact h0
        · exact absurd h1' h1
    · intro he
      have hin : i < n := (hstr.2 i j ⟨0, by simp⟩ he).2
      refine ⟨⟨i, hin⟩, ?_⟩
      have hi := hstr.1 i (Nat.zero_le _) hin
      fin_cases j
      · rcases hi with ⟨_, h1not⟩ | ⟨_, h0not⟩
        · simp [h1not]
        · exact absurd he h0not
      · have he1 : GammaKLEdge.step i 1 ⟨0, by simp⟩ ∈ γ.1.edges := he
        simp [he1]
  right_inv x := by
    apply Hamming.ofHamming.injective
    funext i
    simp only [Hamming.ofHamming_toHamming, EndpointSimplePath.mem_edgeFinset_iff,
      example5WalkOfBits_mem_edges]
    by_cases hx : Hamming.ofHamming x i = 0
    · rw [hx]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨k, hEq⟩
      have hik : i.1 = k.1 := by injection hEq
      have hik' : i = k := Fin.ext hik
      subst hik'
      have hj : (1 : Fin 2) = if Hamming.ofHamming x i = 0 then 0 else 1 := by
        injection hEq
      simp [hx] at hj
    · have hx1 : Hamming.ofHamming x i = 1 := by
        generalize hv : Hamming.ofHamming x i = v at hx ⊢
        fin_cases v
        · exact absurd rfl hx
        · rfl
      rw [hx1]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨i, by simp [hx1]⟩ hnot

/-- **Example 5** (Section 4, p. 10): the bijection `example5Equiv n` scales distances by $2$:
$d(\gamma, \delta) = 2\,\rho(f_n(\gamma), f_n(\delta))$. -/
theorem example5Equiv_dist (n : ℕ)
    (γ δ : EndpointSimplePath example5Graph (.cut 0) (.cut n)) :
    @dist _ (EndpointSimplePath.metricSpace example5Graph (.cut 0) (.cut n)).toDist γ δ =
      2 * dist (example5Equiv n γ) (example5Equiv n δ) := by
  rw [EndpointSimplePath.dist_eq, Hamming.dist_eq_hammingDist, hammingDist]
  have hγ := example5_path_structure (Nat.zero_le n) γ.1 γ.2 (fun _ _ _ _ ↦ Nat.zero_le _)
  have hδ := example5_path_structure (Nat.zero_le n) δ.1 δ.2 (fun _ _ _ _ ↦ Nat.zero_le _)
  let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    Hamming.ofHamming (example5Equiv n γ) i ≠ Hamming.ofHamming (example5Equiv n δ) i
  have hD_iff : ∀ i : Fin n, i ∈ D ↔
      (GammaKLEdge.step i.1 1 ⟨0, by simp⟩ ∈ γ.1.edges ↔
        GammaKLEdge.step i.1 1 ⟨0, by simp⟩ ∉ δ.1.edges) := by
    intro i
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, example5Equiv, Equiv.coe_fn_mk,
      Hamming.ofHamming_toHamming, EndpointSimplePath.mem_edgeFinset_iff]
    by_cases h1 : GammaKLEdge.step i.1 1 ⟨0, by simp⟩ ∈ γ.1.edges <;>
      by_cases h2 : GammaKLEdge.step i.1 1 ⟨0, by simp⟩ ∈ δ.1.edges <;> simp [h1, h2]
  let S0 : Finset (GammaKLEdge id 2) :=
    D.image (fun i : Fin n ↦ GammaKLEdge.step i.1 0 ⟨0, by simp⟩)
  let S1 : Finset (GammaKLEdge id 2) :=
    D.image (fun i : Fin n ↦ GammaKLEdge.step i.1 1 ⟨0, by simp⟩)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨k, _, hEq⟩
    injection hEq with _ hj
    exact absurd hj (by decide)
  have hsd_eq : γ.edgeFinset ∆ δ.edgeFinset = S0 ∪ S1 := by
    ext e
    rcases e with ⟨i, j, m⟩
    have hm0 : m = ⟨0, by simp⟩ := Fin.ext (by have := m.2; simp at this; omega)
    subst hm0
    simp only [Finset.mem_symmDiff, EndpointSimplePath.mem_edgeFinset_iff, Finset.mem_union, S0,
      S1, Finset.mem_image]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hin : i < n := (hγ.2 i j ⟨0, by simp⟩ h1).2
        have hγi := hγ.1 i (Nat.zero_le _) hin
        have hδi := hδ.1 i (Nat.zero_le _) hin
        fin_cases j
        · left
          refine ⟨⟨i, hin⟩, (hD_iff ⟨i, hin⟩).mpr ?_, rfl⟩
          rcases hγi with ⟨_, hγ1⟩ | ⟨_, hγ0⟩
          · rcases hδi with ⟨hδ0, _⟩ | ⟨hδ1, _⟩
            · exact absurd hδ0 h2
            · simp [hγ1, hδ1]
          · exact absurd h1 hγ0
        · right
          have h1' : GammaKLEdge.step i 1 ⟨0, by simp⟩ ∈ γ.1.edges := h1
          have h2' : GammaKLEdge.step i 1 ⟨0, by simp⟩ ∉ δ.1.edges := h2
          exact ⟨⟨i, hin⟩, (hD_iff ⟨i, hin⟩).mpr (by simp [h1', h2']), rfl⟩
      · have hin : i < n := (hδ.2 i j ⟨0, by simp⟩ h1).2
        have hγi := hγ.1 i (Nat.zero_le _) hin
        have hδi := hδ.1 i (Nat.zero_le _) hin
        fin_cases j
        · left
          refine ⟨⟨i, hin⟩, (hD_iff ⟨i, hin⟩).mpr ?_, rfl⟩
          rcases hδi with ⟨_, hδ1⟩ | ⟨_, hδ0⟩
          · rcases hγi with ⟨hγ0, _⟩ | ⟨hγ1, _⟩
            · exact absurd hγ0 h2
            · simp [hγ1, hδ1]
          · exact absurd h1 hδ0
        · right
          have h2' : GammaKLEdge.step i 1 ⟨0, by simp⟩ ∉ γ.1.edges := h2
          have h1' : GammaKLEdge.step i 1 ⟨0, by simp⟩ ∈ δ.1.edges := h1
          exact ⟨⟨i, hin⟩, (hD_iff ⟨i, hin⟩).mpr (by simp [h2', h1']), rfl⟩
    · rintro (⟨k, hkD, hEq⟩ | ⟨k, hkD, hEq⟩)
      · cases hEq
        have hiff := (hD_iff k).mp hkD
        have hγk := hγ.1 k.1 (Nat.zero_le _) k.2
        have hδk := hδ.1 k.1 (Nat.zero_le _) k.2
        rcases hγk with ⟨hγ0, hγ1⟩ | ⟨hγ1, hγ0⟩ <;> rcases hδk with ⟨hδ0, hδ1⟩ | ⟨hδ1, hδ0⟩
        · exact absurd (hiff.mpr hδ1) hγ1
        · exact Or.inl ⟨hγ0, hδ0⟩
        · exact Or.inr ⟨hδ0, hγ0⟩
        · exact absurd hδ1 (hiff.mp hγ1)
      · cases hEq
        have hiff := (hD_iff k).mp hkD
        by_cases h1 : GammaKLEdge.step k.1 1 ⟨0, by simp⟩ ∈ γ.1.edges
        · exact Or.inl ⟨h1, hiff.mp h1⟩
        · exact Or.inr ⟨by_contra (fun h2 ↦ h1 (hiff.mpr h2)), h1⟩
  have hS0 : S0.card = D.card :=
    Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by injection h)
  have hS1 : S1.card = D.card :=
    Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by injection h)
  have hcard : (γ.edgeFinset ∆ δ.edgeFinset).card = 2 * D.card := by
    rw [hsd_eq, Finset.card_union_of_disjoint hdisj, hS0, hS1]; omega
  change ((γ.edgeFinset ∆ δ.edgeFinset).card : ℝ) = 2 * (D.card : ℝ)
  rw [hcard]; push_cast; ring

/-- **Example 5** (Section 4, p. 10): for any coarse disjoint union data `D_nowak` on Nowak's
space $\bigsqcup_{n \in \mathbb{N}} (\mathbb{Z}/2\mathbb{Z})^n$, there is matching path coarse
union data `D_path` on $P(\Gamma_{\mathrm{id}, 2})$ (with separation scaled by $2$) and a
bijection $\Phi : P(\Gamma_{\mathrm{id}, 2}) \simeq \bigsqcup_n (\mathbb{Z}/2\mathbb{Z})^n$
scaling all distances by the exact constant factor $2$. -/
theorem example5_pathSpace_scaled_isometry
    (D_nowak : CoarseDisjointUnionData ℕ HammingCube) :
    ∃ (D_path : PathCoarseUnionData example5Graph (.cut 0))
      (Φ : PathSpace D_path ≃ CoarseDisjointUnion D_nowak),
      ∀ a b : PathSpace D_path,
        @dist (PathSpace D_path) (PathSpace.metricSpace D_path).toDist a b =
          2 * @dist (CoarseDisjointUnion D_nowak)
            (CoarseDisjointUnion.metricSpace D_nowak).toDist (Φ a) (Φ b) := by
  let eV := example5VertEquiv
  let castPath (v : example5Graph.vertexSet) :
      EndpointSimplePath example5Graph (.cut 0) v.1 ≃
        EndpointSimplePath example5Graph (.cut 0) (.cut (eV v)) :=
    Equiv.cast (congrArg (EndpointSimplePath example5Graph (.cut 0)) (example5VertEquiv_val_eq v))
  have hcast_edgeFinset : ∀ (v : example5Graph.vertexSet)
      (γ : EndpointSimplePath example5Graph (.cut 0) v.1),
      (castPath v γ).edgeFinset = γ.edgeFinset := by
    rintro ⟨v, hv⟩ γ
    cases v with
    | cut n => rfl
    | inner _ _ m => exact absurd m.2 (by simp)
  let _ : ∀ v : example5Graph.vertexSet,
      PseudoMetricSpace (EndpointSimplePath example5Graph (.cut 0) v.1) :=
    fun v ↦ (EndpointSimplePath.metricSpace example5Graph (.cut 0) v.1).toPseudoMetricSpace
  let D_path : PathCoarseUnionData example5Graph (.cut 0) :=
    { basepoint := fun v ↦
        (castPath v).symm ((example5Equiv (eV v)).symm (D_nowak.basepoint (eV v)))
      sep := fun u w ↦ 2 * D_nowak.sep (eV u) (eV w)
      sep_self := fun u ↦ by simp [D_nowak.sep_self]
      sep_comm := fun u w ↦ by simp [D_nowak.sep_comm]
      sep_nonneg := fun u w ↦ by linarith [D_nowak.sep_nonneg (eV u) (eV w)]
      sep_pos := fun u w huw ↦ by
        have hne : eV u ≠ eV w := fun h ↦ huw (eV.injective h)
        linarith [D_nowak.sep_pos (eV u) (eV w) hne]
      sep_triangle := fun u v w ↦ by linarith [D_nowak.sep_triangle (eV u) (eV v) (eV w)]
      finite_le := fun M ↦ by
        have hfin := D_nowak.finite_le (M / 2)
        have hinj : Function.Injective (Prod.map eV eV) := eV.injective.prodMap eV.injective
        refine (hfin.preimage hinj.injOn).subset ?_
        rintro ⟨u, w⟩ ⟨huw, hle⟩
        refine ⟨fun h ↦ huw (eV.injective h), ?_⟩
        change D_nowak.sep (eV u) (eV w) ≤ M / 2
        change 2 * D_nowak.sep (eV u) (eV w) ≤ M at hle
        linarith }
  let Φ : PathSpace D_path ≃ CoarseDisjointUnion D_nowak :=
    { toFun := fun ⟨v, γ⟩ ↦ ⟨eV v, example5Equiv (eV v) (castPath v γ)⟩
      invFun := fun ⟨n, x⟩ ↦ ⟨eV.symm n, (castPath (eV.symm n)).symm ((example5Equiv n).symm x)⟩
      left_inv := fun ⟨v, γ⟩ ↦ by
        rcases v with ⟨v, hv⟩
        cases v with
        | cut n =>
          change (⟨⟨.cut n, hv⟩,
            (example5Equiv n).symm (example5Equiv n γ)⟩ : PathSpace D_path) = _
          simp
        | inner _ _ m => exact absurd m.2 (by simp)
      right_inv := fun ⟨n, x⟩ ↦ by
        change (⟨n, example5Equiv n ((example5Equiv n).symm x)⟩ :
          CoarseDisjointUnion D_nowak) = _
        simp }
  refine ⟨D_path, Φ, fun a b ↦ ?_⟩
  rcases a with ⟨u, γ⟩
  rcases b with ⟨w, δ⟩
  by_cases huw : u = w
  · subst huw
    rw [PathSpace.dist_same D_path u γ δ]
    have hnowak : @dist (CoarseDisjointUnion D_nowak)
        (CoarseDisjointUnion.metricSpace D_nowak).toDist (Φ ⟨u, γ⟩) (Φ ⟨u, δ⟩) =
        dist (example5Equiv (eV u) (castPath u γ)) (example5Equiv (eV u) (castPath u δ)) := by
      rw [CoarseDisjointUnion.metric_dist_eq]
      exact coarseDisjointUnionDist_same D_nowak (eV u) _ _
    rw [hnowak, ← example5Equiv_dist (eV u) (castPath u γ) (castPath u δ),
      EndpointSimplePath.dist_eq, hcast_edgeFinset, hcast_edgeFinset]
  · have hne : eV u ≠ eV w := fun h ↦ huw (eV.injective h)
    rw [PathSpace.dist_ne D_path huw γ δ]
    have hnowak : @dist (CoarseDisjointUnion D_nowak)
        (CoarseDisjointUnion.metricSpace D_nowak).toDist (Φ ⟨u, γ⟩) (Φ ⟨w, δ⟩) =
        dist (example5Equiv (eV u) (castPath u γ)) (D_nowak.basepoint (eV u)) +
          dist (example5Equiv (eV w) (castPath w δ)) (D_nowak.basepoint (eV w)) +
          D_nowak.sep (eV u) (eV w) := by
      rw [CoarseDisjointUnion.metric_dist_eq]
      exact coarseDisjointUnionDist_ne D_nowak hne _ _
    have hbase_u : (γ.edgeFinset ∆ (D_path.basepoint u).edgeFinset).card =
        ((castPath u γ).edgeFinset ∆
          ((example5Equiv (eV u)).symm (D_nowak.basepoint (eV u))).edgeFinset).card := by
      rw [hcast_edgeFinset u γ]
      have hb : (D_path.basepoint u).edgeFinset =
          ((example5Equiv (eV u)).symm (D_nowak.basepoint (eV u))).edgeFinset := by
        simpa [D_path] using (hcast_edgeFinset u (D_path.basepoint u)).symm
      rw [hb]
    have hbase_w : (δ.edgeFinset ∆ (D_path.basepoint w).edgeFinset).card =
        ((castPath w δ).edgeFinset ∆
          ((example5Equiv (eV w)).symm (D_nowak.basepoint (eV w))).edgeFinset).card := by
      rw [hcast_edgeFinset w δ]
      have hb : (D_path.basepoint w).edgeFinset =
          ((example5Equiv (eV w)).symm (D_nowak.basepoint (eV w))).edgeFinset := by
        simpa [D_path] using (hcast_edgeFinset w (D_path.basepoint w)).symm
      rw [hb]
    have hd_u := example5Equiv_dist (eV u) (castPath u γ)
      ((example5Equiv (eV u)).symm (D_nowak.basepoint (eV u)))
    have hd_w := example5Equiv_dist (eV w) (castPath w δ)
      ((example5Equiv (eV w)).symm (D_nowak.basepoint (eV w)))
    rw [EndpointSimplePath.dist_eq, Equiv.apply_symm_apply] at hd_u hd_w
    rw [hnowak]
    change (((γ.edgeFinset ∆ (D_path.basepoint u).edgeFinset).card : ℝ) +
      ((δ.edgeFinset ∆ (D_path.basepoint w).edgeFinset).card : ℝ) +
      2 * D_nowak.sep (eV u) (eV w)) = _
    rw [hbase_u, hbase_w, hd_u, hd_w]
    ring

end Example5Nowak

/-! ## Section 2: Example 6 — Bounded Geometry and Property A for $\Gamma_{\mathbf{k}, l}$ -/

section Example6GammaKL

/-- General bounded-geometry criterion for $\Gamma_{\mathbf{k}, l}$: whenever $k$ is strictly
monotone and the consecutive gaps $k(i + 1) - k(i)$ tend to $\infty$, the path space
$P(\Gamma_{\mathbf{k}, l})$ has bounded geometry. -/
theorem gammaKL_hasBoundedGeometry_of_tendsto {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k)
    (htend : Filter.Tendsto (fun i ↦ k (i + 1) - k i) Filter.atTop Filter.atTop)
    (D : PathCoarseUnionData (gammaKL k l) (.cut 0)) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  refine hasBoundedGeometry_pathSpace_of_cyclesLeIntersecting_bounded D ?_
  intro n
  simpa only [cyclesLeIntersecting_def] using gammaKL_cycles_le_bound (l := l) hk htend n

/-- General property $\mathrm{A}$ criterion for $\Gamma_{\mathbf{k}, l}$: whenever $k$ is
strictly monotone, $l \ge 2$, and $k(i + 1) - k(i) \to \infty$, the path space
$P(\Gamma_{\mathbf{k}, l})$ has property $\mathrm{A}$. -/
theorem gammaKL_hasPropertyA_of_tendsto {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k) (hl : 2 ≤ l)
    (htend : Filter.Tendsto (fun i ↦ k (i + 1) - k i) Filter.atTop Filter.atTop)
    (D : PathCoarseUnionData (gammaKL k l) (.cut 0)) [DecidableEq (PathSpace D)] :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ :=
  hasPropertyA_pathSpace_of_hasBoundedGeometry (gammaKL_hasControlledCycles hk hl) D
    (gammaKL_hasBoundedGeometry_of_tendsto hk htend D)

/-- General Higson–Roe criterion for $\Gamma_{\mathbf{k}, l}$ when $k(i + 1) - k(i) \to \infty$
and $l \ge 2$. -/
theorem gammaKL_satisfiesHigsonRoe_of_tendsto {k : ℕ → ℕ} {l : ℕ} (hk : StrictMono k)
    (hl : 2 ≤ l)
    (htend : Filter.Tendsto (fun i ↦ k (i + 1) - k i) Filter.atTop Filter.atTop)
    (D : PathCoarseUnionData (gammaKL k l) (.cut 0)) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  exact satisfiesHigsonRoe_pathSpace_of_hasPropertyA D
    (gammaKL_hasPropertyA_of_tendsto hk hl htend D)

/-- **Example 6** (Section 5, p. 11): for $\mathbf{k}_1 = (0, 1, 2, 3, \ldots)$
and $l \ge 2$, the path space $P(\Gamma_{\mathbf{k}_1, l})$ does not have bounded geometry. -/
theorem example6_gammaKL_id_not_hasBoundedGeometry {l : ℕ} (hl : 2 ≤ l)
    (D : PathCoarseUnionData (gammaKL id l) (.cut 0)) :
    ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  intro hBG
  obtain ⟨m, hm⟩ := cyclesLeIntersecting_bounded_of_hasBoundedGeometry
    (gammaKL_hasControlledCycles strictMono_id hl) D hBG 2
  obtain ⟨γ, _, hge⟩ := gammaKL_exists_path_intersecting_many_cycles hl (m + 1)
  have hle := (hm ⟨.cut (m + 1), gammaKL_id_cut_mem_vertexSet (by omega) (m + 1)⟩ γ).2
  rw [cyclesLeIntersecting_def] at hle
  omega

/-- **Example 6** (Section 6, p. 12): for $\mathbf{k}_1 = (0, 1, 2, 3, \ldots)$ and $l \ge 2$,
the path space $P(\Gamma_{\mathbf{k}_1, l})$ does not satisfy the Higson–Roe condition. -/
theorem example6_gammaKL_id_not_satisfiesHigsonRoe {l : ℕ} (hl : 2 ≤ l)
    (D : PathCoarseUnionData (gammaKL id l) (.cut 0)) :
    ¬ @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  intro hHR
  exact example6_gammaKL_id_not_hasBoundedGeometry hl D
    (hasBoundedGeometry_of_satisfiesHigsonRoe_of_boundedDegree
      (gammaKL_hasControlledCycles strictMono_id hl)
      (gammaKL_hasUniformlyBoundedDegree strictMono_id hl) D hHR)

/-- **Example 6** (Section 6, p. 12): for $\mathbf{k}_1 = (0, 1, 2, 3, \ldots)$ and $l \ge 2$,
the path space $P(\Gamma_{\mathbf{k}_1, l})$ does not have property $\mathrm{A}$. -/
theorem example6_gammaKL_id_not_hasPropertyA {l : ℕ} (hl : 2 ≤ l)
    (D : PathCoarseUnionData (gammaKL id l) (.cut 0)) [DecidableEq (PathSpace D)] :
    ¬ @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ := by
  intro hA
  exact example6_gammaKL_id_not_satisfiesHigsonRoe hl D
    (satisfiesHigsonRoe_pathSpace_of_hasPropertyA D hA)

/-- The squaring sequence $i \mapsto i^2$ on $\mathbb{N}$ is strictly monotone. -/
theorem strictMono_sq : StrictMono (fun i : ℕ ↦ i ^ 2) :=
  fun _ _ hab ↦ Nat.pow_lt_pow_left hab (by decide)

/-- The consecutive differences $(i + 1)^2 - i^2 = 2i + 1$ tend to $\infty$. -/
theorem tendsto_sq_succ_sub :
    Filter.Tendsto (fun i : ℕ ↦ (i + 1) ^ 2 - i ^ 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun i hi ↦ ?_⟩
  have hsq : (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) := by ring
  omega

/-- **Example 6** (Section 5, p. 11): for $\mathbf{k}_2 = (0, 1, 4, 9, \ldots)$
and $l \ge 2$, the path space $P(\Gamma_{\mathbf{k}_2, l})$ has bounded geometry. -/
theorem example6_gammaKL_sq_hasBoundedGeometry {l : ℕ}
    (D : PathCoarseUnionData (gammaKL (fun i ↦ i ^ 2) l) (.cut 0)) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace :=
  gammaKL_hasBoundedGeometry_of_tendsto strictMono_sq tendsto_sq_succ_sub D

/-- **Example 6** (Section 6, p. 12): for $\mathbf{k}_2 = (0, 1, 4, 9, \ldots)$ and $l \ge 2$,
the path space $P(\Gamma_{\mathbf{k}_2, l})$ has property $\mathrm{A}$. -/
theorem example6_gammaKL_sq_hasPropertyA {l : ℕ} (hl : 2 ≤ l)
    (D : PathCoarseUnionData (gammaKL (fun i ↦ i ^ 2) l) (.cut 0)) [DecidableEq (PathSpace D)] :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ :=
  gammaKL_hasPropertyA_of_tendsto strictMono_sq hl tendsto_sq_succ_sub D

/-- **Example 6** (Section 6, p. 12): for $\mathbf{k}_2 = (0, 1, 4, 9, \ldots)$ and $l \ge 2$,
the path space $P(\Gamma_{\mathbf{k}_2, l})$ satisfies the Higson–Roe condition. -/
theorem example6_gammaKL_sq_satisfiesHigsonRoe {l : ℕ} (hl : 2 ≤ l)
    (D : PathCoarseUnionData (gammaKL (fun i ↦ i ^ 2) l) (.cut 0)) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace :=
  gammaKL_satisfiesHigsonRoe_of_tendsto strictMono_sq hl tendsto_sq_succ_sub D

end Example6GammaKL

/-! ## Section 3: Example 7 (Fan Graph) — Bounded Geometry and Property A for Example 4 -/

section Example7FanGraph

/-- **Example 7** (Section 5, p. 11, fan-graph part): the path space $P(\Gamma)$ of the
triangular fan/column graph `example4Graph` from Example 4 has bounded geometry. -/
theorem example4Graph_hasBoundedGeometry
    (D : PathCoarseUnionData example4Graph example4Root) :
    @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  refine hasBoundedGeometry_pathSpace_of_cyclesLeIntersecting_bounded D ?_
  intro n
  simpa only [cyclesLeIntersecting_def] using example4Graph_cycles_le_bound n

/-- **Example 7** (Section 6, p. 12, fan-graph part): the path space $P(\Gamma)$ of
`example4Graph` has property $\mathrm{A}$. -/
theorem example4Graph_hasPropertyA
    (D : PathCoarseUnionData example4Graph example4Root) [DecidableEq (PathSpace D)] :
    @HasPropertyA (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace _ :=
  hasPropertyA_pathSpace_of_hasBoundedGeometry example4Graph_hasControlledCycles D
    (example4Graph_hasBoundedGeometry D)

/-- **Example 7** (Section 6, p. 12, fan-graph part): the path space $P(\Gamma)$ of
`example4Graph` satisfies the Higson–Roe condition. -/
theorem example4Graph_satisfiesHigsonRoe
    (D : PathCoarseUnionData example4Graph example4Root) :
    @SatisfiesHigsonRoe (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace := by
  classical
  exact satisfiesHigsonRoe_pathSpace_of_hasPropertyA D (example4Graph_hasPropertyA D)

end Example7FanGraph

/-! ## Section 4: Non-Vacuity and Joint-Hypothesis Witness -/

section NonVacuity

/-- Non-vacuity and joint-hypothesis witness: both `example4Graph` and `example5Graph` are
loopless connected graphs with controlled cycles and uniformly bounded vertex degrees admitting
path coarse union data; `example4Graph` has bounded geometry, property $\mathrm{A}$, and the
Higson–Roe condition, while `example5Graph` fails all three. -/
theorem nonvacuity_controlledCycles_boundedDegree_examples :
    (HasControlledCycles example4Graph ∧ HasUniformlyBoundedDegree example4Graph ∧
      ∃ D₄ : PathCoarseUnionData example4Graph example4Root,
        @HasBoundedGeometry (PathSpace D₄) (PathSpace.metricSpace D₄).toPseudoMetricSpace ∧
        (∀ [DecidableEq (PathSpace D₄)],
          @HasPropertyA (PathSpace D₄) (PathSpace.metricSpace D₄).toPseudoMetricSpace _) ∧
        @SatisfiesHigsonRoe (PathSpace D₄) (PathSpace.metricSpace D₄).toPseudoMetricSpace) ∧
    (HasControlledCycles example5Graph ∧ HasUniformlyBoundedDegree example5Graph ∧
      ∃ D₅ : PathCoarseUnionData example5Graph (.cut 0),
        ¬ @HasBoundedGeometry (PathSpace D₅) (PathSpace.metricSpace D₅).toPseudoMetricSpace ∧
        (∀ [DecidableEq (PathSpace D₅)],
          ¬ @HasPropertyA (PathSpace D₅) (PathSpace.metricSpace D₅).toPseudoMetricSpace _) ∧
        ¬ @SatisfiesHigsonRoe (PathSpace D₅) (PathSpace.metricSpace D₅).toPseudoMetricSpace) := by
  obtain ⟨D₄⟩ := exists_pathCoarseUnionData example4Graph_connected (v₀ := example4Root) (by simp)
  obtain ⟨D₅⟩ := exists_pathCoarseUnionData (gammaKL_connected strictMono_id (l := 2) le_rfl)
    (v₀ := .cut 0) (gammaKL_id_cut_mem_vertexSet (by omega) 0)
  exact ⟨⟨example4Graph_hasControlledCycles, example4Graph_hasUniformlyBoundedDegree, D₄,
      example4Graph_hasBoundedGeometry D₄,
      fun [DecidableEq (PathSpace D₄)] ↦ example4Graph_hasPropertyA D₄,
      example4Graph_satisfiesHigsonRoe D₄⟩,
    ⟨gammaKL_hasControlledCycles strictMono_id le_rfl,
      gammaKL_hasUniformlyBoundedDegree strictMono_id le_rfl, D₅,
      example6_gammaKL_id_not_hasBoundedGeometry le_rfl D₅,
      fun [DecidableEq (PathSpace D₅)] ↦ example6_gammaKL_id_not_hasPropertyA le_rfl D₅,
      example6_gammaKL_id_not_satisfiesHigsonRoe le_rfl D₅⟩⟩

end NonVacuity

end Papers.arxiv_2511_15855
