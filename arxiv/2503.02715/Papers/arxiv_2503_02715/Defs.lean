module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Restaurant Supply Problem Definitions, $L_\infty$-Box Helly Theorem, and Restaurant Graph

Formalizes the core definitions and graph-theoretic characterization from Sections 1 and 4 of
Mats Bierwirth, Julia Hütte, Patrick Schnider, and Bettina Speckmann,
"Bounds for $k$-centers of point sets under $L_{\infty}$-bottleneck distance" (`arXiv:2503.02715`):

- **Definition 1.1** (`main.tex:71-73`): `SatisfiesChain`, `SatisfiesByOne`, `SatisfiableByOne`,
  `SatisfiableByK`, and the pairwise-satisfiability ($h = 2$) assumption `PairwiseSatisfiable`
  in an arbitrary `PseudoMetricSpace X`, specialized to the $L_\infty$-plane `ℝ × ℝ` (where
  Mathlib's `Prod.metricSpace` is the $L_\infty$ product metric).
- **Helly's theorem for $L_\infty$-balls (boxes) in $\mathbb{R}^2$**: `dist_plane_le_iff`,
  `closedBall_plane_inter_nonempty_iff`, and `helly_boxes_plane`.
- **Restaurant graph and colorful cliques** (`main.tex:146-154`): `restaurantGraph`,
  `IsColorfulClique`, `HasColorfulCliquePartition`, and **Lemma 4.1**
  (`\label{lem:restaurant_graph}`,
  `satisfiableByOne_iff_hasColorfulCliquePartition`).
-/

public section

namespace Papers.arxiv_2503_02715

section MetricDefinitions

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*} {m : ℕ}

/-- A supermarket chain `s : Fin m → X` `δ`-satisfies a restaurant chain `R : Fin m → X`
(Definition 1.1, `main.tex:71-73`) if there exists a relabeling `σ : Equiv.Perm (Fin m)` of the
stores of `R` such that `dist (s j) (R (σ j)) ≤ δ` for every `j : Fin m`. -/
@[expose]
def SatisfiesChain (δ : ℝ) (R s : Fin m → X) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ j : Fin m, dist (s j) (R (σ j)) ≤ δ

/-- A single supermarket chain `s : Fin m → X` `δ`-satisfies a family of restaurant chains
`R : ι → Fin m → X` if it `δ`-satisfies every chain `R i`. -/
@[expose]
def SatisfiesByOne (δ : ℝ) (R : ι → Fin m → X) (s : Fin m → X) : Prop :=
  ∀ i : ι, SatisfiesChain δ (R i) s

/-- A family of restaurant chains `R : ι → Fin m → X` can be `δ`-satisfied by a single supermarket
chain. -/
@[expose]
def SatisfiableByOne (δ : ℝ) (R : ι → Fin m → X) : Prop :=
  ∃ s : Fin m → X, SatisfiesByOne δ R s

/-- A family of restaurant chains `R : ι → Fin m → X` can be `δ`-satisfied by `k` supermarket chains
(Definition 1.1, `main.tex:71-73`), i.e., `R` can be partitioned into `k` subfamilies each
`δ`-satisfied by one supermarket chain. -/
@[expose]
def SatisfiableByK (δ : ℝ) (R : ι → Fin m → X) (k : ℕ) : Prop :=
  ∃ (assign : ι → Fin k) (s : Fin k → Fin m → X),
    ∀ i : ι, SatisfiesChain δ (R i) (s (assign i))

/-- Pairwise satisfiability ($h = 2$, `main.tex:78`): any two restaurant chains in the family `R`
can be `δ`-satisfied by a single supermarket chain. -/
@[expose]
def PairwiseSatisfiable (δ : ℝ) (R : ι → Fin m → X) : Prop :=
  ∀ i₁ i₂ : ι, ∃ s : Fin m → X, SatisfiesChain δ (R i₁) s ∧ SatisfiesChain δ (R i₂) s

/-- Relabeling the supermarket stores instead of the restaurant stores gives an equivalent
characterization of `SatisfiesChain`. -/
theorem satisfiesChain_iff_relabel_supermarket {δ : ℝ} {R s : Fin m → X} :
    SatisfiesChain δ R s ↔ ∃ τ : Equiv.Perm (Fin m), ∀ j : Fin m, dist (s (τ j)) (R j) ≤ δ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.symm, fun j ↦ ?_⟩
    simpa using hσ (σ.symm j)
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.symm, fun j ↦ ?_⟩
    simpa using hτ (τ.symm j)

/-- A family of restaurant chains is `δ`-satisfiable by `1` supermarket chain if and only if it is
`δ`-satisfiable by a single supermarket chain. -/
theorem satisfiableByK_one_iff {δ : ℝ} {R : ι → Fin m → X} :
    SatisfiableByK δ R 1 ↔ SatisfiableByOne δ R := by
  constructor
  · rintro ⟨assign, s, hs⟩
    refine ⟨s 0, fun i ↦ ?_⟩
    have h0 : assign i = 0 := Subsingleton.elim _ _
    rw [← h0]
    exact hs i
  · rintro ⟨s, hs⟩
    exact ⟨fun _ ↦ 0, fun _ ↦ s, fun i ↦ hs i⟩

/-- Monotonicity of `SatisfiableByK` in the number of supermarket chains `k` when `X` is nonempty.
-/
theorem SatisfiableByK.mono [Nonempty X] {δ : ℝ} {R : ι → Fin m → X} {k₁ k₂ : ℕ}
    (h : SatisfiableByK δ R k₁) (hk : k₁ ≤ k₂) : SatisfiableByK δ R k₂ := by
  obtain ⟨assign, s, hs⟩ := h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun i ↦ Fin.castLE hk (assign i),
    fun c ↦ if hc : c.1 < k₁ then s ⟨c.1, hc⟩ else fun _ ↦ x₀, fun i ↦ ?_⟩
  have hi : (Fin.castLE hk (assign i)).1 < k₁ := (assign i).2
  simpa [hi] using hs i

/-- If a family is `δ`-satisfiable by a single supermarket chain, it is pairwise `δ`-satisfiable. -/
theorem SatisfiableByOne.pairwiseSatisfiable {δ : ℝ} {R : ι → Fin m → X}
    (h : SatisfiableByOne δ R) : PairwiseSatisfiable δ R := by
  obtain ⟨s, hs⟩ := h
  exact fun i₁ i₂ ↦ ⟨s, hs i₁, hs i₂⟩

/-- If two restaurant chains `R₁` and `R₂` are `δ`-satisfied by a single supermarket chain, then
their stores admit a perfect matching of bottleneck distance at most `2 * δ`. -/
theorem exists_perm_dist_le_two_mul_of_common_supermarket {δ : ℝ} {R₁ R₂ s : Fin m → X}
    (h₁ : SatisfiesChain δ R₁ s) (h₂ : SatisfiesChain δ R₂ s) :
    ∃ τ : Equiv.Perm (Fin m), ∀ j : Fin m, dist (R₁ (τ j)) (R₂ j) ≤ 2 * δ := by
  obtain ⟨σ₁, hσ₁⟩ := h₁
  obtain ⟨σ₂, hσ₂⟩ := h₂
  refine ⟨σ₂.symm.trans σ₁, fun j ↦ ?_⟩
  have hA := hσ₁ (σ₂.symm j)
  have hB := hσ₂ (σ₂.symm j)
  rw [Equiv.apply_symm_apply] at hB
  calc dist (R₁ ((σ₂.symm.trans σ₁) j)) (R₂ j)
      ≤ dist (R₁ (σ₁ (σ₂.symm j))) (s (σ₂.symm j)) + dist (s (σ₂.symm j)) (R₂ j) :=
        dist_triangle _ _ _
    _ = dist (s (σ₂.symm j)) (R₁ (σ₁ (σ₂.symm j))) + dist (s (σ₂.symm j)) (R₂ j) := by
        rw [dist_comm (R₁ _)]
    _ ≤ δ + δ := add_le_add hA hB
    _ = 2 * δ := by linarith

end MetricDefinitions

section PlaneLInftyGeometry

/-- Coordinate characterization of the $L_\infty$ distance on `ℝ × ℝ` (`Prod.metricSpace`). -/
theorem dist_plane_le_iff {p q : ℝ × ℝ} {r : ℝ} :
    dist p q ≤ r ↔ |p.1 - q.1| ≤ r ∧ |p.2 - q.2| ≤ r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]

/-- Two closed $L_\infty$-balls of radius `δ` in `ℝ × ℝ` intersect if and only if their centers
are at distance at most `2 * δ`. -/
theorem closedBall_plane_inter_nonempty_iff {p q : ℝ × ℝ} {δ : ℝ} :
    (Metric.closedBall p δ ∩ Metric.closedBall q δ).Nonempty ↔ dist p q ≤ 2 * δ := by
  constructor
  · rintro ⟨s, hs₁, hs₂⟩
    rw [Metric.mem_closedBall] at hs₁ hs₂
    calc dist p q ≤ dist p s + dist s q := dist_triangle p s q
      _ = dist s p + dist s q := by rw [dist_comm p s]
      _ ≤ δ + δ := add_le_add hs₁ hs₂
      _ = 2 * δ := by linarith
  · intro hdist
    refine ⟨((p.1 + q.1) / 2, (p.2 + q.2) / 2), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_plane_le_iff]
      rw [dist_plane_le_iff] at hdist
      constructor <;> rw [abs_le] <;> rcases abs_le.mp hdist.1 with ⟨h1, h2⟩ <;>
        rcases abs_le.mp hdist.2 with ⟨h3, h4⟩ <;> constructor <;> linarith
    · rw [Metric.mem_closedBall, dist_plane_le_iff]
      rw [dist_plane_le_iff] at hdist
      constructor <;> rw [abs_le] <;> rcases abs_le.mp hdist.1 with ⟨h1, h2⟩ <;>
        rcases abs_le.mp hdist.2 with ⟨h3, h4⟩ <;> constructor <;> linarith

/-- **Helly's theorem for $L_\infty$-balls (axis-aligned squares) in $\mathbb{R}^2$**: if every two
points of a finite nonempty family `P : ι → ℝ × ℝ` are at $L_\infty$-distance at most `2 * δ`, then
all closed `δ`-balls around `P` share a common point `s : ℝ × ℝ`. -/
theorem helly_boxes_plane {ι : Type*} [Finite ι] [Nonempty ι] {δ : ℝ}
    {P : ι → ℝ × ℝ} (hpair : ∀ a b : ι, dist (P a) (P b) ≤ 2 * δ) :
    ∃ s : ℝ × ℝ, ∀ a : ι, dist s (P a) ≤ δ := by
  have := Fintype.ofFinite ι
  let xMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : ι ↦ (P a).1)
  let yMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : ι ↦ (P a).2)
  obtain ⟨ax, -, hax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : ι ↦ (P a).1)
  obtain ⟨ay, -, hay⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : ι ↦ (P a).2)
  refine ⟨(xMax - δ, yMax - δ), fun a ↦ ?_⟩
  rw [dist_plane_le_iff]
  have hxa_le : (P a).1 ≤ xMax := Finset.le_sup' (fun b : ι ↦ (P b).1) (Finset.mem_univ a)
  have hya_le : (P a).2 ≤ yMax := Finset.le_sup' (fun b : ι ↦ (P b).2) (Finset.mem_univ a)
  have hdx : |(P ax).1 - (P a).1| ≤ 2 * δ := (dist_plane_le_iff.mp (hpair ax a)).1
  have hdy : |(P ay).2 - (P a).2| ≤ 2 * δ := (dist_plane_le_iff.mp (hpair ay a)).2
  have hdx' : xMax - (P a).1 ≤ 2 * δ := by
    dsimp only [xMax]; rw [hax]; exact (abs_le.mp hdx).2
  have hdy' : yMax - (P a).2 ≤ 2 * δ := by
    dsimp only [yMax]; rw [hay]; exact (abs_le.mp hdy).2
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end PlaneLInftyGeometry

section RestaurantGraph

/-- The *restaurant graph* `G` of `n` restaurant chains with `m` stores each in `(ℝ × ℝ, L_∞)`
(`main.tex:146`): vertices are store occurrences `(i, j) : Fin n × Fin m`, and two stores from
different chains (`i₁ ≠ i₂`) are adjacent iff their `δ`-balls intersect (`dist ≤ 2 * δ`). -/
@[expose]
def restaurantGraph {n m : ℕ} (δ : ℝ) (R : Fin n → Fin m → ℝ × ℝ) :
    SimpleGraph (Fin n × Fin m) where
  Adj u v := u.1 ≠ v.1 ∧ dist (R u.1 u.2) (R v.1 v.2) ≤ 2 * δ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `restaurantGraph`. -/
theorem restaurantGraph_adj_iff {n m : ℕ} {δ : ℝ} {R : Fin n → Fin m → ℝ × ℝ}
    {u v : Fin n × Fin m} :
    (restaurantGraph δ R).Adj u v ↔ u.1 ≠ v.1 ∧ dist (R u.1 u.2) (R v.1 v.2) ≤ 2 * δ :=
  Iff.rfl

/-- A clique `C` in a graph `G` on `Fin n × Fin m` is *colorful* (`main.tex:146`) if it is a clique
in `G` and contains exactly one store from each restaurant chain `i : Fin n`. -/
@[expose]
def IsColorfulClique {n m : ℕ} (G : SimpleGraph (Fin n × Fin m))
    (C : Set (Fin n × Fin m)) : Prop :=
  G.IsClique C ∧ ∀ i : Fin n, ∃! j : Fin m, (i, j) ∈ C

/-- The vertex set of `G : SimpleGraph (Fin n × Fin m)` can be partitioned into `m` colorful
cliques (`main.tex:149`). -/
@[expose]
def HasColorfulCliquePartition {n m : ℕ} (G : SimpleGraph (Fin n × Fin m)) : Prop :=
  ∃ P : Fin m → Set (Fin n × Fin m),
    (∀ q : Fin m, IsColorfulClique G (P q)) ∧
    Pairwise (Function.onFun Disjoint P) ∧
    (⋃ q : Fin m, P q) = Set.univ

/-- Equivalence between partitioning `G` into `m` colorful cliques and selecting relabelings
`σ : Fin n → Equiv.Perm (Fin m)` whose columns form cliques in `G`. -/
theorem hasColorfulCliquePartition_iff_exists_perm {n m : ℕ}
    {G : SimpleGraph (Fin n × Fin m)} :
    HasColorfulCliquePartition G ↔
      ∃ σ : Fin n → Equiv.Perm (Fin m),
        ∀ (q : Fin m) (i₁ i₂ : Fin n), i₁ ≠ i₂ → G.Adj (i₁, σ i₁ q) (i₂, σ i₂ q) := by
  classical
  constructor
  · rintro ⟨P, hcl, hdisj, hunion⟩
    have hfn : ∀ (q : Fin m) (i : Fin n), ∃! j : Fin m, (i, j) ∈ P q :=
      fun q i ↦ (hcl q).2 i
    let f : Fin n → Fin m → Fin m := fun i q ↦ (hfn q i).choose
    have hf_mem : ∀ i q, (i, f i q) ∈ P q := fun i q ↦ (hfn q i).choose_spec.1
    have hf_inj : ∀ i : Fin n, Function.Injective (f i) := by
      intro i q₁ q₂ heq
      by_contra hne
      have h1 : (i, f i q₁) ∈ P q₁ := hf_mem i q₁
      have h2 : (i, f i q₁) ∈ P q₂ := heq ▸ hf_mem i q₂
      exact Set.disjoint_left.mp (hdisj hne) h1 h2
    let σ : Fin n → Equiv.Perm (Fin m) := fun i ↦ Equiv.ofBijective (f i)
      ((Finite.injective_iff_bijective).mp (hf_inj i))
    refine ⟨σ, fun q i₁ i₂ hne ↦ ?_⟩
    have hu : (i₁, σ i₁ q) ∈ P q := hf_mem i₁ q
    have hv : (i₂, σ i₂ q) ∈ P q := hf_mem i₂ q
    have huv : (i₁, σ i₁ q) ≠ (i₂, σ i₂ q) := fun h ↦ hne (congrArg Prod.fst h)
    exact (hcl q).1 hu hv huv
  · rintro ⟨σ, hadj⟩
    refine ⟨fun q ↦ {v : Fin n × Fin m | v.2 = σ v.1 q}, ?_, ?_, ?_⟩
    · intro q
      refine ⟨?_, fun i ↦ ⟨σ i q, rfl, fun j hj ↦ hj⟩⟩
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hne
      dsimp only [Set.mem_ofPred_eq] at h₁ h₂
      subst h₁; subst h₂
      have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
      exact hadj q i₁ i₂ hi
    · intro q₁ q₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨i, j⟩ h₁ h₂
      dsimp only [Set.mem_ofPred_eq] at h₁ h₂
      exact hne ((σ i).injective (h₁.symm.trans h₂))
    · ext ⟨i, j⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨(σ i).symm j, by simp⟩

/-- **Lemma 4.1** (`\label{lem:restaurant_graph}`, `main.tex:148-154`): for `0 ≤ δ`, `n` restaurant
chains with `m` stores each in `(ℝ × ℝ, L_∞)` can be `δ`-satisfied by a single supermarket chain if
and only if the vertex set of `restaurantGraph δ R` can be partitioned into `m` colorful cliques. -/
theorem satisfiableByOne_iff_hasColorfulCliquePartition {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Fin n → Fin m → ℝ × ℝ) :
    SatisfiableByOne δ R ↔ HasColorfulCliquePartition (restaurantGraph δ R) := by
  rw [hasColorfulCliquePartition_iff_exists_perm]
  constructor
  · rintro ⟨s, hs⟩
    choose σ hσ using hs
    refine ⟨σ, fun q i₁ i₂ hne ↦ ⟨hne, ?_⟩⟩
    calc dist (R i₁ (σ i₁ q)) (R i₂ (σ i₂ q))
        ≤ dist (R i₁ (σ i₁ q)) (s q) + dist (s q) (R i₂ (σ i₂ q)) := dist_triangle _ _ _
      _ = dist (s q) (R i₁ (σ i₁ q)) + dist (s q) (R i₂ (σ i₂ q)) := by rw [dist_comm (R i₁ _)]
      _ ≤ δ + δ := add_le_add (hσ i₁ q) (hσ i₂ q)
      _ = 2 * δ := by linarith
  · rintro ⟨σ, hadj⟩
    cases n with
    | zero =>
      exact ⟨fun _ ↦ (0, 0), fun i ↦ Fin.elim0 i⟩
    | succ n' =>
      have hcol : ∀ q : Fin m, ∃ sq : ℝ × ℝ, ∀ i : Fin (n' + 1), dist sq (R i (σ i q)) ≤ δ := by
        intro q
        refine helly_boxes_plane (P := fun i : Fin (n' + 1) ↦ R i (σ i q)) fun a b ↦ ?_
        by_cases hab : a = b
        · subst hab; rw [dist_self]; linarith
        · exact (hadj q a b hab).2
      choose s hs using hcol
      exact ⟨s, fun i ↦ ⟨σ i, fun q ↦ hs q i⟩⟩

/-- Non-degenerate non-vacuity witness for Lemma 4.1: two distinct chains with two distinct stores
each at radius `δ = 1` are jointly satisfiable and partition `restaurantGraph` into 2 colorful
cliques. -/
theorem exists_nondegenerate_restaurantGraph_witness :
    ∃ (R : Fin 2 → Fin 2 → ℝ × ℝ),
      R 0 ≠ R 1 ∧ R 0 0 ≠ R 0 1 ∧
      SatisfiableByOne (1 : ℝ) R ∧
      HasColorfulCliquePartition (restaurantGraph (1 : ℝ) R) := by
  let R : Fin 2 → Fin 2 → ℝ × ℝ :=
    fun i j ↦ if i = 0 then (if j = 0 then (0, 0) else (4, 0))
      else (if j = 0 then (5, 0) else (1, 0))
  have hsat : SatisfiableByOne (1 : ℝ) R := by
    refine ⟨fun q ↦ if q = 0 then (0, 0) else (4, 0), fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨Equiv.refl (Fin 2), fun j ↦ ?_⟩
      fin_cases j
      · rw [dist_plane_le_iff]; dsimp only [R, Equiv.refl_apply]; norm_num
      · rw [dist_plane_le_iff]; dsimp only [R, Equiv.refl_apply]; norm_num
    · refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
      fin_cases j
      · rw [dist_plane_le_iff]; simp [R]
      · rw [dist_plane_le_iff]; simp [R]; norm_num
  refine ⟨R, ?_, ?_, hsat,
    (satisfiableByOne_iff_hasColorfulCliquePartition (by norm_num) R).mp hsat⟩
  · intro h
    have h1 := congrArg Prod.fst (congrFun h 0)
    dsimp only [R] at h1
    norm_num at h1
  · intro h
    have h1 := congrArg Prod.fst h
    dsimp only [R] at h1
    norm_num at h1

end RestaurantGraph

end Papers.arxiv_2503_02715
