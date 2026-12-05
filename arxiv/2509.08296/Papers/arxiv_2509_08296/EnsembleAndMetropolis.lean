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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import PaperLib.GroupTheory.GroupAction.WeightedBurnside
public import Papers.arxiv_2509_08296.OccupationAndOperators

/-!
# Occupation-Diagonal Hamiltonians, Canonical Ensembles, and Orbital Metropolis MCMC

Formalizes Section 4.0 (lines 704–735 and 771–814) of Kassahun Betre and Nathan Lewis,
*Dynamical Quantum Multigraphs* (`arXiv:2509.08296v1`):
1. `singleEdgeHam`, `freeMultigraphHam` (Eqs. 721–722), `graphClassHam` (Eq. 728),
   `generalDiagHam` (Eq. 732), and `generalDiagHam_singleEdge_eq_freeMultigraphHam` (line 734).
2. `simpleGraphAutSubgroup_compl` (line 772), `labeledPartitionFn`, `labeledBoltzmannProb`,
   `unlabeledPartitionFn`, `unlabeledBoltzmannProb`, and orbit-stabilizer identity Eq. (787).
3. `flipEdge`, `labeledMetropolisStep` detailed balance Eq. (794), `orbitalMetropolisStep`
   (Eq. 795) detailed balance wrt `orbitalLabeledProb`, pushforward marginal and `S_N`-lumpability
   to `orbitalUnlabeledStep` (Eq. 800), plus `N = 3, β = 0` counterexamples to line 803 and
   Eq. (805).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators
attribute [scoped instance] simpleGraphMulAction

/-! ### 1. Single-Edge Flip and Edge-Permutation Helpers -/

/-- Single-edge flip `flipEdge G e` toggling `e : UndirEdge N` in `G` (line 791). -/
def flipEdge {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) : SimpleGraph (Fin N) where
  Adj u v := if s(u, v) = e.1 then ¬ G.Adj u v else G.Adj u v
  symm := ⟨fun u v h ↦ by
    rw [Sym2.eq_swap (a := v) (b := u)]; split_ifs at h ⊢
    · exact fun hadj ↦ h hadj.symm
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hne : s(u, u) ≠ e.1 := fun heq ↦ by
      have hs := e.2; rw [← heq, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs; exact hs rfl
    simp only [hne, ↓reduceIte] at h; exact G.loopless.irrefl u h⟩

@[simp] theorem flipEdge_adj {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) (u v : Fin N) :
    (flipEdge G e).Adj u v ↔ (if s(u, v) = e.1 then ¬ G.Adj u v else G.Adj u v) := by rfl

/-- Toggling the same undirected edge `e` twice restores `G`. -/
@[simp] theorem flipEdge_flipEdge {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) :
    flipEdge (flipEdge G e) e = G := by ext u v; by_cases h : s(u, v) = e.1 <;> simp [h]

theorem flipEdge_ne_self {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) :
    flipEdge G e ≠ G := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v =>
    intro heq; have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj heq) u) v; simp at hadj

theorem flipEdge_injective {N : ℕ} (G : SimpleGraph (Fin N)) :
    Function.Injective (flipEdge G) := by
  rintro ⟨s₁, _⟩ ⟨s₂, _⟩ heq; by_contra hne
  have hsne : s₁ ≠ s₂ := fun h ↦ hne (Subtype.ext h)
  induction s₁ using Sym2.ind with | _ u v =>
    have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj heq) u) v; simp [hsne] at hadj

theorem exists_flipEdge_comm {N : ℕ} (G G' : SimpleGraph (Fin N)) :
    (∃ e : UndirEdge N, flipEdge G e = G') ↔ (∃ e : UndirEdge N, flipEdge G' e = G) :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e, by rw [← he, flipEdge_flipEdge]⟩,
   fun ⟨e, he⟩ ↦ ⟨e, by rw [← he, flipEdge_flipEdge]⟩⟩

private theorem permSimpleGraph_injective {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Function.Injective (permSimpleGraph π : SimpleGraph (Fin N) → _) := fun H₁ H₂ h ↦ by
  rw [← permSimpleGraph_one H₁, ← permSimpleGraph_one H₂, ← inv_mul_cancel π,
    permSimpleGraph_mul, permSimpleGraph_mul, h]

private theorem permUndirEdge_mem_edgeSet_iff {N : ℕ} (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) (e : UndirEdge N) :
    e.1 ∈ (permSimpleGraph π G).edgeSet ↔ (permUndirEdge π⁻¹ e).1 ∈ G.edgeSet := by
  rw [← simpleGraphEquivConfig_apply_eq_zero_iff, simpleGraphEquivConfig_perm,
    permUndirConfig_apply, simpleGraphEquivConfig_apply_eq_zero_iff]

private theorem permUndirEdge_eq_iff {N : ℕ} (π : Equiv.Perm (Fin N)) (e e' : UndirEdge N) :
    e' = permUndirEdge π e ↔ e'.1 ∈ (permSimpleGraph π (flipEdge ⊥ e)).edgeSet := by
  rw [permUndirEdge_mem_edgeSet_iff, show (e' = permUndirEdge π e) ↔ permUndirEdge π⁻¹ e' = e from
    ⟨fun h ↦ by rw [h, permUndirEdge_inv_mul], fun h ↦ by rw [← h, permUndirEdge_mul_inv]⟩]
  rcases permUndirEdge π⁻¹ e' with ⟨s, _⟩; induction s using Sym2.ind with | _ a b =>
    exact Subtype.ext_iff.trans (by simp [SimpleGraph.mem_edgeSet])

/-- Equivariance of `flipEdge` under vertex permutations `π ∈ S_N`. -/
theorem permSimpleGraph_flipEdge {N : ℕ} (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N))
    (e : UndirEdge N) :
    permSimpleGraph π (flipEdge G e) = flipEdge (permSimpleGraph π G) (permUndirEdge π e) := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · have h := permUndirEdge_eq_iff π e ⟨s(u, v), by simp [huv]⟩; rw [Subtype.ext_iff] at h
    have hsym : s(π⁻¹ u, π⁻¹ v) = e.1 ↔ s(u, v) = (permUndirEdge π e).1 :=
      (by simp [SimpleGraph.mem_edgeSet] :
        s(u, v) ∈ (permSimpleGraph π (flipEdge ⊥ e)).edgeSet ↔ _).symm.trans h.symm
    rw [permSimpleGraph_adj, flipEdge_adj, flipEdge_adj, permSimpleGraph_adj]; split_ifs <;> tauto

private theorem exists_permUndirEdge_eq {N : ℕ} (e₁ e₂ : UndirEdge N) :
    ∃ π : Equiv.Perm (Fin N), permUndirEdge π e₁ = e₂ := by
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with | _ a₁ b₁ => induction s₂ using Sym2.ind with | _ a₂ b₂ =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs₁ hs₂
    let σ₁ := Equiv.swap a₁ a₂; let π := Equiv.swap (σ₁ b₁) b₂ * σ₁
    have hne : a₂ ≠ σ₁ b₁ := fun h ↦ hs₁ (σ₁.injective (by simpa [σ₁] using h))
    have ha : π a₁ = a₂ := by simp [π, σ₁, Equiv.swap_apply_of_ne_of_ne hne hs₂]
    have hb : π b₁ = b₂ := by simp [π]
    refine ⟨π, ((permUndirEdge_eq_iff π _ _).mpr ?_).symm⟩
    have hπa : π⁻¹ a₂ = a₁ := by rw [← ha]; simp
    have hπb : π⁻¹ b₂ = b₁ := by rw [← hb]; simp
    simp [SimpleGraph.mem_edgeSet, hπa, hπb]

/-- `(simpleGraphUndirEdges G).card` equals `Nat.card G.edgeSet`. -/
@[simp] theorem card_simpleGraphUndirEdges {N : ℕ} (G : SimpleGraph (Fin N)) :
    (simpleGraphUndirEdges G).card = Nat.card G.edgeSet := by
  let e : simpleGraphUndirEdges G ≃ G.edgeSet :=
    { toFun := fun x ↦ ⟨x.1.1, (mem_simpleGraphUndirEdges G x.1).mp x.2⟩
      invFun := fun s ↦ ⟨⟨s.1, SimpleGraph.edgeSet_mono le_top s.2⟩,
        (mem_simpleGraphUndirEdges G _).mpr s.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]; exact Nat.card_congr e

/-- Vertex relabelings preserve `Nat.card G.edgeSet`. -/
theorem natCard_edgeSet_permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) : Nat.card (permSimpleGraph π G).edgeSet = Nat.card G.edgeSet := by
  rw [← card_simpleGraphUndirEdges, ← card_simpleGraphUndirEdges,
    show simpleGraphUndirEdges (permSimpleGraph π G) =
      (simpleGraphUndirEdges G).image (permUndirEdge π) by
      ext e
      simp only [mem_simpleGraphUndirEdges, permUndirEdge_mem_edgeSet_iff, Finset.mem_image]
      exact ⟨fun h ↦ ⟨permUndirEdge π⁻¹ e, h, permUndirEdge_mul_inv π e⟩,
        fun ⟨e', he', heq⟩ ↦ by rw [← heq, permUndirEdge_inv_mul]; exact he'⟩]
  exact Finset.card_image_of_injective _ fun e₁ e₂ h ↦ by
    rw [← permUndirEdge_inv_mul π e₁, h, permUndirEdge_inv_mul]

/-! ### 2. General Diagonal Quantum Multigraph Hamiltonians (Section 4.0, lines 714–735) -/

/-- One-particle Hamiltonian `H` on `SingleEdgeSpace D` with eigenvalues `E_lvl` (line 714). -/
noncomputable def singleEdgeHam {D : ℕ} (E_lvl : Fin D → ℝ) :
    Module.End ℂ (SingleEdgeSpace D) where
  toFun v := WithLp.toLp 2 (fun n : Fin D ↦ (E_lvl n : ℂ) * v.ofLp n)
  map_add' u v := by ext n; simp [mul_add]
  map_smul' a v := by ext n; simp [mul_left_comm]
@[simp] theorem singleEdgeHam_ofLp {D : ℕ} (E_lvl : Fin D → ℝ) (v : SingleEdgeSpace D)
    (n : Fin D) : (singleEdgeHam E_lvl v).ofLp n = (E_lvl n : ℂ) * v.ofLp n := by rfl

/-- Eigenvalue action `H |n⟩ = E_n |n⟩` on single-edge basis kets (line 714). -/
@[simp] theorem singleEdgeHam_ket {D : ℕ} (E_lvl : Fin D → ℝ) (n : Fin D) :
    singleEdgeHam E_lvl (EuclideanSpace.single n 1) =
      (E_lvl n : ℂ) • EuclideanSpace.single n 1 := by
  classical ext m; simp only [singleEdgeHam_ofLp, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single,
    Pi.single_apply]; split_ifs with h <;> simp [h]

/-- Non-interacting quantum multigraph Hamiltonian `H_0 = ∑_e H_e` (Eqs. 716–717). -/
noncomputable def freeMultigraphHam {N D : ℕ} (E_lvl : Fin D → ℝ) :
    Module.End ℂ (UndirQuantumSpace N D) := ∑ e : UndirEdge N, localEdgeOp e (singleEdgeHam E_lvl)
theorem freeMultigraphHam_def {N D : ℕ} (E_lvl : Fin D → ℝ) :
    freeMultigraphHam (N := N) E_lvl =
      ∑ e : UndirEdge N, localEdgeOp e (singleEdgeHam E_lvl) := by rfl

private theorem localEdgeOp_singleEdgeHam_undirKet {N D : ℕ} (E_lvl : Fin D → ℝ)
    (e : UndirEdge N) (c : UndirMultigraphConfig N D) :
    localEdgeOp e (singleEdgeHam E_lvl) (undirKet c) = (E_lvl (c e) : ℂ) • undirKet c := by
  classical rw [undirKet_def, localEdgeOp_single, Finset.sum_eq_single (c e)]
  · simp [Function.update_eq_self]
  · intro m _ hm; simp [hm]
  · intro h; exact (h (Finset.mem_univ (c e))).elim

/-- Operator identity `H_0 = ∑_{k=0}^{D-1} E_k 𝒩^k` (Eq. 721). -/
theorem freeMultigraphHam_eq_sum_edgeNumberOp {N D : ℕ} (E_lvl : Fin D → ℝ) :
    freeMultigraphHam (N := N) E_lvl = ∑ k : Fin D, (E_lvl k : ℂ) • edgeNumberOp k := by
  refine undirQuantumSpace_ext_ket _ _ fun c ↦ ?_; classical
  simp only [freeMultigraphHam, LinearMap.sum_apply, LinearMap.smul_apply,
    localEdgeOp_singleEdgeHam_undirKet, edgeNumberOp_def, edgeIndicator_undirKet]
  rw [show (∑ e : UndirEdge N, (E_lvl (c e) : ℂ) • undirKet c) =
    ∑ e : UndirEdge N, ∑ k : Fin D, if c e = k then (E_lvl k : ℂ) • undirKet c else 0 from
    Finset.sum_congr rfl fun e _ ↦ by simp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- Eigenvalue equation `H_0 |G_0, ..., G_{D-1}⟩ = (∑_{k=0}^{D-1} E_k n_k) |G_0, ..., G_{D-1}⟩`
(Eq. 722). -/
@[simp] theorem freeMultigraphHam_undirKet {N D : ℕ} (E_lvl : Fin D → ℝ)
    (c : UndirMultigraphConfig N D) :
    freeMultigraphHam E_lvl (undirKet c) =
      (∑ k : Fin D, E_lvl k * (((occupationSets c).part k).card : ℝ) : ℂ) • undirKet c := by
  rw [freeMultigraphHam_eq_sum_edgeNumberOp, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, edgeNumberOp_undirKet, smul_smul, ← Finset.sum_smul,
    Complex.ofReal_natCast]

/-- `subgraphNumberOp k g` depends only on the `S_N`-isomorphism class of `g`. -/
theorem subgraphNumberOp_permSimpleGraph {N D : ℕ} (k : Fin D) (π : Equiv.Perm (Fin N))
    (g : SimpleGraph (Fin N)) :
    subgraphNumberOp (D := D) k (permSimpleGraph π g) = subgraphNumberOp k g := by
  rw [subgraphNumberOp_def, subgraphNumberOp_def]; congr 1; ext h
  simp only [mem_graphLabelings, ← permSimpleGraph_mul]
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ * π, hσ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ * π⁻¹, by simpa [mul_assoc] using hτ⟩⟩

/-- Graph-class Hamiltonian `H_g = ∑_{k=0}^{D-1} E^k_g 𝒩^k_g` (Eq. 728). -/
noncomputable def graphClassHam {N D : ℕ} (E_g : Fin D → ℝ) (g : SimpleGraph (Fin N)) :
    Module.End ℂ (UndirQuantumSpace N D) := ∑ k : Fin D, (E_g k : ℂ) • subgraphNumberOp k g
theorem graphClassHam_def {N D : ℕ} (E_g : Fin D → ℝ) (g : SimpleGraph (Fin N)) :
    graphClassHam (D := D) E_g g = ∑ k : Fin D, (E_g k : ℂ) • subgraphNumberOp k g := by rfl

@[simp] theorem graphClassHam_undirKet {N D : ℕ} (E_g : Fin D → ℝ) (g : SimpleGraph (Fin N))
    (c : UndirMultigraphConfig N D) :
    graphClassHam E_g g (undirKet c) =
      (∑ k : Fin D, E_g k * (((graphLabelings g).filter
        (fun l ↦ simpleGraphUndirEdges l ⊆ (occupationSets c).part k)).card : ℝ) : ℂ) •
        undirKet c := by
  simp only [graphClassHam, LinearMap.sum_apply, LinearMap.smul_apply, subgraphNumberOp_undirKet,
    smul_smul, ← Finset.sum_smul, Complex.ofReal_natCast]

/-- `graphClassHam` is invariant under vertex relabelings `permSimpleGraph π g` (line 726). -/
@[simp] theorem graphClassHam_permSimpleGraph {N D : ℕ} (E_g : Fin D → ℝ) (π : Equiv.Perm (Fin N))
    (g : SimpleGraph (Fin N)) :
    graphClassHam (D := D) E_g (permSimpleGraph π g) = graphClassHam E_g g := by
  simp only [graphClassHam, subgraphNumberOp_permSimpleGraph]

/-- General occupation-diagonal Hamiltonian `H = ∑_{G_u} f(G_u) ∑_k E^k_{G_u} 𝒩^k_{G_u}`
(Eq. 732). -/
noncomputable def generalDiagHam {N D : ℕ} (f : UnlabeledSimpleGraph N → ℝ)
    (E_g : UnlabeledSimpleGraph N → Fin D → ℝ) : Module.End ℂ (UndirQuantumSpace N D) :=
  ∑ G_u : UnlabeledSimpleGraph N, (f G_u : ℂ) • graphClassHam (E_g G_u) G_u.out
theorem generalDiagHam_def {N D : ℕ} (f : UnlabeledSimpleGraph N → ℝ)
    (E_g : UnlabeledSimpleGraph N → Fin D → ℝ) :
    generalDiagHam (D := D) f E_g =
      ∑ G_u : UnlabeledSimpleGraph N, (f G_u : ℂ) • graphClassHam (E_g G_u) G_u.out := by rfl

/-- The unlabeled isomorphism class of single-edge graphs on `Fin N` (`2 ≤ N`). -/
def singleEdgeClass {N : ℕ} (hN : 2 ≤ N) : UnlabeledSimpleGraph N :=
  toUnlabeledSimpleGraph (flipEdge ⊥ ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩)
theorem singleEdgeClass_def {N : ℕ} (hN : 2 ≤ N) :
    singleEdgeClass hN = toUnlabeledSimpleGraph
      (flipEdge ⊥ ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩) := by rfl

private theorem permSimpleGraph_bot {N : ℕ} (π : Equiv.Perm (Fin N)) :
    permSimpleGraph π (⊥ : SimpleGraph (Fin N)) = ⊥ := by ext u v; simp

private theorem simpleGraphUndirEdges_flipEdge_bot {N : ℕ} (e : UndirEdge N) :
    simpleGraphUndirEdges (flipEdge ⊥ e) = {e} := by
  ext ⟨s, _⟩; induction s using Sym2.ind with | _ u v => simp [Subtype.ext_iff]

private theorem graphLabelings_flipEdge_bot {N : ℕ} (e₀ : UndirEdge N) :
    graphLabelings (flipEdge ⊥ e₀) =
      let _ := Classical.decEq (SimpleGraph (Fin N)); Finset.univ.image (flipEdge ⊥) := by
  classical ext H; simp only [mem_graphLabelings, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨π, h⟩ ↦
      ⟨permUndirEdge π e₀, by rw [← h, permSimpleGraph_flipEdge, permSimpleGraph_bot]⟩,
    fun ⟨e, h⟩ ↦ let ⟨π, hπ⟩ := exists_permUndirEdge_eq e₀ e
      ⟨π, by rw [← h, ← hπ, permSimpleGraph_flipEdge, permSimpleGraph_bot]⟩⟩

/-- Specializing `generalDiagHam` to `f = δ_{·, singleEdgeClass}` and `E_g _ = E_lvl` recovers
`freeMultigraphHam E_lvl` (line 734). -/
theorem generalDiagHam_singleEdge_eq_freeMultigraphHam {N D : ℕ} (hN : 2 ≤ N)
    (E_lvl : Fin D → ℝ) :
    generalDiagHam (fun G_u ↦ if G_u = singleEdgeClass hN then 1 else 0) (fun _ ↦ E_lvl) =
      freeMultigraphHam E_lvl := by
  have hsub : ∀ k : Fin D,
      subgraphNumberOp (D := D) k (singleEdgeClass hN).out = edgeNumberOp k := fun k ↦ by
    classical
    let e₀ : UndirEdge N := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
    obtain ⟨π, hπ⟩ :=
      toUnlabeledSimpleGraph_eq_iff.mp (toUnlabeledSimpleGraph_out (singleEdgeClass hN))
    rw [← hπ, subgraphNumberOp_permSimpleGraph, subgraphNumberOp_def,
      graphLabelings_flipEdge_bot e₀, Finset.sum_image (fun _ _ _ _ h ↦ flipEdge_injective ⊥ h),
      edgeNumberOp_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [simpleGraphUndirEdges_flipEdge_bot, subgraphIndicator_def, Finset.noncommProd_singleton]
  rw [generalDiagHam_def, Finset.sum_eq_single (singleEdgeClass hN)]
  · simp only [↓reduceIte, Complex.ofReal_one, one_smul, graphClassHam_def, hsub,
      freeMultigraphHam_eq_sum_edgeNumberOp]
  · intro G_u _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### 3. Canonical Ensembles on Labeled and Unlabeled Simple Graphs (lines 771–790) -/

/-- A simple graph `G` and its complement `Gᶜ` share the same automorphism group (line 772). -/
@[simp] theorem simpleGraphAutSubgroup_compl {N : ℕ} (G : SimpleGraph (Fin N)) :
    simpleGraphAutSubgroup Gᶜ = simpleGraphAutSubgroup G := by
  ext π; rw [mem_simpleGraphAutSubgroup_iff_adj, mem_simpleGraphAutSubgroup_iff_adj]
  constructor <;> intro h i j <;> by_cases hij : i = j
  · subst hij; simp
  · have h' := h i j; have hπ : π i ≠ π j := π.injective.ne hij
    simp only [SimpleGraph.compl_adj] at h'; tauto
  · subst hij; simp
  · simp [SimpleGraph.compl_adj, hij, π.injective.ne hij, h i j]

/-- Vertex relabeling conjugates `simpleGraphAutSubgroup`, preserving its cardinality. -/
theorem natCard_simpleGraphAutSubgroup_permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) :
    Nat.card (simpleGraphAutSubgroup (permSimpleGraph π G)) =
      Nat.card (simpleGraphAutSubgroup G) := by
  refine Nat.card_congr
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨π⁻¹ * σ * π, ?_⟩, invFun := fun ⟨τ, hτ⟩ ↦ ⟨π * τ * π⁻¹, ?_⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext; simp [mul_assoc]
      right_inv := fun ⟨τ, _⟩ ↦ by ext; simp [mul_assoc] }
  · rw [mem_simpleGraphAutSubgroup] at hσ ⊢; rw [permSimpleGraph_mul, permSimpleGraph_mul, hσ,
      ← permSimpleGraph_mul, inv_mul_cancel, permSimpleGraph_one]
  · rw [mem_simpleGraphAutSubgroup] at hτ ⊢; rw [permSimpleGraph_mul, permSimpleGraph_mul,
      ← permSimpleGraph_mul π⁻¹ π, inv_mul_cancel, permSimpleGraph_one, hτ]

/-- Orbit-stabilizer fiber identity: summing `|Γ(G)| / N!` across `toUnlabeledSimpleGraph G = G_u`
yields `1`. -/
theorem sum_fiber_aut_div_factorial {N : ℕ} (G_u : UnlabeledSimpleGraph N) :
    ∑ G ∈ Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u),
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) = 1 := by
  classical
  have hfib : Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u) =
      graphLabelings G_u.out := by
    ext G; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_graphLabelings]
    conv_lhs => rw [← toUnlabeledSimpleGraph_out G_u, toUnlabeledSimpleGraph_eq_iff]
  have hconst : ∀ G ∈ graphLabelings G_u.out,
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) =
        ((Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ) / (N.factorial : ℝ)) := fun G hG ↦ by
    obtain ⟨π, rfl⟩ := (mem_graphLabelings _ _).mp hG
    rw [natCard_simpleGraphAutSubgroup_permSimpleGraph]
  rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have horb := card_graphLabelings_mul_aut G_u.out; dsimp only at horb
  rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)] at horb
  rw [← mul_div_assoc, ← Nat.cast_mul, horb,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))]

/-- Labeled partition function `Z^l_N = ∑_{G_l} e^{-β E(G_l)}` (Eq. 782). -/
noncomputable def labeledPartitionFn {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin N), Real.exp (-β * E G)
theorem labeledPartitionFn_def {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ) :
    labeledPartitionFn β E = ∑ G : SimpleGraph (Fin N), Real.exp (-β * E G) := by rfl
theorem labeledPartitionFn_pos {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ) :
    0 < labeledPartitionFn β E := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⊥, Finset.mem_univ ⊥⟩

/-- Canonical Boltzmann weight `P(G) = e^{-β E(G)} / Z^l_N` on `SimpleGraph (Fin N)` (Eq. 778). -/
noncomputable def labeledBoltzmannProb {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) : ℝ := Real.exp (-β * E G) / labeledPartitionFn β E
theorem labeledBoltzmannProb_def {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) :
    labeledBoltzmannProb β E G = Real.exp (-β * E G) / labeledPartitionFn β E := by rfl
theorem labeledBoltzmannProb_pos {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) : 0 < labeledBoltzmannProb β E G :=
  div_pos (Real.exp_pos _) (labeledPartitionFn_pos β E)
@[simp] theorem sum_labeledBoltzmannProb {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ) :
    ∑ G : SimpleGraph (Fin N), labeledBoltzmannProb β E G = 1 := by
  simp only [labeledBoltzmannProb, ← Finset.sum_div]
  exact div_self (labeledPartitionFn_pos β E).ne'

/-- Unlabeled partition function `Z^u_N = ∑_{G_u} e^{-β E_u(G_u)}` (Eq. 786). -/
noncomputable def unlabeledPartitionFn {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ) : ℝ :=
  ∑ G_u : UnlabeledSimpleGraph N, Real.exp (-β * E_u G_u)
theorem unlabeledPartitionFn_def {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ) :
    unlabeledPartitionFn β E_u = ∑ G_u : UnlabeledSimpleGraph N, Real.exp (-β * E_u G_u) := by rfl
theorem unlabeledPartitionFn_pos {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ) :
    0 < unlabeledPartitionFn β E_u :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨toUnlabeledSimpleGraph ⊥, Finset.mem_univ _⟩

/-- Canonical Boltzmann weight `p_u(G_u) = e^{-β E_u(G_u)} / Z^u_N` on `UnlabeledSimpleGraph N`
(Eqs. 778, 786). -/
noncomputable def unlabeledBoltzmannProb {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ)
    (G_u : UnlabeledSimpleGraph N) : ℝ := Real.exp (-β * E_u G_u) / unlabeledPartitionFn β E_u
theorem unlabeledBoltzmannProb_def {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ)
    (G_u : UnlabeledSimpleGraph N) :
    unlabeledBoltzmannProb β E_u G_u = Real.exp (-β * E_u G_u) / unlabeledPartitionFn β E_u := by
  rfl
theorem unlabeledBoltzmannProb_pos {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ)
    (G_u : UnlabeledSimpleGraph N) : 0 < unlabeledBoltzmannProb β E_u G_u :=
  div_pos (Real.exp_pos _) (unlabeledPartitionFn_pos β E_u)
@[simp] theorem sum_unlabeledBoltzmannProb {N : ℕ} (β : ℝ) (E_u : UnlabeledSimpleGraph N → ℝ) :
    ∑ G_u : UnlabeledSimpleGraph N, unlabeledBoltzmannProb β E_u G_u = 1 := by
  simp only [unlabeledBoltzmannProb, ← Finset.sum_div]
  exact div_self (unlabeledPartitionFn_pos β E_u).ne'

/-- Orbit-stabilizer identity for the unlabeled partition function (Eq. 787):
`Z^u_N = ∑_{G_l} (|Γ(G_l)| / N!) e^{-β E(G_l)}` for any `S_N`-invariant energy `E`. -/
theorem unlabeledPartitionFn_orbitWeight {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) :
    unlabeledPartitionFn β (MulAction.orbitWeight E hE) = ∑ G : SimpleGraph (Fin N),
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) * Real.exp (-β * E G) := by
  classical
  have hfib_sum := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (SimpleGraph (Fin N))))
    (t := (Finset.univ : Finset (UnlabeledSimpleGraph N))) (g := toUnlabeledSimpleGraph)
    (f := fun G : SimpleGraph (Fin N) ↦
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) * Real.exp (-β * E G))
    (fun _ _ ↦ Finset.mem_univ _)).symm
  unfold unlabeledPartitionFn; rw [hfib_sum]; refine Finset.sum_congr rfl fun G_u _ ↦ ?_
  rw [Finset.sum_congr rfl (f := fun G : SimpleGraph (Fin N) ↦
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) * Real.exp (-β * E G))
      (g := fun G ↦ ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) *
        Real.exp (-β * MulAction.orbitWeight E hE G_u))
      (fun G hG ↦ by rw [← (Finset.mem_filter.mp hG).2]; rfl),
    ← Finset.sum_mul, sum_fiber_aut_div_factorial, one_mul]

/-! ### 4. Labeled and Orbital Metropolis MCMC & Lumpability (lines 791–813) -/

private noncomputable def metropolisKernel {N : ℕ}
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) (G G' : SimpleGraph (Fin N)) : ℝ := by
  classical
  exact if G = G' then 1 - (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, A G (flipEdge G e)
    else if ∃ e : UndirEdge N, flipEdge G e = G' then (N.choose 2 : ℝ)⁻¹ * A G G' else 0

private theorem metropolisKernel_self {N : ℕ}
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) (G : SimpleGraph (Fin N)) :
    metropolisKernel A G G = 1 - (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, A G (flipEdge G e) := by
  simp [metropolisKernel]

private theorem metropolisKernel_flipEdge {N : ℕ}
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) (G : SimpleGraph (Fin N))
    (e : UndirEdge N) :
    metropolisKernel A G (flipEdge G e) = (N.choose 2 : ℝ)⁻¹ * A G (flipEdge G e) := by
  simp [metropolisKernel, (flipEdge_ne_self G e).symm, show ∃ e', flipEdge G e' = flipEdge G e
    from ⟨e, rfl⟩]

private theorem metropolisKernel_eq_zero {N : ℕ}
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) {G G' : SimpleGraph (Fin N)}
    (hne : G ≠ G') (hno : ∀ e : UndirEdge N, flipEdge G e ≠ G') :
    metropolisKernel A G G' = 0 := by
  simp [metropolisKernel, hne, show ¬ ∃ e, flipEdge G e = G' from fun ⟨e, he⟩ ↦ hno e he]

private theorem sum_metropolisKernel {N : ℕ}
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ) (G : SimpleGraph (Fin N)) :
    ∑ G' : SimpleGraph (Fin N), metropolisKernel A G G' = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ G), metropolisKernel_self]
  have hoff : (∑ G' ∈ Finset.univ.erase G, metropolisKernel A G G') =
      (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, A G (flipEdge G e) := by
    rw [Finset.sum_congr rfl (g := fun G' ↦
        if ∃ e : UndirEdge N, flipEdge G e = G' then (N.choose 2 : ℝ)⁻¹ * A G G' else 0)
        (fun G' hG' ↦ by simp [metropolisKernel, (Finset.ne_of_mem_erase hG').symm]),
      ← Finset.sum_filter, Finset.mul_sum]
    exact (Finset.sum_bij (fun e _ ↦ flipEdge G e)
      (fun e _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨flipEdge_ne_self G e, Finset.mem_univ _⟩, ⟨e, rfl⟩⟩)
      (fun _ _ _ _ h ↦ flipEdge_injective G h)
      (fun _ hH ↦ by
        obtain ⟨_, e, rfl⟩ := Finset.mem_filter.mp hH; exact ⟨e, Finset.mem_univ e, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hoff, sub_add_cancel]

private theorem metropolisKernel_nonneg {N : ℕ} (hN : 2 ≤ N)
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ)
    (hA0 : ∀ G G', 0 ≤ A G G') (hA1 : ∀ G G', A G G' ≤ 1)
    (G G' : SimpleGraph (Fin N)) : 0 ≤ metropolisKernel A G G' := by
  have hc : 0 < (N.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hN)
  by_cases hGG' : G = G'
  · subst hGG'; rw [metropolisKernel_self, sub_nonneg]
    have hsum_le : ∑ e : UndirEdge N, A G (flipEdge G e) ≤ (N.choose 2 : ℝ) :=
      (Finset.sum_le_sum fun e _ ↦ hA1 G (flipEdge G e)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, card_undirEdge, nsmul_eq_mul, mul_one])
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hc.le)).trans_eq
      (inv_mul_cancel₀ hc.ne')
  · by_cases hex : ∃ e : UndirEdge N, flipEdge G e = G'
    · obtain ⟨e, rfl⟩ := hex; rw [metropolisKernel_flipEdge]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (hA0 G _)
    · rw [metropolisKernel_eq_zero A hGG' (fun e he ↦ hex ⟨e, he⟩)]

private theorem metropolisKernel_detailed_balance {N : ℕ}
    (w : SimpleGraph (Fin N) → ℝ) (hw : ∀ G, 0 < w G)
    (A : SimpleGraph (Fin N) → SimpleGraph (Fin N) → ℝ)
    (hA : ∀ G G', A G G' = min 1 (w G' / w G)) (G G' : SimpleGraph (Fin N)) :
    w G * metropolisKernel A G G' = w G' * metropolisKernel A G' G := by
  by_cases hGG' : G = G'
  · subst hGG'; rfl
  · by_cases hex : ∃ e : UndirEdge N, flipEdge G e = G'
    · obtain ⟨e, rfl⟩ := hex
      have hrev := metropolisKernel_flipEdge A (flipEdge G e) e
      rw [flipEdge_flipEdge] at hrev; rw [metropolisKernel_flipEdge, hrev, hA, hA]
      set H := flipEdge G e
      have hbal : w G * min 1 (w H / w G) = w H * min 1 (w G / w H) := by
        rw [mul_min_of_nonneg _ _ (hw G).le, mul_one, mul_div_cancel₀ _ (hw G).ne',
          mul_min_of_nonneg _ _ (hw H).le, mul_one, mul_div_cancel₀ _ (hw H).ne', min_comm]
      linear_combination (N.choose 2 : ℝ)⁻¹ * hbal
    · rw [metropolisKernel_eq_zero A hGG' (fun e he ↦ hex ⟨e, he⟩),
        metropolisKernel_eq_zero A (Ne.symm hGG')
          (fun e he ↦ hex ((exists_flipEdge_comm G G').mpr ⟨e, he⟩)), mul_zero, mul_zero]

/-- Labeled Metropolis acceptance `A(G → G') = min(1, e^{-β(E(G') - E(G))})` (Eq. 794). -/
noncomputable def labeledMetropolisAccept {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) : ℝ := min 1 (Real.exp (-β * (E G' - E G)))
theorem labeledMetropolisAccept_def {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) :
    labeledMetropolisAccept β E G G' = min 1 (Real.exp (-β * (E G' - E G))) := by rfl

/-- Single-edge-flip Metropolis Markov transition kernel on `SimpleGraph (Fin N)` (Eq. 794). -/
noncomputable def labeledMetropolisStep {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) : ℝ := metropolisKernel (labeledMetropolisAccept β E) G G'
theorem labeledMetropolisStep_def {N : ℕ} [DecidableEq (SimpleGraph (Fin N))] (β : ℝ)
    (E : SimpleGraph (Fin N) → ℝ) (G G' : SimpleGraph (Fin N)) :
    labeledMetropolisStep β E G G' =
      if G = G' then
        1 - (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, labeledMetropolisAccept β E G (flipEdge G e)
      else if ∃ e : UndirEdge N, flipEdge G e = G' then
        (N.choose 2 : ℝ)⁻¹ * labeledMetropolisAccept β E G G'
      else 0 := by
  by_cases h1 : G = G' <;> by_cases h2 : ∃ e : UndirEdge N, flipEdge G e = G' <;>
    simp [labeledMetropolisStep, metropolisKernel, h1, h2]
@[simp] theorem labeledMetropolisStep_self {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) : labeledMetropolisStep β E G G =
      1 - (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, labeledMetropolisAccept β E G (flipEdge G e) :=
  metropolisKernel_self (labeledMetropolisAccept β E) G
@[simp] theorem labeledMetropolisStep_flipEdge {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) (e : UndirEdge N) : labeledMetropolisStep β E G (flipEdge G e) =
      (N.choose 2 : ℝ)⁻¹ * labeledMetropolisAccept β E G (flipEdge G e) :=
  metropolisKernel_flipEdge (labeledMetropolisAccept β E) G e
theorem labeledMetropolisStep_eq_zero {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    {G G' : SimpleGraph (Fin N)} (hne : G ≠ G') (hno : ∀ e : UndirEdge N, flipEdge G e ≠ G') :
    labeledMetropolisStep β E G G' = 0 :=
  metropolisKernel_eq_zero (labeledMetropolisAccept β E) hne hno
theorem labeledMetropolisStep_nonneg {N : ℕ} (hN : 2 ≤ N) (β : ℝ)
    (E : SimpleGraph (Fin N) → ℝ) (G G' : SimpleGraph (Fin N)) :
    0 ≤ labeledMetropolisStep β E G G' :=
  metropolisKernel_nonneg hN (labeledMetropolisAccept β E)
    (fun _ _ ↦ le_min zero_le_one (Real.exp_pos _).le) (fun _ _ ↦ min_le_left _ _) G G'
@[simp] theorem sum_labeledMetropolisStep {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) : ∑ G' : SimpleGraph (Fin N), labeledMetropolisStep β E G G' = 1 :=
  sum_metropolisKernel (labeledMetropolisAccept β E) G

/-- Exact detailed balance for `labeledMetropolisStep` wrt `labeledBoltzmannProb` (Eq. 794). -/
theorem labeledMetropolisStep_detailed_balance {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) :
    labeledBoltzmannProb β E G * labeledMetropolisStep β E G G' =
      labeledBoltzmannProb β E G' * labeledMetropolisStep β E G' G := by
  refine metropolisKernel_detailed_balance (labeledBoltzmannProb β E)
    (labeledBoltzmannProb_pos β E) (labeledMetropolisAccept β E) (fun H₁ H₂ ↦ ?_) G G'
  simp only [labeledMetropolisAccept, labeledBoltzmannProb,
    div_div_div_cancel_right₀ (labeledPartitionFn_pos β E).ne', ← Real.exp_sub]; ring_nf

/-- Orbital Metropolis acceptance
`A(G → G') = min(1, (|Γ(G')| / |Γ(G)|) e^{-β(E(G') - E(G))})` (Eq. 795). -/
noncomputable def orbitalMetropolisAccept {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) : ℝ :=
  min 1 (((Nat.card (simpleGraphAutSubgroup G') : ℝ) /
    (Nat.card (simpleGraphAutSubgroup G) : ℝ)) * Real.exp (-β * (E G' - E G)))
theorem orbitalMetropolisAccept_def {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) :
    orbitalMetropolisAccept β E G G' = min 1 (((Nat.card (simpleGraphAutSubgroup G') : ℝ) /
      (Nat.card (simpleGraphAutSubgroup G) : ℝ)) * Real.exp (-β * (E G' - E G))) := by rfl
theorem orbitalMetropolisAccept_permSimpleGraph {N : ℕ} (β : ℝ) {E : SimpleGraph (Fin N) → ℝ}
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (π : Equiv.Perm (Fin N))
    (G G' : SimpleGraph (Fin N)) :
    orbitalMetropolisAccept β E (permSimpleGraph π G) (permSimpleGraph π G') =
      orbitalMetropolisAccept β E G G' := by
  simp only [orbitalMetropolisAccept, natCard_simpleGraphAutSubgroup_permSimpleGraph, hE]

/-- Stationary weight `(1 / Z^u_N) (|Γ(G)| / N!) e^{-β E(G)}` of the orbital Metropolis chain on
`SimpleGraph (Fin N)` (Eqs. 787, 812). -/
noncomputable def orbitalLabeledProb {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G : SimpleGraph (Fin N)) : ℝ :=
  (((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) * Real.exp (-β * E G)) /
    unlabeledPartitionFn β (MulAction.orbitWeight E hE)
theorem orbitalLabeledProb_def {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G : SimpleGraph (Fin N)) :
    orbitalLabeledProb β E hE G =
      (((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) * Real.exp (-β * E G)) /
        unlabeledPartitionFn β (MulAction.orbitWeight E hE) := by rfl
theorem orbitalLabeledProb_pos {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G : SimpleGraph (Fin N)) :
    0 < orbitalLabeledProb β E hE G :=
  div_pos (mul_pos (div_pos (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr (Nat.factorial_pos N))) (Real.exp_pos _)) (unlabeledPartitionFn_pos _ _)

/-- Pushforward of `orbitalLabeledProb` along `toUnlabeledSimpleGraph` equals
`unlabeledBoltzmannProb`. -/
theorem sum_orbitalLabeledProb_fiber {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G_u : UnlabeledSimpleGraph N) :
    ∑ G ∈ Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u),
      orbitalLabeledProb β E hE G =
      unlabeledBoltzmannProb β (MulAction.orbitWeight E hE) G_u := by
  classical
  rw [Finset.sum_congr rfl (g := fun G ↦
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)) *
        unlabeledBoltzmannProb β (MulAction.orbitWeight E hE) G_u)
      (fun G hG ↦ by
        simp only [orbitalLabeledProb, unlabeledBoltzmannProb, mul_div_assoc]
        rw [← (Finset.mem_filter.mp hG).2]; rfl),
    ← Finset.sum_mul, sum_fiber_aut_div_factorial, one_mul]

@[simp] theorem sum_orbitalLabeledProb {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) :
    ∑ G : SimpleGraph (Fin N), orbitalLabeledProb β E hE G = 1 := by
  classical
  rw [(Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (SimpleGraph (Fin N))))
    (t := (Finset.univ : Finset (UnlabeledSimpleGraph N))) (g := toUnlabeledSimpleGraph)
    (f := orbitalLabeledProb β E hE) (fun _ _ ↦ Finset.mem_univ _)).symm]
  simp_rw [sum_orbitalLabeledProb_fiber]; exact sum_unlabeledBoltzmannProb β _

/-- Single-edge-flip orbital Metropolis transition kernel on `SimpleGraph (Fin N)` (Eq. 795). -/
noncomputable def orbitalMetropolisStep {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G G' : SimpleGraph (Fin N)) : ℝ := metropolisKernel (orbitalMetropolisAccept β E) G G'
theorem orbitalMetropolisStep_def {N : ℕ} [DecidableEq (SimpleGraph (Fin N))] (β : ℝ)
    (E : SimpleGraph (Fin N) → ℝ) (G G' : SimpleGraph (Fin N)) :
    orbitalMetropolisStep β E G G' =
      if G = G' then
        1 - (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, orbitalMetropolisAccept β E G (flipEdge G e)
      else if ∃ e : UndirEdge N, flipEdge G e = G' then
        (N.choose 2 : ℝ)⁻¹ * orbitalMetropolisAccept β E G G'
      else 0 := by
  by_cases h1 : G = G' <;> by_cases h2 : ∃ e : UndirEdge N, flipEdge G e = G' <;>
    simp [orbitalMetropolisStep, metropolisKernel, h1, h2]
@[simp] theorem orbitalMetropolisStep_self {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) : orbitalMetropolisStep β E G G =
      1 - (N.choose 2 : ℝ)⁻¹ * ∑ e : UndirEdge N, orbitalMetropolisAccept β E G (flipEdge G e) :=
  metropolisKernel_self (orbitalMetropolisAccept β E) G
@[simp] theorem orbitalMetropolisStep_flipEdge {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) (e : UndirEdge N) : orbitalMetropolisStep β E G (flipEdge G e) =
      (N.choose 2 : ℝ)⁻¹ * orbitalMetropolisAccept β E G (flipEdge G e) :=
  metropolisKernel_flipEdge (orbitalMetropolisAccept β E) G e
theorem orbitalMetropolisStep_eq_zero {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    {G G' : SimpleGraph (Fin N)} (hne : G ≠ G') (hno : ∀ e : UndirEdge N, flipEdge G e ≠ G') :
    orbitalMetropolisStep β E G G' = 0 :=
  metropolisKernel_eq_zero (orbitalMetropolisAccept β E) hne hno
theorem orbitalMetropolisStep_nonneg {N : ℕ} (hN : 2 ≤ N) (β : ℝ)
    (E : SimpleGraph (Fin N) → ℝ) (G G' : SimpleGraph (Fin N)) :
    0 ≤ orbitalMetropolisStep β E G G' :=
  metropolisKernel_nonneg hN (orbitalMetropolisAccept β E)
    (fun _ _ ↦ le_min zero_le_one
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le))
    (fun _ _ ↦ min_le_left _ _) G G'
@[simp] theorem sum_orbitalMetropolisStep {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (G : SimpleGraph (Fin N)) : ∑ G' : SimpleGraph (Fin N), orbitalMetropolisStep β E G G' = 1 :=
  sum_metropolisKernel (orbitalMetropolisAccept β E) G

/-- Detailed balance of `orbitalMetropolisStep` wrt `orbitalLabeledProb` (lines 795, 812). -/
theorem orbitalMetropolisStep_detailed_balance {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G G' : SimpleGraph (Fin N)) :
    orbitalLabeledProb β E hE G * orbitalMetropolisStep β E G G' =
      orbitalLabeledProb β E hE G' * orbitalMetropolisStep β E G' G := by
  refine metropolisKernel_detailed_balance (orbitalLabeledProb β E hE)
    (orbitalLabeledProb_pos β E hE) (orbitalMetropolisAccept β E) (fun H₁ H₂ ↦ ?_) G G'
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hZ : unlabeledPartitionFn β (MulAction.orbitWeight E hE) ≠ 0 :=
    (unlabeledPartitionFn_pos _ _).ne'
  have hexp : Real.exp (-β * (E H₂ - E H₁)) = Real.exp (-β * E H₂) / Real.exp (-β * E H₁) := by
    rw [← Real.exp_sub]; ring_nf
  simp only [orbitalMetropolisAccept, orbitalLabeledProb]
  congr 1; rw [hexp]; field_simp [hfac, hZ]

/-- `S_N`-equivariance of `orbitalMetropolisStep` for any `S_N`-invariant energy `E`. -/
theorem orbitalMetropolisStep_permSimpleGraph {N : ℕ} (β : ℝ) {E : SimpleGraph (Fin N) → ℝ}
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (π : Equiv.Perm (Fin N))
    (G G' : SimpleGraph (Fin N)) :
    orbitalMetropolisStep β E (permSimpleGraph π G) (permSimpleGraph π G') =
      orbitalMetropolisStep β E G G' := by
  by_cases hGG' : G = G'
  · subst hGG'; rw [orbitalMetropolisStep_self, orbitalMetropolisStep_self]; congr 2
    refine Finset.sum_bij (fun e _ ↦ permUndirEdge π⁻¹ e) (fun _ _ ↦ Finset.mem_univ _)
      (fun e₁ _ e₂ _ h ↦ by rw [← permUndirEdge_mul_inv π e₁, h, permUndirEdge_mul_inv])
      (fun e _ ↦ ⟨permUndirEdge π e, Finset.mem_univ _, permUndirEdge_inv_mul π e⟩) fun e _ ↦ ?_
    rw [show flipEdge (permSimpleGraph π G) e =
      permSimpleGraph π (flipEdge G (permUndirEdge π⁻¹ e)) by
        rw [permSimpleGraph_flipEdge, permUndirEdge_mul_inv],
      orbitalMetropolisAccept_permSimpleGraph β hE π]
  · by_cases hex : ∃ e : UndirEdge N, flipEdge G e = G'
    · obtain ⟨e, rfl⟩ := hex; rw [permSimpleGraph_flipEdge, orbitalMetropolisStep_flipEdge,
        orbitalMetropolisStep_flipEdge, ← permSimpleGraph_flipEdge,
        orbitalMetropolisAccept_permSimpleGraph β hE π]
    · rw [orbitalMetropolisStep_eq_zero β E (fun h ↦ hGG' (permSimpleGraph_injective π h))
        (fun e he ↦ hex ⟨permUndirEdge π⁻¹ e, permSimpleGraph_injective π
          (by rw [permSimpleGraph_flipEdge, permUndirEdge_mul_inv, he])⟩),
        orbitalMetropolisStep_eq_zero β E hGG' (fun e he ↦ hex ⟨e, he⟩)]

private theorem sum_orbitalMetropolisStep_fiber_perm {N : ℕ} (β : ℝ) {E : SimpleGraph (Fin N) → ℝ}
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G'_u : UnlabeledSimpleGraph N)
    (π : Equiv.Perm (Fin N)) (G : SimpleGraph (Fin N)) :
    (∑ G' ∈ Finset.univ.filter (fun G' ↦ toUnlabeledSimpleGraph G' = G'_u),
      orbitalMetropolisStep β E (permSimpleGraph π G) G') =
    (∑ G' ∈ Finset.univ.filter (fun G' ↦ toUnlabeledSimpleGraph G' = G'_u),
      orbitalMetropolisStep β E G G') := by
  classical exact (Finset.sum_bij (fun H _ ↦ permSimpleGraph π H)
    (fun H hH ↦ by simpa using (Finset.mem_filter.mp hH).2)
    (fun _ _ _ _ h ↦ permSimpleGraph_injective π h)
    (fun H hH ↦ ⟨permSimpleGraph π⁻¹ H, by simp [(Finset.mem_filter.mp hH).2],
      by rw [← permSimpleGraph_mul, mul_inv_cancel, permSimpleGraph_one]⟩)
    (fun H _ ↦ (orbitalMetropolisStep_permSimpleGraph β hE π G H).symm)).symm

/-- Lumped Markov transition kernel `P(G_u → G'_u)` on `UnlabeledSimpleGraph N` induced by
`orbitalMetropolisStep` via `S_N`-lumpability (Eqs. 800, 812). -/
noncomputable def orbitalUnlabeledStep {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G_u G'_u : UnlabeledSimpleGraph N) : ℝ :=
  MulAction.orbitWeight (fun G : SimpleGraph (Fin N) ↦
    ∑ G' ∈ Finset.univ.filter (fun G' ↦ toUnlabeledSimpleGraph G' = G'_u),
      orbitalMetropolisStep β E G G') (sum_orbitalMetropolisStep_fiber_perm β hE G'_u) G_u
@[simp] theorem sum_orbitalMetropolisStep_fiber_eq_orbitalUnlabeledStep {N : ℕ} (β : ℝ)
    (E : SimpleGraph (Fin N) → ℝ) (hE : ∀ π G, E (permSimpleGraph π G) = E G)
    (G : SimpleGraph (Fin N)) (G'_u : UnlabeledSimpleGraph N) :
    ∑ G' ∈ Finset.univ.filter (fun G' ↦ toUnlabeledSimpleGraph G' = G'_u),
      orbitalMetropolisStep β E G G' =
      orbitalUnlabeledStep β E hE (toUnlabeledSimpleGraph G) G'_u := by rfl
theorem orbitalUnlabeledStep_def {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G_u G'_u : UnlabeledSimpleGraph N) :
    orbitalUnlabeledStep β E hE G_u G'_u =
      ∑ G' ∈ Finset.univ.filter (fun G' ↦ toUnlabeledSimpleGraph G' = G'_u),
        orbitalMetropolisStep β E G_u.out G' := by
  conv_lhs => rw [← toUnlabeledSimpleGraph_out G_u]
  rfl
theorem orbitalUnlabeledStep_nonneg {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G_u G'_u : UnlabeledSimpleGraph N) :
    0 ≤ orbitalUnlabeledStep β E hE G_u G'_u := by
  rw [orbitalUnlabeledStep_def]
  exact Finset.sum_nonneg fun G' _ ↦ orbitalMetropolisStep_nonneg hN β E G_u.out G'
@[simp] theorem sum_orbitalUnlabeledStep {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G_u : UnlabeledSimpleGraph N) :
    ∑ G'_u : UnlabeledSimpleGraph N, orbitalUnlabeledStep β E hE G_u G'_u = 1 := by
  simp_rw [orbitalUnlabeledStep_def]
  rw [Finset.sum_fiberwise_of_maps_to (g := (toUnlabeledSimpleGraph (N := N)))
    (fun _ _ ↦ Finset.mem_univ _), sum_orbitalMetropolisStep]

/-- Exact detailed balance Eq. (800) on `UnlabeledSimpleGraph N` wrt `unlabeledBoltzmannProb`. -/
theorem orbitalUnlabeledStep_detailed_balance {N : ℕ} (β : ℝ) (E : SimpleGraph (Fin N) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) (G_u G'_u : UnlabeledSimpleGraph N) :
    unlabeledBoltzmannProb β (MulAction.orbitWeight E hE) G_u *
        orbitalUnlabeledStep β E hE G_u G'_u =
      unlabeledBoltzmannProb β (MulAction.orbitWeight E hE) G'_u *
        orbitalUnlabeledStep β E hE G'_u G_u := by
  classical
  let F₁ := Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u)
  let F₂ := Finset.univ.filter (fun G' ↦ toUnlabeledSimpleGraph G' = G'_u)
  rw [← sum_orbitalLabeledProb_fiber β E hE G_u, ← sum_orbitalLabeledProb_fiber β E hE G'_u,
    Finset.sum_mul, Finset.sum_mul]
  have hlhs : ∀ G ∈ F₁, orbitalLabeledProb β E hE G * orbitalUnlabeledStep β E hE G_u G'_u =
      ∑ G' ∈ F₂, orbitalLabeledProb β E hE G * orbitalMetropolisStep β E G G' := fun G hG ↦ by
    rw [← (Finset.mem_filter.mp hG).2, ← sum_orbitalMetropolisStep_fiber_eq_orbitalUnlabeledStep,
      Finset.mul_sum]
  have hrhs : ∀ G' ∈ F₂, orbitalLabeledProb β E hE G' * orbitalUnlabeledStep β E hE G'_u G_u =
      ∑ G ∈ F₁, orbitalLabeledProb β E hE G' * orbitalMetropolisStep β E G' G := fun G' hG' ↦ by
    rw [← (Finset.mem_filter.mp hG').2, ← sum_orbitalMetropolisStep_fiber_eq_orbitalUnlabeledStep,
      Finset.mul_sum]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs, Finset.sum_comm]
  exact Finset.sum_congr rfl fun G' _ ↦ Finset.sum_congr rfl fun G _ ↦
    orbitalMetropolisStep_detailed_balance β E hE G G'

/-! ### 5. Concrete `N = 3, β = 0` Errata Counterexamples (Line 803 and Eq. 805) -/

private theorem aut_simpleGraph_three (G : SimpleGraph (Fin 3)) :
    (G = ⊥ ∨ G = ⊤ → Nat.card (simpleGraphAutSubgroup G) = 6) ∧
      (¬(G = ⊥ ∨ G = ⊤) → Nat.card (simpleGraphAutSubgroup G) = 2) := by
  classical
  have hc3 : Fintype.card (UndirEdge 3) = 3 := by rw [card_undirEdge]; decide
  have haut_bot : Nat.card (simpleGraphAutSubgroup (⊥ : SimpleGraph (Fin 3))) = 6 := by
    rw [show simpleGraphAutSubgroup (⊥ : SimpleGraph (Fin 3)) = ⊤ by
      ext π; simp [mem_simpleGraphAutSubgroup, permSimpleGraph_bot],
      Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have h1edge : ∀ H : SimpleGraph (Fin 3), (simpleGraphUndirEdges H).card = 1 →
      Nat.card (simpleGraphAutSubgroup H) = 2 := fun H h1 ↦ by
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hHe : H = flipEdge ⊥ e := by
      ext u v; by_cases huv : u = v
      · subst huv; simp
      · simpa [Subtype.ext_iff, mem_simpleGraphUndirEdges] using
          Finset.ext_iff.mp he ⟨s(u, v), by simp [huv]⟩
    have horb := card_graphLabelings_mul_aut H; dsimp only at horb
    rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _), hHe, graphLabelings_flipEdge_bot e,
      Finset.card_image_of_injective _ (flipEdge_injective ⊥), Finset.card_univ, hc3] at horb
    have : Nat.factorial 3 = 6 := by decide
    rw [← hHe] at horb; omega
  refine ⟨fun hbt ↦ ?_, fun hnbt ↦ ?_⟩
  · rcases hbt with rfl | rfl
    · exact haut_bot
    · rw [show (⊤ : SimpleGraph (Fin 3)) = ⊥ᶜ from compl_bot.symm, simpleGraphAutSubgroup_compl]
      exact haut_bot
  · push Not at hnbt
    have h0 : (simpleGraphUndirEdges G).card ≠ 0 := fun h ↦ hnbt.1 (by
      ext u v; by_cases huv : u = v
      · subst huv; simp
      · simpa [mem_simpleGraphUndirEdges] using
          Finset.ext_iff.mp (Finset.card_eq_zero.mp h) ⟨s(u, v), by simp [huv]⟩)
    have h3 : (simpleGraphUndirEdges G).card < 3 := lt_of_le_of_ne
      ((Finset.card_le_univ _).trans hc3.le) fun h ↦ hnbt.2 (by
        ext u v; by_cases huv : u = v
        · subst huv; simp
        · simpa [mem_simpleGraphUndirEdges, huv] using Finset.ext_iff.mp
            (Finset.eq_univ_of_card _ (h.trans hc3.symm)) ⟨s(u, v), by simp [huv]⟩)
    obtain hc1 | hc2 : (simpleGraphUndirEdges G).card = 1 ∨
        (simpleGraphUndirEdges G).card = 2 := by omega
    · exact h1edge G hc1
    · rw [← simpleGraphAutSubgroup_compl]; refine h1edge Gᶜ ?_
      rw [show simpleGraphUndirEdges Gᶜ = (simpleGraphUndirEdges G)ᶜ by
        ext ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
          simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
          simp [SimpleGraph.compl_adj, hs], Finset.card_compl, hc3, hc2]

/-- Concrete `N = 3, β = 0` counterexample to line 803 and Eqs. (801)–(809):
1. `(1 / Z^l_3) (|Γ(G)| / 3!) e^{-0 E(G)}` sums to `1 / 2` over `SimpleGraph (Fin 3)` and `1 / 3`
   over `UnlabeledSimpleGraph 3` (not `1`).
2. Between `[⊥]` (`0` edges) and `[flipEdge ⊥ e01]` (`1` edge), any nonzero constant proposal `c`
   with `orbitalMetropolisAccept` violates `p_u([⊥]) P([⊥] → [G₁]) = p_u([G₁]) P([G₁] → [⊥])`. -/
theorem orbitalMetropolis_line803_eq805_counterexample (E : SimpleGraph (Fin 3) → ℝ)
    (hE : ∀ π G, E (permSimpleGraph π G) = E G) :
    (∑ G : SimpleGraph (Fin 3), (1 / labeledPartitionFn 0 E) *
      ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (Nat.factorial 3 : ℝ)) *
      Real.exp (-0 * E G)) = 1 / 2 ∧
    (∑ G_u : UnlabeledSimpleGraph 3, (1 / labeledPartitionFn 0 E) *
      ((Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ) / (Nat.factorial 3 : ℝ)) *
      Real.exp (-0 * MulAction.orbitWeight E hE G_u)) = 1 / 3 ∧
    ∀ {c : ℝ}, c ≠ 0 →
      let G₀ : SimpleGraph (Fin 3) := ⊥
      let G₁ : SimpleGraph (Fin 3) := flipEdge ⊥ ⟨s(0, 1), by decide⟩
      Nat.card G₀.edgeSet = 0 ∧ Nat.card G₁.edgeSet = 1 ∧
      unlabeledBoltzmannProb 0 (MulAction.orbitWeight E hE) (toUnlabeledSimpleGraph G₀) *
          (c * orbitalMetropolisAccept 0 E G₀ G₁) ≠
        unlabeledBoltzmannProb 0 (MulAction.orbitWeight E hE) (toUnlabeledSimpleGraph G₁) *
          (c * orbitalMetropolisAccept 0 E G₁ G₀) := by
  classical
  let S : Finset (SimpleGraph (Fin 3)) := Finset.univ.filter fun G ↦ G = ⊥ ∨ G = ⊤
  have hbt : S.card = 2 := by
    have hne : (⊥ : SimpleGraph (Fin 3)) ≠ ⊤ := fun h ↦ by
      have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj h) 0) 1; simp at hadj
    rw [show S = {⊥, ⊤} by ext G; simp [S], Finset.card_pair hne]
  have hnbt : Sᶜ.card = 6 := by rw [Finset.card_compl, card_simpleGraph, hbt]; norm_num
  have hZl : labeledPartitionFn 0 E = 8 := by simp [labeledPartitionFn, card_simpleGraph]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hS : ∀ {f : SimpleGraph (Fin 3) → ℝ} (c₁ c₂ : ℝ),
      (∀ G ∈ S, f G = c₁) → (∀ G ∈ Sᶜ, f G = c₂) → ∑ G, f G = 2 * c₁ + 6 * c₂ :=
    fun {f} c₁ c₂ h₁ h₂ ↦ by
      rw [← Finset.sum_add_sum_compl S, Finset.sum_congr (rfl : S = S) h₁,
        Finset.sum_congr (rfl : Sᶜ = Sᶜ) h₂, Finset.sum_const, Finset.sum_const, hbt, hnbt]
      norm_num
  have hnot : ∀ {G : SimpleGraph (Fin 3)}, G ∈ Sᶜ → ¬(G = ⊥ ∨ G = ⊤) := fun hG h ↦
    (Finset.mem_compl.mp hG) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hZu : unlabeledPartitionFn 0 (MulAction.orbitWeight E hE) = 4 := by
    rw [unlabeledPartitionFn_orbitWeight 0 E hE]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, hfac, ← Finset.sum_div]
    rw [hS 6 2
      (fun G hG ↦ by rw [(aut_simpleGraph_three G).1 (Finset.mem_filter.mp hG).2]; norm_num)
      (fun G hG ↦ by rw [(aut_simpleGraph_three G).2 (hnot hG)]; norm_num)]; norm_num
  have hsum16 : (∑ G_u : UnlabeledSimpleGraph 3,
      (Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ)) = 16 := by
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (SimpleGraph (Fin 3))))
      (t := (Finset.univ : Finset (UnlabeledSimpleGraph 3))) (g := toUnlabeledSimpleGraph)
      (f := fun G : SimpleGraph (Fin 3) ↦
        ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / 6) *
          (Nat.card (simpleGraphAutSubgroup G) : ℝ)) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hinner : ∀ G_u : UnlabeledSimpleGraph 3,
        (∑ G ∈ Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u),
          ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / 6) *
            (Nat.card (simpleGraphAutSubgroup G) : ℝ)) =
          (Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ) := fun G_u ↦ by
      rw [Finset.sum_congr rfl (g := fun G ↦
          ((Nat.card (simpleGraphAutSubgroup G) : ℝ) / (Nat.factorial 3 : ℝ)) *
            (Nat.card (simpleGraphAutSubgroup G_u.out) : ℝ)) (fun G hG ↦ by
          obtain ⟨π, hπ⟩ := toUnlabeledSimpleGraph_eq_iff.mp
            ((Finset.mem_filter.mp hG).2.trans (toUnlabeledSimpleGraph_out G_u).symm)
          rw [← hπ, natCard_simpleGraphAutSubgroup_permSimpleGraph, hfac]),
        ← Finset.sum_mul, sum_fiber_aut_div_factorial, one_mul]
    simp_rw [hinner] at hfib; rw [← hfib]
    rw [hS 6 (2 / 3)
      (fun G hG ↦ by rw [(aut_simpleGraph_three G).1 (Finset.mem_filter.mp hG).2]; norm_num)
      (fun G hG ↦ by rw [(aut_simpleGraph_three G).2 (hnot hG)]; norm_num)]; norm_num
  refine ⟨?_, ?_, fun {c} hc ↦ ?_⟩
  · have horb := unlabeledPartitionFn_orbitWeight 0 E hE
    rw [hZu] at horb; simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← horb, hZl]; norm_num
  · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, hZl, hfac, ← Finset.mul_sum,
      ← Finset.sum_div, hsum16]; norm_num
  · dsimp only
    let G₁ : SimpleGraph (Fin 3) := flipEdge ⊥ ⟨s(0, 1), by decide⟩
    have hG1 : ¬(G₁ = ⊥ ∨ G₁ = ⊤) := by
      rintro (h | h)
      · exact flipEdge_ne_self ⊥ _ h
      · have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj h) 0) 2
        simp [G₁, show s((0 : Fin 3), 2) ≠ s(0, 1) by decide] at hadj
    refine ⟨by simp, by rw [show G₁.edgeSet = {s((0 : Fin 3), 1)} by
      ext s; induction s using Sym2.ind with | _ u v => simp [G₁], Nat.card_unique], ?_⟩
    unfold unlabeledBoltzmannProb orbitalMetropolisAccept
    rw [hZu, (aut_simpleGraph_three ⊥).1 (Or.inl rfl), (aut_simpleGraph_three G₁).2 hG1]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; norm_num; intro h; apply hc; linarith

end Papers.arxiv_2509_08296
