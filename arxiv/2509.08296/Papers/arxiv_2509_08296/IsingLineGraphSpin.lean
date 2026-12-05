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

public import Papers.arxiv_2509_08296.EnsembleAndMetropolis
public import Papers.arxiv_2509_08296.IsingHamiltonian

/-!
# Line Graph `L(K_N)` Spin Recasting, Magnetization, and Susceptibility

Formalizes the line-graph spin-model recasting, magnetization, susceptibility, and energy-relation
results of Section 4.2 (lines 931–1004) of Kassahun Betre and Nathan Lewis, *Dynamical Quantum
Multigraphs* (`arXiv:2509.08296v1`), under standard Lean axioms:

1. **Line graph `L(K_N)` regularity & indicator recastings**: `2 * (N - 2)`-regularity of
   `(⊤ : SimpleGraph (Fin N)).lineGraph`, scalar and operator line-graph indicator recastings
   Eqs. (934)–(935).
2. **Spin Hamiltonian on `L(K_N)` and Eq. (940)/(949) errata repair**: `edgeSpin`,
   `isingCouplingMatrix`, `isingExternalField` (`h = J ((N - 2) / 2) (E₁ - E₀)`), repaired spin
   Hamiltonian Eqs. (940)/(945)/(949), and `N = 3` counterexample to the printed `E₀ + 3 E₁` field.
3. **Edge magnetization, susceptibility, and `u`–`m` relation**: `edgeMagnetization`, range
   `[0, 1]`, `S_N`-invariance, `edgeMagnetizationSusceptibility` (`χ_m`) instantiated for labeled
   and unlabeled Boltzmann ensembles (line 971), and the degree-squared `u`–`m` identity
   (line 1002).

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 4.2 (lines 931–1004,
  Eqs. 934, 935, 940, 945, 949, Fig. 10).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators
attribute [scoped instance] simpleGraphMulAction

/-! ### 1. Regularity of `L(K_N)` and Line-Graph Indicator Recastings (Eqs. 934–935) -/

/-- Every vertex `e : UndirEdge N` of `L(K_N)` has degree `2 * (N - 2)` (line 931). -/
theorem degree_top_lineGraph {N : ℕ} (e : UndirEdge N)
    [Fintype (((⊤ : SimpleGraph (Fin N)).lineGraph).neighborSet e)] :
    ((⊤ : SimpleGraph (Fin N)).lineGraph).degree e = 2 * (N - 2) := by
  classical
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using hs
    let R : Finset (Fin N) := (Finset.univ.erase u).erase v
    have hR_card : R.card = N - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
    have hbij : Fintype.card (Bool × {x : Fin N // x ∈ R}) = Fintype.card {e' : UndirEdge N //
        e' ∈ ((⊤ : SimpleGraph (Fin N)).lineGraph).neighborFinset ⟨s(u, v), hs⟩} := by
      refine Fintype.card_of_bijective (f := fun ⟨b, ⟨x, hx⟩⟩ ↦ by
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        cases b with
        | false =>
          refine ⟨⟨s(u, x), by simp [hxu.symm]⟩, ?_⟩
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
          refine ⟨fun heq ↦ ?_, u, by simp, by simp⟩
          exact (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
            (fun h ↦ hxv h.2.symm) (fun h ↦ hxu h.1.symm)
        | true =>
          refine ⟨⟨s(v, x), by simp [hxv.symm]⟩, ?_⟩
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
          refine ⟨fun heq ↦ ?_, v, by simp, by simp⟩
          exact (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
            (fun h ↦ huv h.1) (fun h ↦ hxu h.1.symm)) ⟨?_, ?_⟩
      · rintro ⟨b₁, ⟨x₁, hx₁⟩⟩ ⟨b₂, ⟨x₂, hx₂⟩⟩ h
        have hx₂v : x₂ ≠ v := (Finset.mem_erase.mp hx₂).1
        have hx₂u : x₂ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₂).2).1
        have hs_eq := congrArg (fun z ↦ (z.1 : Sym2 (Fin N))) h
        cases b₁ <;> cases b₂
        · exact (Sym2.eq_iff.mp hs_eq).elim (fun ⟨_, h'⟩ ↦ by subst h'; rfl)
            (fun ⟨h', _⟩ ↦ (hx₂u h'.symm).elim)
        · exact ((Sym2.eq_iff.mp hs_eq).elim (fun h' ↦ huv h'.1) (fun h' ↦ hx₂u h'.1.symm)).elim
        · exact ((Sym2.eq_iff.mp hs_eq).elim (fun h' ↦ huv h'.1.symm)
            (fun h' ↦ hx₂v h'.1.symm)).elim
        · exact (Sym2.eq_iff.mp hs_eq).elim (fun ⟨_, h'⟩ ↦ by subst h'; rfl)
            (fun ⟨h', _⟩ ↦ (hx₂v h'.symm).elim)
      · rintro ⟨⟨s', hs'⟩, hmem⟩
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists] at hmem
        rcases hmem with ⟨hne, w, hw₁, hw₂⟩; induction s' using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa using hs'
          rcases Sym2.mem_iff.mp hw₁ with hwu | hwv
          · rw [hwu] at hw₂
            obtain ⟨x, heq_ux, hxu⟩ : ∃ x, s(u, x) = s(a, b) ∧ x ≠ u :=
              (Sym2.mem_iff.mp hw₂).elim (fun h ↦ ⟨b, h ▸ rfl, h ▸ hab.symm⟩)
                (fun h ↦ ⟨a, h ▸ Sym2.eq_swap, h ▸ hab⟩)
            have hxv : x ≠ v := fun h ↦ hne <| Subtype.ext <| by
              change s(u, v) = s(a, b); rw [← heq_ux, h]
            exact ⟨(false, ⟨x, Finset.mem_erase.mpr
              ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩),
              Subtype.ext (Subtype.ext heq_ux)⟩
          · rw [hwv] at hw₂
            obtain ⟨x, heq_vx, hxv⟩ : ∃ x, s(v, x) = s(a, b) ∧ x ≠ v :=
              (Sym2.mem_iff.mp hw₂).elim (fun h ↦ ⟨b, h ▸ rfl, h ▸ hab.symm⟩)
                (fun h ↦ ⟨a, h ▸ Sym2.eq_swap, h ▸ hab⟩)
            have hxu : x ≠ u := fun h ↦ hne <| Subtype.ext <| by
              change s(u, v) = s(a, b); rw [← heq_vx, h, Sym2.eq_swap]
            exact ⟨(true, ⟨x, Finset.mem_erase.mpr
              ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩),
              Subtype.ext (Subtype.ext heq_vx)⟩
    rw [← hbij, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hR_card]

/-- `L(K_N) = (⊤ : SimpleGraph (Fin N)).lineGraph` is `2 * (N - 2)`-regular (line 931). -/
theorem isRegularOfDegree_top_lineGraph (N : ℕ)
    [∀ e, Fintype (((⊤ : SimpleGraph (Fin N)).lineGraph).neighborSet e)] :
    ((⊤ : SimpleGraph (Fin N)).lineGraph).IsRegularOfDegree (2 * (N - 2)) :=
  fun e ↦ degree_top_lineGraph e

/-- Adjacency matrix `L` of `L(K_N) = (⊤ : SimpleGraph (Fin N)).lineGraph` (line 931). -/
noncomputable def lineAdjMatrix (N : ℕ) : Matrix (UndirEdge N) (UndirEdge N) ℝ := by
  classical
  exact ((⊤ : SimpleGraph (Fin N)).lineGraph).adjMatrix ℝ

/-- Explicit `SimpleGraph.adjMatrix` formula for `lineAdjMatrix`. -/
theorem lineAdjMatrix_def (N : ℕ)
    [DecidableRel ((⊤ : SimpleGraph (Fin N)).lineGraph).Adj] :
    lineAdjMatrix N = ((⊤ : SimpleGraph (Fin N)).lineGraph).adjMatrix ℝ := by
  classical
  ext e₁ e₂
  dsimp only [lineAdjMatrix]
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

/-- Classical edge indicator `I_e(G) ∈ {0, 1}` of `G` on `e : UndirEdge N`. -/
noncomputable def edgeIndVal {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) : ℝ := by
  classical
  exact if e.1 ∈ G.edgeSet then 1 else 0

/-- Explicit `if`-formula for `edgeIndVal`. -/
theorem edgeIndVal_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (e : UndirEdge N) : edgeIndVal G e = if e.1 ∈ G.edgeSet then 1 else 0 := by
  classical
  dsimp only [edgeIndVal]
  split_ifs <;> rfl

private theorem sum_edgeIndVal_eq_natCard_edgeSet {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∑ e : UndirEdge N, edgeIndVal G e = (Nat.card G.edgeSet : ℝ) := by
  classical
  simp only [edgeIndVal_def, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]; congr 1
  exact Fintype.card_of_bijective (f := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : G.edgeSet ↦ y.1) h)),
      fun ⟨s, hs⟩ ↦ ⟨⟨⟨s, by induction s using Sym2.ind with | _ u v => simp [G.ne_of_adj hs]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩⟩

private theorem sum_edgeIndVal_lineAdjMatrix_eq_two_mul_angleCount {N : ℕ}
    (H : SimpleGraph (Fin N)) :
    ∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
      edgeIndVal H e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal H e₂ = 2 * (angleCount H : ℝ) := by
  classical
  have hterm : ∀ e₁ e₂ : UndirEdge N,
      edgeIndVal H e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal H e₂ =
        if e₁.1 ∈ H.edgeSet ∧ e₂.1 ∈ H.edgeSet ∧
          ((⊤ : SimpleGraph (Fin N)).lineGraph).Adj e₁ e₂ then (1 : ℝ) else 0 := fun e₁ e₂ ↦ by
    rw [edgeIndVal_def, edgeIndVal_def, lineAdjMatrix_def, SimpleGraph.adjMatrix_apply]
    by_cases h1 : e₁.1 ∈ H.edgeSet <;> by_cases h2 : e₂.1 ∈ H.edgeSet <;>
      by_cases h3 : ((⊤ : SimpleGraph (Fin N)).lineGraph).Adj e₁ e₂ <;> simp [h1, h2, h3]
  simp_rw [hterm, ← Finset.sum_product']; rw [Finset.sum_boole]
  have htop_mem : ∀ {e : Sym2 (Fin N)}, e ∈ H.edgeSet →
      e ∈ (⊤ : SimpleGraph (Fin N)).edgeSet := by
    intro e he; induction e using Sym2.ind with | _ u v => simp [H.ne_of_adj he]
  have hcard : (Finset.univ.filter (fun p : UndirEdge N × UndirEdge N ↦
      p.1.1 ∈ H.edgeSet ∧ p.2.1 ∈ H.edgeSet ∧
        ((⊤ : SimpleGraph (Fin N)).lineGraph).Adj p.1 p.2)).card = 2 * angleCount H := by
    rw [← Fintype.card_coe, ← natCard_lineGraph_edgeSet_eq_angleCount H,
      Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      ← SimpleGraph.dart_card_eq_twice_card_edges]
    refine (Fintype.card_of_bijective (f := fun d : H.lineGraph.Dart ↦
      ⟨(⟨d.fst.1, htop_mem d.fst.2⟩, ⟨d.snd.1, htop_mem d.snd.2⟩), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases SimpleGraph.lineGraph_adj_iff_exists.mp d.adj with ⟨hne, v, hv₁, hv₂⟩
        refine ⟨d.fst.2, d.snd.2, SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, v, hv₁, hv₂⟩⟩
        exact fun h ↦ hne (Subtype.ext (congrArg (fun z : UndirEdge N ↦ z.1) h))⟩) ⟨?_, ?_⟩).symm
    · intro d₁ d₂ h
      have hp : ((⟨d₁.fst.1, htop_mem d₁.fst.2⟩ : UndirEdge N),
          (⟨d₁.snd.1, htop_mem d₁.snd.2⟩ : UndirEdge N)) =
          (⟨d₂.fst.1, htop_mem d₂.fst.2⟩, ⟨d₂.snd.1, htop_mem d₂.snd.2⟩) := congrArg Subtype.val h
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact SimpleGraph.Dart.ext _ _
        (Prod.ext (Subtype.ext (congrArg (fun z : UndirEdge N ↦ z.1) h1))
          (Subtype.ext (congrArg (fun z : UndirEdge N ↦ z.1) h2)))
    · rintro ⟨⟨e₁, e₂⟩, hp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases SimpleGraph.lineGraph_adj_iff_exists.mp hp.2.2 with ⟨hne, v, hv₁, hv₂⟩
      refine ⟨⟨(⟨e₁.1, hp.1⟩, ⟨e₂.1, hp.2.1⟩), SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ hne (Subtype.ext (congrArg (fun z : H.edgeSet ↦ z.1) h)), v, hv₁, hv₂⟩⟩, ?_⟩
      ext <;> rfl
  exact_mod_cast hcard

/-- Line-graph indicator recasting of `isingGraphEnergy` in terms of `G` and `Gᶜ` (Eq. 934). -/
theorem isingGraphEnergy_eq_lineGraph_indicator {N : ℕ} (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G =
      (J / 2) * (E₀ * (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          edgeIndVal G e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal G e₂) +
        E₁ * (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          edgeIndVal Gᶜ e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal Gᶜ e₂)) := by
  rw [sum_edgeIndVal_lineAdjMatrix_eq_two_mul_angleCount G,
    sum_edgeIndVal_lineAdjMatrix_eq_two_mul_angleCount Gᶜ, isingGraphEnergy_def]; ring

/-- Single-graph line-graph indicator recasting of `isingGraphEnergy` (Eq. 935). -/
theorem isingGraphEnergy_eq_lineGraph_indicator_single {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G =
      (J / 2) * (E₀ + E₁) * (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          edgeIndVal G e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal G e₂) -
        2 * J * E₁ * ((N : ℝ) - 2) * (Nat.card G.edgeSet : ℝ) +
        J * (N : ℝ) * ((N - 1).choose 2 : ℝ) * E₁ := by
  rw [sum_edgeIndVal_lineAdjMatrix_eq_two_mul_angleCount G, isingGraphEnergy_recast_first hN]; ring

private theorem lineAdj_edgeIndicator_ket {N D : ℕ} (k : Fin D)
    (c : UndirMultigraphConfig N D) (e₁ e₂ : UndirEdge N) :
    ((lineAdjMatrix N e₁ e₂ : ℂ) • (edgeIndicator k e₁ * edgeIndicator k e₂)) (undirKet c) =
      ((edgeIndVal (simpleGraphOfPart c k) e₁ * lineAdjMatrix N e₁ e₂ *
        edgeIndVal (simpleGraphOfPart c k) e₂ : ℝ) : ℂ) • undirKet c := by
  classical
  rw [LinearMap.smul_apply, mul_apply_eq_comp]
  simp only [edgeIndicator_undirKet, edgeIndVal_def, mem_edgeSet_simpleGraphOfPart]
  by_cases h2 : c e₂ = k <;> by_cases h1 : c e₁ = k <;> simp [h1, h2]

/-- Operator form of Eq. (934) on `UndirQuantumSpace N 2`. -/
theorem isingMultigraphHam_two_eq_lineGraph_indicator {N : ℕ} (J E₀ E₁ : ℝ) :
    (J : ℂ) • isingMultigraphHam ![E₀, E₁] =
      ((J / 2 : ℝ) : ℂ) •
        ((E₀ : ℂ) • (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
            (lineAdjMatrix N e₁ e₂ : ℂ) •
              (edgeIndicator (0 : Fin 2) e₁ * edgeIndicator (0 : Fin 2) e₂)) +
          (E₁ : ℂ) • (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
            (lineAdjMatrix N e₁ e₂ : ℂ) •
              (edgeIndicator (1 : Fin 2) e₁ * edgeIndicator (1 : Fin 2) e₂))) := by
  refine undirQuantumSpace_ext_ket _ _ fun c ↦ ?_
  let G : SimpleGraph (Fin N) := (simpleGraphEquivConfig N).symm c
  have hc : c = simpleGraphEquivConfig N G := ((simpleGraphEquivConfig N).apply_symm_apply c).symm
  rw [hc, isingMultigraphHam_simpleGraphEquivConfig, isingGraphEnergy_eq_lineGraph_indicator]
  have hsum0 : (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
      ((lineAdjMatrix N e₁ e₂ : ℂ) •
        (edgeIndicator (0 : Fin 2) e₁ * edgeIndicator (0 : Fin 2) e₂)))
      (undirKet (simpleGraphEquivConfig N G)) =
      ((∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
        edgeIndVal G e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal G e₂ : ℝ) : ℂ) •
        undirKet (simpleGraphEquivConfig N G) := by
    simp only [LinearMap.sum_apply, lineAdj_edgeIndicator_ket,
      simpleGraphOfPart_simpleGraphEquivConfig_zero, ← Finset.sum_smul]
    push_cast; rfl
  have hsum1 : (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
      ((lineAdjMatrix N e₁ e₂ : ℂ) •
        (edgeIndicator (1 : Fin 2) e₁ * edgeIndicator (1 : Fin 2) e₂)))
      (undirKet (simpleGraphEquivConfig N G)) =
      ((∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
        edgeIndVal Gᶜ e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal Gᶜ e₂ : ℝ) : ℂ) •
        undirKet (simpleGraphEquivConfig N G) := by
    simp only [LinearMap.sum_apply, lineAdj_edgeIndicator_ket,
      simpleGraphOfPart_simpleGraphEquivConfig_one, ← Finset.sum_smul]
    push_cast; rfl
  simp only [LinearMap.smul_apply, LinearMap.add_apply, hsum0, hsum1, smul_smul, ← add_smul]
  congr 1; push_cast; ring

/-- Operator form of Eq. (935) on `UndirQuantumSpace N 2`. -/
theorem isingMultigraphHam_two_eq_lineGraph_indicator_single {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ) :
    (J : ℂ) • isingMultigraphHam ![E₀, E₁] =
      (((J / 2) * (E₀ + E₁) : ℝ) : ℂ) •
        (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          (lineAdjMatrix N e₁ e₂ : ℂ) •
            (edgeIndicator (0 : Fin 2) e₁ * edgeIndicator (0 : Fin 2) e₂)) -
        ((2 * J * E₁ * ((N : ℝ) - 2) : ℝ) : ℂ) • edgeNumberOp (0 : Fin 2) +
        ((J * (N : ℝ) * ((N - 1).choose 2 : ℝ) * E₁ : ℝ) : ℂ) •
          (1 : Module.End ℂ (UndirQuantumSpace N 2)) := by
  refine undirQuantumSpace_ext_ket _ _ fun c ↦ ?_
  let G : SimpleGraph (Fin N) := (simpleGraphEquivConfig N).symm c
  have hc : c = simpleGraphEquivConfig N G := ((simpleGraphEquivConfig N).apply_symm_apply c).symm
  rw [hc, isingMultigraphHam_simpleGraphEquivConfig,
    isingGraphEnergy_eq_lineGraph_indicator_single hN]
  have hnum0 : (((occupationSets (simpleGraphEquivConfig N G)).part 0).card : ℝ) =
      (Nat.card G.edgeSet : ℝ) := by
    classical
    rw [← sum_edgeIndVal_eq_natCard_edgeSet]
    simp_rw [edgeIndVal_def]
    have hfilt : (occupationSets (simpleGraphEquivConfig N G)).part 0 =
        Finset.univ.filter (fun e : UndirEdge N ↦ e.1 ∈ G.edgeSet) := by ext e; simp
    rw [hfilt]; simp only [Finset.sum_boole]
  have hnum0C : (((occupationSets (simpleGraphEquivConfig N G)).part 0).card : ℂ) =
      (Nat.card G.edgeSet : ℂ) := by exact_mod_cast hnum0
  have hsum0 : (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
      ((lineAdjMatrix N e₁ e₂ : ℂ) •
        (edgeIndicator (0 : Fin 2) e₁ * edgeIndicator (0 : Fin 2) e₂)))
      (undirKet (simpleGraphEquivConfig N G)) =
      ((∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
        edgeIndVal G e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal G e₂ : ℝ) : ℂ) •
        undirKet (simpleGraphEquivConfig N G) := by
    simp only [LinearMap.sum_apply, lineAdj_edgeIndicator_ket,
      simpleGraphOfPart_simpleGraphEquivConfig_zero, ← Finset.sum_smul]
    push_cast; rfl
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hsum0,
    edgeNumberOp_undirKet, hnum0C, one_apply_eq_self, smul_smul, ← sub_smul, ← add_smul]
  congr 1; push_cast; ring

/-! ### 2. Repaired Spin-Hamiltonian on `L(K_N)` and Errata Counterexample (Eqs. 940–949) -/

/-- Ising spin variable `S_e = 2 I⁰_e - 1 ∈ {-1, +1}` on `L(K_N)` (line 937). -/
noncomputable def edgeSpin {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) : ℝ := by
  classical
  exact if e.1 ∈ G.edgeSet then 1 else -1

/-- Explicit `if`-formula for `edgeSpin`. -/
theorem edgeSpin_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (e : UndirEdge N) : edgeSpin G e = if e.1 ∈ G.edgeSet then 1 else -1 := by
  classical
  dsimp only [edgeSpin]
  split_ifs <;> rfl

/-- Affine relation `S_e = 2 I⁰_e - 1` between spin and indicator variables (line 937). -/
theorem edgeSpin_eq_two_mul_edgeIndVal_sub_one {N : ℕ} (G : SimpleGraph (Fin N))
    (e : UndirEdge N) : edgeSpin G e = 2 * edgeIndVal G e - 1 := by
  classical rw [edgeSpin_def, edgeIndVal_def]; split_ifs <;> norm_num

/-- Every edge spin satisfies `(edgeSpin G e) ^ 2 = 1`. -/
@[simp]
theorem edgeSpin_sq {N : ℕ} (G : SimpleGraph (Fin N)) (e : UndirEdge N) :
    edgeSpin G e ^ 2 = 1 := by
  classical rw [edgeSpin_def]; split_ifs <;> norm_num

/-- Line-graph spin coupling matrix `J_{e₁, e₂} = (J / 8) (E₀ + E₁) L_{e₁, e₂}` (Eq. 949). -/
noncomputable def isingCouplingMatrix (N : ℕ) (J E₀ E₁ : ℝ) :
    Matrix (UndirEdge N) (UndirEdge N) ℝ := ((J / 8) * (E₀ + E₁)) • lineAdjMatrix N

/-- Explicit scalar-multiple formula for `isingCouplingMatrix`. -/
theorem isingCouplingMatrix_def (N : ℕ) (J E₀ E₁ : ℝ) :
    isingCouplingMatrix N J E₀ E₁ = ((J / 8) * (E₀ + E₁)) • lineAdjMatrix N := by rfl

/-- Repaired external magnetic field `h = J ((N - 2) / 2) (E₁ - E₀)` (repairing Eqs. 940 & 949). -/
noncomputable def isingExternalField (N : ℕ) (J E₀ E₁ : ℝ) : ℝ :=
  J * (((N : ℝ) - 2) / 2) * (E₁ - E₀)

/-- Explicit formula for `isingExternalField`. -/
theorem isingExternalField_def (N : ℕ) (J E₀ E₁ : ℝ) :
    isingExternalField N J E₀ E₁ = J * (((N : ℝ) - 2) / 2) * (E₁ - E₀) := by rfl

private theorem sum_lineAdjMatrix_row {N : ℕ} (hN : 2 ≤ N) (e₁ : UndirEdge N) :
    ∑ e₂ : UndirEdge N, lineAdjMatrix N e₁ e₂ = 2 * ((N : ℝ) - 2) := by
  classical
  simp only [lineAdjMatrix_def, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
  have hnb : (Finset.univ.filter (fun e₂ : UndirEdge N ↦
      ((⊤ : SimpleGraph (Fin N)).lineGraph).Adj e₁ e₂)) =
      ((⊤ : SimpleGraph (Fin N)).lineGraph).neighborFinset e₁ := by
    ext e₂; simp [SimpleGraph.mem_neighborFinset]
  rw [hnb, SimpleGraph.card_neighborFinset_eq_degree, degree_top_lineGraph, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub hN]; push_cast; rfl

/-- Exact repaired spin-Hamiltonian identity on `L(K_N)` (repairing Eqs. 940 & 949). -/
theorem isingGraphEnergy_eq_spin_hamiltonian {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G =
      (J / 8) * (E₀ + E₁) * (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          edgeSpin G e₁ * lineAdjMatrix N e₁ e₂ * edgeSpin G e₂) -
        (J * (((N : ℝ) - 2) / 2) * (E₁ - E₀)) * (∑ e : UndirEdge N, edgeSpin G e) +
        (J / 4) * (E₀ + E₁) * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
  have hind : ∀ e : UndirEdge N, edgeIndVal G e = (edgeSpin G e + 1) / 2 := fun e ↦ by
    have := edgeSpin_eq_two_mul_edgeIndVal_sub_one G e; linarith
  have hsymm : ∀ e₁ e₂ : UndirEdge N, lineAdjMatrix N e₁ e₂ = lineAdjMatrix N e₂ e₁ :=
    fun e₁ e₂ ↦ by classical simp [lineAdjMatrix_def, SimpleGraph.adj_comm]
  have hcol : ∀ e₂ : UndirEdge N, ∑ e₁ : UndirEdge N, lineAdjMatrix N e₁ e₂ = 2 * ((N : ℝ) - 2) :=
    fun e₂ ↦ by simp_rw [hsymm _ e₂]; exact sum_lineAdjMatrix_row hN e₂
  have htot : ∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N, lineAdjMatrix N e₁ e₂ =
      2 * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    have htop := sum_edgeIndVal_lineAdjMatrix_eq_two_mul_angleCount (⊤ : SimpleGraph (Fin N))
    have hind_top : ∀ e : UndirEdge N, edgeIndVal (⊤ : SimpleGraph (Fin N)) e = 1 := fun e ↦ by
      classical simp only [edgeIndVal_def, eq_true e.2, ↓reduceIte]
    simp only [hind_top, one_mul, mul_one, angleCount_top, Nat.cast_mul] at htop; linarith
  have hs1 : ∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N, edgeSpin G e₁ * lineAdjMatrix N e₁ e₂ =
      2 * ((N : ℝ) - 2) * ∑ e : UndirEdge N, edgeSpin G e := by
    have hinner : ∀ e₁ : UndirEdge N,
        ∑ e₂ : UndirEdge N, edgeSpin G e₁ * lineAdjMatrix N e₁ e₂ =
          edgeSpin G e₁ * (2 * ((N : ℝ) - 2)) := fun e₁ ↦ by
      rw [← Finset.mul_sum, sum_lineAdjMatrix_row hN]
    simp_rw [hinner, ← Finset.sum_mul]; ring
  have hs2 : ∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N, lineAdjMatrix N e₁ e₂ * edgeSpin G e₂ =
      2 * ((N : ℝ) - 2) * ∑ e : UndirEdge N, edgeSpin G e := by
    rw [Finset.sum_comm]
    have hinner : ∀ e₂ : UndirEdge N,
        ∑ e₁ : UndirEdge N, lineAdjMatrix N e₁ e₂ * edgeSpin G e₂ =
          (2 * ((N : ℝ) - 2)) * edgeSpin G e₂ := fun e₂ ↦ by rw [← Finset.sum_mul, hcol]
    simp_rw [hinner, ← Finset.mul_sum]
  have hquad : ∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
        edgeIndVal G e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal G e₂ =
      (1 / 4 : ℝ) * (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          edgeSpin G e₁ * lineAdjMatrix N e₁ e₂ * edgeSpin G e₂) +
        ((N : ℝ) - 2) * (∑ e : UndirEdge N, edgeSpin G e) +
        (1 / 2 : ℝ) * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    have hexp : ∀ e₁ e₂ : UndirEdge N,
        edgeIndVal G e₁ * lineAdjMatrix N e₁ e₂ * edgeIndVal G e₂ =
          ((edgeSpin G e₁ * lineAdjMatrix N e₁ e₂ * edgeSpin G e₂) +
            (edgeSpin G e₁ * lineAdjMatrix N e₁ e₂) +
            (lineAdjMatrix N e₁ e₂ * edgeSpin G e₂) +
            lineAdjMatrix N e₁ e₂) / 4 := fun e₁ e₂ ↦ by rw [hind e₁, hind e₂]; ring
    simp_rw [hexp, ← Finset.sum_div, Finset.sum_add_distrib]; rw [hs1, hs2, htot]; ring
  have hspin_sum : ∑ e : UndirEdge N, edgeSpin G e =
      2 * (Nat.card G.edgeSet : ℝ) - (N.choose 2 : ℝ) := by
    simp_rw [edgeSpin_eq_two_mul_edgeIndVal_sub_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_edgeIndVal_eq_natCard_edgeSet, Finset.sum_const, Finset.card_univ, card_undirEdge,
      nsmul_eq_mul, mul_one]
  have hchoose_rel : ((N : ℝ) - 2) * (N.choose 2 : ℝ) =
      (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    rw [nat_choose_two_cast N, nat_choose_two_cast (N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  rw [isingGraphEnergy_eq_lineGraph_indicator_single hN, hquad]
  have hn0_spin : ((N : ℝ) - 2) * (Nat.card G.edgeSet : ℝ) =
      (((N : ℝ) - 2) / 2) * (∑ e : UndirEdge N, edgeSpin G e) +
        (1 / 2 : ℝ) * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    linear_combination (((N : ℝ) - 2) / 2) * hspin_sum.symm + (1 / 2 : ℝ) * hchoose_rel
  linear_combination -2 * J * E₁ * hn0_spin

/-- Canonical Ising-model form `H = ∑_{i,j} S_i J_{ij} S_j - h ∑_j S_j + const` (Eqs. 945 & 949).
-/
theorem isingGraphEnergy_eq_coupling_sub_field {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G =
      (∑ e₁ : UndirEdge N, ∑ e₂ : UndirEdge N,
          edgeSpin G e₁ * isingCouplingMatrix N J E₀ E₁ e₁ e₂ * edgeSpin G e₂) -
        isingExternalField N J E₀ E₁ * (∑ e : UndirEdge N, edgeSpin G e) +
        (J / 4) * (E₀ + E₁) * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
  rw [isingGraphEnergy_eq_spin_hamiltonian hN]
  simp only [isingCouplingMatrix, isingExternalField, Matrix.smul_apply, smul_eq_mul]
  congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Counterexample on `N = 3`, `J = 1`, `E₀ = 1`, `E₁ = 1` disproving the printed external field
`h = J ((N - 2) / 2) (E₀ + 3 E₁)` in Eqs. (940) and (949) up to any constant shift `C : ℝ`. -/
theorem isingGraphEnergy_eq940_counterexample :
    ¬ ∃ C : ℝ, ∀ G : SimpleGraph (Fin 3),
      isingGraphEnergy 1 1 1 G =
        (1 / 8 : ℝ) * (1 + 1) * (∑ e₁ : UndirEdge 3, ∑ e₂ : UndirEdge 3,
            edgeSpin G e₁ * lineAdjMatrix 3 e₁ e₂ * edgeSpin G e₂) -
          (1 * (((3 : ℝ) - 2) / 2) * (1 + 3 * 1)) * (∑ e : UndirEdge 3, edgeSpin G e) + C := by
  rintro ⟨C, hC⟩
  have htop_eq := hC (⊤ : SimpleGraph (Fin 3)); have hbot_eq := hC (⊥ : SimpleGraph (Fin 3))
  have hrep_top := isingGraphEnergy_eq_spin_hamiltonian (by decide : 2 ≤ 3) 1 1 1 ⊤
  have hrep_bot := isingGraphEnergy_eq_spin_hamiltonian (by decide : 2 ≤ 3) 1 1 1 ⊥
  have hcard3 : (Finset.univ : Finset (UndirEdge 3)).card = 3 := by
    rw [Finset.card_univ, card_undirEdge]; decide
  have hspin_top : ∑ e : UndirEdge 3, edgeSpin (⊤ : SimpleGraph (Fin 3)) e = 3 := by
    have h1 : ∀ e : UndirEdge 3, edgeSpin (⊤ : SimpleGraph (Fin 3)) e = 1 := fun e ↦ by
      classical simp only [edgeSpin_def, eq_true e.2, ↓reduceIte]
    simp [h1, hcard3]
  have hspin_bot : ∑ e : UndirEdge 3, edgeSpin (⊥ : SimpleGraph (Fin 3)) e = -3 := by
    have h1 : ∀ e : UndirEdge 3, edgeSpin (⊥ : SimpleGraph (Fin 3)) e = -1 := fun e ↦ by
      have hnot : e.1 ∉ (⊥ : SimpleGraph (Fin 3)).edgeSet := by simp
      classical simp only [edgeSpin_def, eq_false hnot, ↓reduceIte]
    simp [h1, hcard3]
  rw [hspin_top] at htop_eq hrep_top; rw [hspin_bot] at hbot_eq hrep_bot; linarith

/-! ### 3. Edge Magnetization, Susceptibility, and Energy Relation (Lines 967, 971, 1002) -/

/-- Average edge magnetization `m = n₁ / C(N, 2)` of `G₁ = Gᶜ` (Section 4.2, line 967). -/
noncomputable def edgeMagnetization {N : ℕ} (G : SimpleGraph (Fin N)) : ℝ :=
  (Nat.card Gᶜ.edgeSet : ℝ) / (N.choose 2 : ℝ)

/-- Explicit ratio formula for `edgeMagnetization`. -/
theorem edgeMagnetization_def {N : ℕ} (G : SimpleGraph (Fin N)) :
    edgeMagnetization G = (Nat.card Gᶜ.edgeSet : ℝ) / (N.choose 2 : ℝ) := by rfl

/-- For `2 ≤ N`, `edgeMagnetization G ∈ [0, 1]` (Section 4.2, line 967). -/
theorem edgeMagnetization_mem_Icc {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N)) :
    0 ≤ edgeMagnetization G ∧ edgeMagnetization G ≤ 1 := by
  rw [edgeMagnetization_def]
  have hpos : (0 : ℝ) < (N.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hN)
  have hle_nat : Nat.card Gᶜ.edgeSet ≤ N.choose 2 := by
    have := natCard_edgeSet_add_compl G; omega
  have hle : (Nat.card Gᶜ.edgeSet : ℝ) ≤ (N.choose 2 : ℝ) := by exact_mod_cast hle_nat
  exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr hle⟩

/-- `edgeMagnetization` is invariant under vertex relabelings `Equiv.Perm (Fin N)`. -/
@[simp]
theorem edgeMagnetization_permSimpleGraph {N : ℕ} (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) :
    edgeMagnetization (permSimpleGraph π G) = edgeMagnetization G := by
  rw [edgeMagnetization_def, edgeMagnetization_def, ← permSimpleGraph_compl,
    natCard_edgeSet_permSimpleGraph]

/-- Susceptibility `χ_m = β C(N, 2) (⟨m²⟩ - ⟨m⟩²)` of `edgeMagnetization` wrt a labeled graph
weight `p : SimpleGraph (Fin N) → ℝ` (Section 4.2, line 971). -/
noncomputable def edgeMagnetizationSusceptibility {N : ℕ} (β : ℝ)
    (p : SimpleGraph (Fin N) → ℝ) : ℝ :=
  β * (N.choose 2 : ℝ) *
    ((∑ G : SimpleGraph (Fin N), p G * edgeMagnetization G ^ 2) -
      (∑ G : SimpleGraph (Fin N), p G * edgeMagnetization G) ^ 2)

/-- Explicit variance formula for `edgeMagnetizationSusceptibility`. -/
theorem edgeMagnetizationSusceptibility_def {N : ℕ} (β : ℝ) (p : SimpleGraph (Fin N) → ℝ) :
    edgeMagnetizationSusceptibility β p =
      β * (N.choose 2 : ℝ) *
        ((∑ G : SimpleGraph (Fin N), p G * edgeMagnetization G ^ 2) -
          (∑ G : SimpleGraph (Fin N), p G * edgeMagnetization G) ^ 2) := by rfl

/-- Susceptibility `χ_m = β C(N, 2) (⟨m²⟩ - ⟨m⟩²)` of `edgeMagnetization` wrt an unlabeled
graph weight `p_u : UnlabeledSimpleGraph N → ℝ` (Section 4.2, line 971). -/
noncomputable def unlabeledEdgeMagnetizationSusceptibility {N : ℕ} (β : ℝ)
    (p_u : UnlabeledSimpleGraph N → ℝ) : ℝ :=
  β * (N.choose 2 : ℝ) *
    ((∑ G_u : UnlabeledSimpleGraph N, p_u G_u * edgeMagnetization G_u.out ^ 2) -
      (∑ G_u : UnlabeledSimpleGraph N, p_u G_u * edgeMagnetization G_u.out) ^ 2)

/-- Explicit variance formula for `unlabeledEdgeMagnetizationSusceptibility`. -/
theorem unlabeledEdgeMagnetizationSusceptibility_def {N : ℕ} (β : ℝ)
    (p_u : UnlabeledSimpleGraph N → ℝ) :
    unlabeledEdgeMagnetizationSusceptibility β p_u =
      β * (N.choose 2 : ℝ) *
        ((∑ G_u : UnlabeledSimpleGraph N, p_u G_u * edgeMagnetization G_u.out ^ 2) -
          (∑ G_u : UnlabeledSimpleGraph N, p_u G_u * edgeMagnetization G_u.out) ^ 2) := by rfl

private theorem variance_eq_sum_sq {α : Type*} [Fintype α] (p f : α → ℝ) (hp_sum : ∑ x, p x = 1) :
    (∑ x, p x * f x ^ 2) - (∑ x, p x * f x) ^ 2 =
      ∑ x, p x * (f x - ∑ y, p y * f y) ^ 2 := by
  set μ := ∑ y, p y * f y
  have hexp : ∀ x, p x * (f x - μ) ^ 2 = p x * f x ^ 2 - 2 * μ * (p x * f x) + μ ^ 2 * p x :=
    fun x ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hp_sum]; dsimp only [μ]; ring

/-- Nonnegativity `0 ≤ χ_m` of `edgeMagnetizationSusceptibility` for any probability weight `p`
and inverse temperature `0 ≤ β`. -/
theorem edgeMagnetizationSusceptibility_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {p : SimpleGraph (Fin N) → ℝ} (hp0 : ∀ G, 0 ≤ p G) (hp1 : ∑ G, p G = 1) :
    0 ≤ edgeMagnetizationSusceptibility β p := by
  rw [edgeMagnetizationSusceptibility_def, variance_eq_sum_sq p edgeMagnetization hp1]
  exact mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun G _ ↦ mul_nonneg (hp0 G) (sq_nonneg _))

/-- Nonnegativity `0 ≤ χ_m` of `unlabeledEdgeMagnetizationSusceptibility` for any probability
weight `p_u` and inverse temperature `0 ≤ β`. -/
theorem unlabeledEdgeMagnetizationSusceptibility_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {p_u : UnlabeledSimpleGraph N → ℝ} (hp0 : ∀ G_u, 0 ≤ p_u G_u) (hp1 : ∑ G_u, p_u G_u = 1) :
    0 ≤ unlabeledEdgeMagnetizationSusceptibility β p_u := by
  rw [unlabeledEdgeMagnetizationSusceptibility_def,
    variance_eq_sum_sq p_u (fun G_u ↦ edgeMagnetization G_u.out) hp1]
  exact mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun G_u _ ↦ mul_nonneg (hp0 G_u) (sq_nonneg _))

/-- Labeled Ising canonical ensemble susceptibility `χ_m ≥ 0` for `0 ≤ β` (line 971). -/
theorem edgeMagnetizationSusceptibility_labeledBoltzmannProb_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (J E₀ E₁ : ℝ) :
    0 ≤ edgeMagnetizationSusceptibility (N := N) β
      (labeledBoltzmannProb β (isingGraphEnergy J E₀ E₁)) :=
  edgeMagnetizationSusceptibility_nonneg hβ
    (fun G ↦ (labeledBoltzmannProb_pos β (isingGraphEnergy J E₀ E₁) G).le)
    (sum_labeledBoltzmannProb β (isingGraphEnergy J E₀ E₁))

/-- Unlabeled Ising canonical susceptibility equals the orbital-labeled susceptibility
(line 971). -/
theorem unlabeledEdgeMagnetizationSusceptibility_unlabeledBoltzmannProb_eq_orbital (N : ℕ)
    (β J E₀ E₁ : ℝ) :
    unlabeledEdgeMagnetizationSusceptibility (N := N) β
        (unlabeledBoltzmannProb β
          (MulAction.orbitWeight (isingGraphEnergy J E₀ E₁)
            (isingGraphEnergy_permSimpleGraph J E₀ E₁))) =
      edgeMagnetizationSusceptibility (N := N) β
        (orbitalLabeledProb β (isingGraphEnergy J E₀ E₁)
          (isingGraphEnergy_permSimpleGraph J E₀ E₁)) := by
  classical
  let E := isingGraphEnergy (N := N) J E₀ E₁
  let hE := isingGraphEnergy_permSimpleGraph (N := N) J E₀ E₁
  have hm1 : ∑ G_u : UnlabeledSimpleGraph N,
        unlabeledBoltzmannProb β (MulAction.orbitWeight E hE) G_u * edgeMagnetization G_u.out =
      ∑ G : SimpleGraph (Fin N), orbitalLabeledProb β E hE G * edgeMagnetization G := by
    rw [(Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (SimpleGraph (Fin N))))
      (t := (Finset.univ : Finset (UnlabeledSimpleGraph N))) (g := toUnlabeledSimpleGraph)
      (f := fun G ↦ orbitalLabeledProb β E hE G * edgeMagnetization G)
      (fun _ _ ↦ Finset.mem_univ _)).symm]
    refine Finset.sum_congr rfl fun G_u _ ↦ ?_
    have hconst : ∀ G ∈ Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u),
        orbitalLabeledProb β E hE G * edgeMagnetization G =
          orbitalLabeledProb β E hE G * edgeMagnetization G_u.out := fun G hG ↦ by
      rcases toUnlabeledSimpleGraph_eq_iff.mp
        ((Finset.mem_filter.mp hG).2.trans (toUnlabeledSimpleGraph_out G_u).symm) with ⟨π, hπ⟩
      rw [← hπ, edgeMagnetization_permSimpleGraph]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sum_orbitalLabeledProb_fiber]
  have hm2 : ∑ G_u : UnlabeledSimpleGraph N,
        unlabeledBoltzmannProb β (MulAction.orbitWeight E hE) G_u *
          edgeMagnetization G_u.out ^ 2 =
      ∑ G : SimpleGraph (Fin N), orbitalLabeledProb β E hE G * edgeMagnetization G ^ 2 := by
    rw [(Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (SimpleGraph (Fin N))))
      (t := (Finset.univ : Finset (UnlabeledSimpleGraph N))) (g := toUnlabeledSimpleGraph)
      (f := fun G ↦ orbitalLabeledProb β E hE G * edgeMagnetization G ^ 2)
      (fun _ _ ↦ Finset.mem_univ _)).symm]
    refine Finset.sum_congr rfl fun G_u _ ↦ ?_
    have hconst : ∀ G ∈ Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u),
        orbitalLabeledProb β E hE G * edgeMagnetization G ^ 2 =
          orbitalLabeledProb β E hE G * edgeMagnetization G_u.out ^ 2 := fun G hG ↦ by
      rcases toUnlabeledSimpleGraph_eq_iff.mp
        ((Finset.mem_filter.mp hG).2.trans (toUnlabeledSimpleGraph_out G_u).symm) with ⟨π, hπ⟩
      rw [← hπ, edgeMagnetization_permSimpleGraph]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sum_orbitalLabeledProb_fiber]
  rw [unlabeledEdgeMagnetizationSusceptibility_def, edgeMagnetizationSusceptibility_def, hm1, hm2]

/-- Unlabeled Ising canonical ensemble susceptibility `χ_m ≥ 0` for `0 ≤ β` (line 971). -/
theorem unlabeledEdgeMagnetizationSusceptibility_unlabeledBoltzmannProb_nonneg (N : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) (J E₀ E₁ : ℝ) :
    0 ≤ unlabeledEdgeMagnetizationSusceptibility (N := N) β
      (unlabeledBoltzmannProb β
        (MulAction.orbitWeight (isingGraphEnergy J E₀ E₁)
          (isingGraphEnergy_permSimpleGraph J E₀ E₁))) :=
  unlabeledEdgeMagnetizationSusceptibility_nonneg hβ
    (fun G_u ↦ (unlabeledBoltzmannProb_pos β _ G_u).le) (sum_unlabeledBoltzmannProb β _)

/-- Complement edge count `n₁ = C(N, 2) m` for `2 ≤ N` (line 967). -/
theorem natCard_compl_edgeSet_eq_choose_mul_edgeMagnetization {N : ℕ} (hN : 2 ≤ N)
    (G : SimpleGraph (Fin N)) :
    (Nat.card Gᶜ.edgeSet : ℝ) = (N.choose 2 : ℝ) * edgeMagnetization G := by
  have hne : (N.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hN).ne'
  rw [edgeMagnetization_def, mul_div_cancel₀ _ hne]

/-- Primal edge count `n₀ = C(N, 2) (1 - m)` for `2 ≤ N` (lines 967, 1002). -/
theorem natCard_edgeSet_eq_choose_mul_one_sub_edgeMagnetization {N : ℕ} (hN : 2 ≤ N)
    (G : SimpleGraph (Fin N)) :
    (Nat.card G.edgeSet : ℝ) = (N.choose 2 : ℝ) * (1 - edgeMagnetization G) := by
  have hsum : (Nat.card G.edgeSet : ℝ) + (Nat.card Gᶜ.edgeSet : ℝ) = (N.choose 2 : ℝ) := by
    exact_mod_cast natCard_edgeSet_add_compl G
  linarith [natCard_compl_edgeSet_eq_choose_mul_edgeMagnetization hN G]

/-- Degree-squared and edge-magnetization recasting of `isingGraphEnergy` (Eq. 916 & line 1002). -/
theorem isingGraphEnergy_eq_degree_sq_edgeMagnetization {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    isingGraphEnergy J E₀ E₁ G =
      J * ((E₀ / 2) * (∑ i : Fin N, (G.degree i : ℝ) ^ 2) +
          (E₁ / 2) * (∑ i : Fin N, (Gᶜ.degree i : ℝ) ^ 2)) -
        J * (N.choose 2 : ℝ) * (E₀ * (1 - edgeMagnetization G) + E₁ * edgeMagnetization G) := by
  rw [isingGraphEnergy_recast_second, natCard_edgeSet_eq_choose_mul_one_sub_edgeMagnetization hN G,
    natCard_compl_edgeSet_eq_choose_mul_edgeMagnetization hN G]
  ring

/-- Per-vertex energy `u = E_Ising / N` in terms of degree squares and magnetization `m`
(line 1002). -/
theorem isingGraphEnergy_div_card_eq_degree_sq_edgeMagnetization {N : ℕ} (hN : 2 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    isingGraphEnergy J E₀ E₁ G / (N : ℝ) =
      J * ((E₀ / (2 * (N : ℝ))) * (∑ i : Fin N, (G.degree i : ℝ) ^ 2) +
          (E₁ / (2 * (N : ℝ))) * (∑ i : Fin N, (Gᶜ.degree i : ℝ) ^ 2)) -
        J * (((N : ℝ) - 1) / 2) * (E₀ * (1 - edgeMagnetization G) + E₁ * edgeMagnetization G) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchoose : (N.choose 2 : ℝ) / (N : ℝ) = ((N : ℝ) - 1) / 2 := by
    rw [nat_choose_two_cast]; field_simp [hN_ne]
  rw [isingGraphEnergy_eq_degree_sq_edgeMagnetization hN]
  have h2 : (N.choose 2 : ℝ) = (N : ℝ) * (((N : ℝ) - 1) / 2) := by
    rw [← hchoose]; field_simp [hN_ne]
  rw [h2]; field_simp [hN_ne]

end Papers.arxiv_2509_08296
