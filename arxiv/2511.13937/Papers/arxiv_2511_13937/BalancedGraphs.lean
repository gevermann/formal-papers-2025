module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina López Amado, Tassilo Schwarz, Yu
   Tian, Renaud Lambiotte, "Complex-Weighted Convolutional Networks: Provable Expressiveness via
   Complex Diffusion", arXiv:2511.13937 (v1), https://arxiv.org/abs/2511.13937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13937.Defs

/-!
# Structural Balance Characterization and Existence on Arbitrary Graphs

Formalizes Appendix A.1 (`main.tex:391-471`) and the graph construction in Appendix A.2
(`main.tex:496-723`) of *Complex-Weighted Convolutional Networks: Provable Expressiveness via
Complex Diffusion* (`arXiv:2511.13937v1`):

* Walk-reversal invariance of zero cycle phase (`main.tex:404-406`).
* Necessity and sufficiency of balanced cluster partitions (`Proposition 1`, `th:charact-balanced`,
  `main.tex:461-471`), together with vertex and cluster gauge potentials.
* Triangle symmetric-difference basis reduction around a star root (`main.tex:518-648`) and
  chord-reduction induction on general cycles (`main.tex:650-711`).
* Constructive existence of structurally balanced complex-weighted structures with distinct
  root-to-cluster phases on any finite simple graph (`Proposition 3`, `th:existence-balanced`,
  `main.tex:496-723`), both without and with unit self-loops.
-/

public section

namespace Papers.arxiv_2511_13937

open Complex Matrix SimpleGraph

/-! ### 1. Exponential Phase Helpers -/

private lemma exp_I_mul_add (x y : ℝ) :
    Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (y : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma exp_I_mul_sub (x y : ℝ) :
    Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (y : ℂ)) := by
  rw [Complex.ofReal_sub, sub_eq_add_neg, mul_add, Complex.exp_add, mul_neg, ← neg_mul]

private lemma exp_I_mul_neg_eq_inv (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Complex.exp (Complex.I * (x : ℂ)))⁻¹ := by
  rw [← Complex.exp_neg, neg_mul]

private lemma exp_I_mul_eq_of_sum_eq_one {x y : ℝ}
    (h : Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) = 1) :
    Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (-Complex.I * (y : ℂ)) := by
  rw [exp_I_mul_add] at h
  have hunit : Complex.exp (Complex.I * (y : ℂ)) * Complex.exp (-Complex.I * (y : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    Complex.exp (Complex.I * (x : ℂ))
        = Complex.exp (Complex.I * (x : ℂ)) *
            (Complex.exp (Complex.I * (y : ℂ)) * Complex.exp (-Complex.I * (y : ℂ))) := by
          rw [hunit, mul_one]
    _ = (Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (y : ℂ))) *
          Complex.exp (-Complex.I * (y : ℂ)) := by ring
    _ = Complex.exp (-Complex.I * (y : ℂ)) := by rw [h, one_mul]

private lemma exp_I_mul_eq_exp_I_mul_of_sub_sum_eq_one {a b c : ℝ}
    (hsum : Complex.exp (Complex.I * ((a + b + c : ℝ) : ℂ)) = 1) :
    Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) = Complex.exp (-Complex.I * (c : ℂ)) :=
  exp_I_mul_eq_of_sum_eq_one hsum

/-! ### 2. Walk Reversal and Partition Characterization (Proposition 1) -/

section WalkAndPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exp_I_mul_walkRawPhase_reverse (G : ComplexWeightedGraph V) :
    ∀ {u v : V} (p : G.supportGraph.Walk u v),
      Complex.exp (Complex.I * (G.walkRawPhase p.reverse : ℂ)) =
        Complex.exp (-Complex.I * (G.walkRawPhase p : ℂ))
  | _, _, .nil => by simp
  | u, _, .cons (v := w) h q => by
      have hadj : G.W u w ≠ 0 := (G.supportGraph_adj u w).mp h |>.2
      have hconj : starRingEnd ℂ (G.W u w) = G.W w u := G.apply_symm w u
      have hedge : Complex.exp (Complex.I * (edgePhase (G.W w u) : ℂ)) =
          Complex.exp (-Complex.I * (edgePhase (G.W u w) : ℂ)) := by
        rw [← hconj]
        exact exp_I_mul_edgePhase_conj hadj
      rw [Walk.reverse_cons, G.walkRawPhase_append, G.walkRawPhase_cons,
        G.walkRawPhase_cons, G.walkRawPhase_nil, add_zero, exp_I_mul_add,
        exp_I_mul_walkRawPhase_reverse G q, hedge, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- A closed walk has phase `0` mod `2π` if and only if its reversal does. -/
theorem ComplexWeightedGraph.walkPhase_reverse_eq_zero_iff
    (G : ComplexWeightedGraph V) {v : V} (c : G.supportGraph.Walk v v) :
    G.walkPhase c.reverse = 0 ↔ G.walkPhase c = 0 := by
  rw [G.walkPhase_eq_zero_iff_exp_eq_one, G.walkPhase_eq_zero_iff_exp_eq_one,
    exp_I_mul_walkRawPhase_reverse, exp_I_mul_neg_eq_inv, inv_eq_one]

private lemma walk_eq_rec_darts_sum {α : Type*} (θ : α → α → ℝ) {a b c : α}
    (h : a = b) (q : (⊤ : SimpleGraph α).Walk b c) :
    ((h ▸ q).darts.map fun (d : (⊤ : SimpleGraph α).Dart) ↦ θ d.fst d.snd).sum =
      (q.darts.map fun (d : (⊤ : SimpleGraph α).Dart) ↦ θ d.fst d.snd).sum := by
  subst h
  rfl

private lemma exists_completeWalk_same_rawPhase {G : ComplexWeightedGraph V} {l_p : ℕ}
    {σ : V → Fin l_p} {θ : Fin l_p → Fin l_p → ℝ}
    (hdiag : ∀ a : Fin l_p, θ a a = 0)
    (hedge : ∀ u v : V, G.W u v ≠ 0 → edgePhase (G.W u v) = θ (σ u) (σ v)) :
    ∀ {u w : V} (p : G.supportGraph.Walk u w),
      ∃ q : (⊤ : SimpleGraph (Fin l_p)).Walk (σ u) (σ w),
        (q.darts.map fun d ↦ θ d.fst d.snd).sum = G.walkRawPhase p
  | u, _, .nil =>
      ⟨.nil, by simp⟩
  | u, _, .cons (v := x) h p => by
      rcases exists_completeWalk_same_rawPhase hdiag hedge p with ⟨q, hq⟩
      have hadj : G.W u x ≠ 0 := (G.supportGraph_adj u x).mp h |>.2
      by_cases hσ : σ u = σ x
      · refine ⟨hσ ▸ q, ?_⟩
        rw [walk_eq_rec_darts_sum θ hσ q, hq, G.walkRawPhase_cons, hedge u x hadj,
          hσ, hdiag, zero_add]
      · refine ⟨.cons hσ q, ?_⟩
        simp [G.walkRawPhase_cons, hedge u x hadj, hq]

/-- Every closed walk in a graph admitting a balanced partition has phase `0` mod `2π`. -/
theorem ComplexWeightedGraph.walkPhase_eq_zero_of_isBalancedPartition
    {G : ComplexWeightedGraph V} {l_p : ℕ} {σ : V → Fin l_p}
    (hpart : G.IsBalancedPartition σ) (v : V) (c : G.supportGraph.Walk v v) :
    G.walkPhase c = 0 := by
  rw [ComplexWeightedGraph.isBalancedPartition_iff] at hpart
  rcases hpart with ⟨_, _, θ, hdiag, _, hedge, hcycle⟩
  rcases exists_completeWalk_same_rawPhase hdiag hedge c with ⟨q, hq⟩
  rw [G.walkPhase_eq_zero_iff_exp_eq_one, ← hq]
  exact hcycle (σ v) q

private noncomputable def componentPotential (G : ComplexWeightedGraph V) (v : V) : ℝ :=
  G.walkRawPhase
    (@Quotient.exact V G.supportGraph.reachableSetoid
      (G.supportGraph.connectedComponentMk v).out v
      (@Quotient.out_eq V G.supportGraph.reachableSetoid
        (G.supportGraph.connectedComponentMk v))).some

private lemma walkRawPhase_eq_rec (G : ComplexWeightedGraph V) {r₁ r₂ v : V}
    (h : r₁ = r₂) (p : G.supportGraph.Walk r₂ v) :
    G.walkRawPhase (h ▸ p) = G.walkRawPhase p := by
  subst h
  rfl

private lemma exp_I_mul_edgePhase_eq_potential_diff {G : ComplexWeightedGraph V}
    (hbal : G.IsStructurallyBalanced) {u v : V} (hW : G.W u v ≠ 0) :
    Complex.exp (Complex.I * (edgePhase (G.W u v) : ℂ)) =
      Complex.exp (Complex.I * ((componentPotential G v - componentPotential G u : ℝ) : ℂ)) := by
  rw [ComplexWeightedGraph.isStructurallyBalanced_iff] at hbal
  by_cases huv : u = v
  · subst huv
    rw [hbal.1 u hW, sub_self]
  · have hadj : G.supportGraph.Adj u v := (G.supportGraph_adj u v).mpr ⟨huv, hW⟩
    have hcomp : G.supportGraph.connectedComponentMk u = G.supportGraph.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    have hru : (G.supportGraph.connectedComponentMk u).out =
        (G.supportGraph.connectedComponentMk v).out :=
      congrArg Quot.out hcomp
    let pu : G.supportGraph.Walk (G.supportGraph.connectedComponentMk u).out u :=
      (@Quotient.exact V G.supportGraph.reachableSetoid
        (G.supportGraph.connectedComponentMk u).out u
        (@Quotient.out_eq V G.supportGraph.reachableSetoid
          (G.supportGraph.connectedComponentMk u))).some
    let pv : G.supportGraph.Walk (G.supportGraph.connectedComponentMk v).out v :=
      (@Quotient.exact V G.supportGraph.reachableSetoid
        (G.supportGraph.connectedComponentMk v).out v
        (@Quotient.out_eq V G.supportGraph.reachableSetoid
          (G.supportGraph.connectedComponentMk v))).some
    let pv' : G.supportGraph.Walk (G.supportGraph.connectedComponentMk u).out v := hru ▸ pv
    have hpv'_raw : G.walkRawPhase pv' = componentPotential G v :=
      walkRawPhase_eq_rec G hru pv
    let c : G.supportGraph.Walk (G.supportGraph.connectedComponentMk u).out
        (G.supportGraph.connectedComponentMk u).out :=
      pu.append ((Walk.cons hadj Walk.nil).append pv'.reverse)
    have hc0 : G.walkPhase c = 0 := hbal.2 _ c
    rw [G.walkPhase_eq_zero_iff_exp_eq_one] at hc0
    have hc_raw : G.walkRawPhase c =
        componentPotential G u + (edgePhase (G.W u v) + G.walkRawPhase pv'.reverse) := by
      simp [c, pu, componentPotential, G.walkRawPhase_append]
    rw [hc_raw, exp_I_mul_add, exp_I_mul_add, exp_I_mul_walkRawPhase_reverse, hpv'_raw] at hc0
    have hinv_u : Complex.exp (-Complex.I * (componentPotential G u : ℂ)) *
        Complex.exp (Complex.I * (componentPotential G u : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hinv_v : Complex.exp (Complex.I * (componentPotential G v : ℂ)) *
        Complex.exp (-Complex.I * (componentPotential G v : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [exp_I_mul_sub]
    calc
      Complex.exp (Complex.I * (edgePhase (G.W u v) : ℂ))
          = (Complex.exp (-Complex.I * (componentPotential G u : ℂ)) *
              Complex.exp (Complex.I * (componentPotential G u : ℂ))) *
              Complex.exp (Complex.I * (edgePhase (G.W u v) : ℂ)) *
              (Complex.exp (-Complex.I * (componentPotential G v : ℂ)) *
                Complex.exp (Complex.I * (componentPotential G v : ℂ))) := by
            rw [hinv_u, one_mul, mul_comm (Complex.exp (-Complex.I * _)), hinv_v, mul_one]
      _ = (Complex.exp (Complex.I * (componentPotential G u : ℂ)) *
            (Complex.exp (Complex.I * (edgePhase (G.W u v) : ℂ)) *
              Complex.exp (-Complex.I * (componentPotential G v : ℂ)))) *
            (Complex.exp (Complex.I * (componentPotential G v : ℂ)) *
              Complex.exp (-Complex.I * (componentPotential G u : ℂ))) := by ring
      _ = Complex.exp (Complex.I * (componentPotential G v : ℂ)) *
            Complex.exp (-Complex.I * (componentPotential G u : ℂ)) := by rw [hc0, one_mul]

private lemma exp_I_mul_walk_sum_of_potential {α : Type*} (θ : α → α → ℝ) (φ : α → ℝ)
    (hpot : ∀ a b : α,
      Complex.exp (Complex.I * (θ a b : ℂ)) =
        Complex.exp (Complex.I * ((φ b - φ a : ℝ) : ℂ))) :
    ∀ {a b : α} (p : (⊤ : SimpleGraph α).Walk a b),
      Complex.exp (Complex.I * ((p.darts.map fun d ↦ θ d.fst d.snd).sum : ℂ)) =
        Complex.exp (Complex.I * ((φ b - φ a : ℝ) : ℂ))
  | a, _, .nil => by simp
  | a, _, .cons (v := x) (w := b) _ p => by
      simp only [Walk.darts_cons, List.map_cons, List.sum_cons]
      rw [exp_I_mul_add, hpot a x, exp_I_mul_walk_sum_of_potential θ φ hpot p,
        ← exp_I_mul_add]
      congr 2
      norm_cast
      ring

/-- A complex-weighted graph is structurally balanced if and only if its vertices admit a
balanced cluster partition satisfying the intra-cluster, inter-cluster, and quotient-cycle
phase conditions. -/
theorem ComplexWeightedGraph.isStructurallyBalanced_iff_exists_balancedPartition
    [Nonempty V] (G : ComplexWeightedGraph V) :
    G.IsStructurallyBalanced ↔ ∃ (l_p : ℕ) (σ : V → Fin l_p), G.IsBalancedPartition σ := by
  let _ : V := Classical.arbitrary V
  constructor
  · intro hbal
    have hbal' := hbal
    rw [ComplexWeightedGraph.isStructurallyBalanced_iff] at hbal'
    let l_p := Fintype.card V
    let e : V ≃ Fin l_p := Fintype.equivFin V
    let ψ : V → ℝ := componentPotential G
    let θ : Fin l_p → Fin l_p → ℝ := fun a b ↦
      if G.W (e.symm a) (e.symm b) ≠ 0 then
        edgePhase (G.W (e.symm a) (e.symm b))
      else
        ψ (e.symm b) - ψ (e.symm a)
    have hθ_pot : ∀ a b : Fin l_p,
        Complex.exp (Complex.I * (θ a b : ℂ)) =
          Complex.exp (Complex.I * ((ψ (e.symm b) - ψ (e.symm a) : ℝ) : ℂ)) := by
      intro a b
      dsimp [θ]
      by_cases hW : G.W (e.symm a) (e.symm b) ≠ 0
      · simp only [hW]
        exact exp_I_mul_edgePhase_eq_potential_diff hbal hW
      · simp only [hW, ↓reduceIte]
    refine ⟨l_p, e, ?_⟩
    rw [ComplexWeightedGraph.isBalancedPartition_iff]
    refine ⟨e.surjective, ?_, ⟨θ, ?_, ?_, ?_, ?_⟩⟩
    · intro u v hW hσ
      have huv : u = v := e.injective hσ
      subst huv
      exact hbal'.1 u hW
    · intro a
      dsimp [θ]
      by_cases hW : G.W (e.symm a) (e.symm a) ≠ 0
      · simp only [hW]
        exact hbal'.1 (e.symm a) hW
      · simp only [hW, ↓reduceIte, sub_self]
    · intro a b
      rw [exp_I_mul_add, hθ_pot a b, hθ_pot b a, ← exp_I_mul_add]
      have hzero : (ψ (e.symm b) - ψ (e.symm a)) + (ψ (e.symm a) - ψ (e.symm b)) = 0 := by
        ring
      rw [hzero]
      simp
    · intro u v hW
      dsimp [θ]
      simp only [Equiv.symm_apply_apply, hW, not_false_eq_true, ↓reduceIte]
    · intro a c
      rw [exp_I_mul_walk_sum_of_potential θ (fun x ↦ ψ (e.symm x)) hθ_pot c, sub_self]
      simp
  · rintro ⟨l_p, σ, hpart⟩
    rw [ComplexWeightedGraph.isStructurallyBalanced_iff]
    refine ⟨?_, fun v c ↦ G.walkPhase_eq_zero_of_isBalancedPartition hpart v c⟩
    rw [ComplexWeightedGraph.isBalancedPartition_iff] at hpart
    intro v hW
    exact hpart.2.1 v v hW rfl

/-- Every structurally balanced complex-weighted graph admits a vertex gauge potential `ψ : V → ℝ`
factoring nonzero weights as `W_{uv} = ‖W_{uv}‖ exp(i (ψ(v) - ψ(u)))`. -/
theorem ComplexWeightedGraph.exists_gauge_potential_of_isStructurallyBalanced
    [Nonempty V] {G : ComplexWeightedGraph V} (_hconn : G.IsConnected)
    (hbal : G.IsStructurallyBalanced) :
    ∃ ψ : V → ℝ, ∀ u v : V, G.W u v ≠ 0 →
      G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((ψ v - ψ u : ℝ) : ℂ)) := by
  let _ : V := Classical.arbitrary V
  refine ⟨componentPotential G, fun u v hW ↦ ?_⟩
  rw [← exp_I_mul_edgePhase_eq_potential_diff hbal hW]
  exact (norm_mul_exp_edgePhase (G.W u v)).symm

private noncomputable def completeWalkOfPair {α : Type*} [DecidableEq α] (a b : α) :
    (⊤ : SimpleGraph α).Walk a b :=
  if h : a = b then h ▸ .nil else .cons h .nil

private lemma completeWalkOfPair_sum {α : Type*} [DecidableEq α] (θ : α → α → ℝ)
    (hdiag : ∀ x : α, θ x x = 0) (a b : α) :
    ((completeWalkOfPair a b).darts.map fun d ↦ θ d.fst d.snd).sum = θ a b := by
  dsimp [completeWalkOfPair]
  split_ifs with h
  · subst h
    simp [hdiag]
  · simp

/-- A balanced partition with `l_p > 0` clusters induces a cluster gauge potential
`θ₁ : Fin l_p → ℝ` normalized by `θ₁ 0 = 0` such that
`W_{uv} = ‖W_{uv}‖ exp(i (θ₁(σ(v)) - θ₁(σ(u))))`. -/
theorem ComplexWeightedGraph.exists_partition_gauge_of_isBalancedPartition
    {G : ComplexWeightedGraph V} {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p}
    (_hconn : G.IsConnected) (hpart : G.IsBalancedPartition σ) :
    ∃ θ₁ : Fin l_p → ℝ, θ₁ ⟨0, hl⟩ = 0 ∧
      ∀ u v : V, G.W u v ≠ 0 →
        G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ₁ (σ v) - θ₁ (σ u) : ℝ) : ℂ)) := by
  rw [ComplexWeightedGraph.isBalancedPartition_iff] at hpart
  rcases hpart with ⟨_, _, θ, hdiag, hsymm, hedge, hcycle⟩
  let a₀ : Fin l_p := ⟨0, hl⟩
  refine ⟨fun a ↦ θ a₀ a, hdiag a₀, fun u v hW ↦ ?_⟩
  set a := σ u
  set b := σ v
  let c : (⊤ : SimpleGraph (Fin l_p)).Walk a₀ a₀ :=
    (completeWalkOfPair a₀ a).append ((completeWalkOfPair a b).append (completeWalkOfPair b a₀))
  have hc := hcycle a₀ c
  have hcsum : (c.darts.map fun d ↦ θ d.fst d.snd).sum = θ a b + (θ b a₀ + θ a₀ a) := by
    simp only [c, Walk.darts_append, List.map_append, List.sum_append,
      completeWalkOfPair_sum θ hdiag]
    ring
  rw [hcsum] at hc
  have h1 := exp_I_mul_eq_of_sum_eq_one hc
  have h2 := exp_I_mul_eq_of_sum_eq_one (hsymm a₀ b)
  rw [Complex.ofReal_add, mul_add, Complex.exp_add] at h1
  have h_eq : Complex.exp (Complex.I * (θ a b : ℂ)) =
      Complex.exp (Complex.I * ((θ a₀ b - θ a₀ a : ℝ) : ℂ)) := by
    rw [exp_I_mul_sub, h1, h2]
  calc
    G.W u v = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * (edgePhase (G.W u v) : ℂ)) :=
      (norm_mul_exp_edgePhase (G.W u v)).symm
    _ = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * (θ a b : ℂ)) := by rw [hedge u v hW]
    _ = (‖G.W u v‖ : ℂ) * Complex.exp (Complex.I * ((θ a₀ b - θ a₀ a : ℝ) : ℂ)) := by rw [h_eq]

end WalkAndPartition

/-! ### 3. Star-Basis Triangle Reduction, Chord Induction, and Existence (Proposition 3) -/

/-- Canonical super-graph edge phase `2π (b - a) / l_p` between clusters `a` and `b`. -/
noncomputable def superGraphEdgePhase {l_p : ℕ} (a b : Fin l_p) : ℝ :=
  2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (l_p : ℝ)

lemma superGraphEdgePhase_def {l_p : ℕ} (a b : Fin l_p) :
    superGraphEdgePhase a b = 2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (l_p : ℝ) := by
  unfold superGraphEdgePhase; rfl

@[simp]
lemma superGraphEdgePhase_self {l_p : ℕ} (a : Fin l_p) :
    superGraphEdgePhase a a = 0 := by
  simp [superGraphEdgePhase]

lemma superGraphEdgePhase_add_antisymm {l_p : ℕ} (a b : Fin l_p) :
    superGraphEdgePhase a b + superGraphEdgePhase b a = 0 := by
  simp only [superGraphEdgePhase_def]
  ring

lemma superGraphEdgePhase_triangle {l_p : ℕ} (a b c : Fin l_p) :
    superGraphEdgePhase a b + superGraphEdgePhase b c + superGraphEdgePhase c a = 0 := by
  simp only [superGraphEdgePhase_def]
  ring

/-- Canonical unit-modulus super-graph complex weight `exp(i · 2π (b - a) / l_p)`. -/
noncomputable def superGraphWeight {l_p : ℕ} (a b : Fin l_p) : ℂ :=
  Complex.exp (Complex.I * (superGraphEdgePhase a b : ℂ))

lemma superGraphWeight_def {l_p : ℕ} (a b : Fin l_p) :
    superGraphWeight a b = Complex.exp (Complex.I * (superGraphEdgePhase a b : ℂ)) := by
  unfold superGraphWeight; rfl

@[simp]
lemma superGraphWeight_self {l_p : ℕ} (a : Fin l_p) :
    superGraphWeight a a = 1 := by
  simp [superGraphWeight]

lemma superGraphWeight_conj_symm {l_p : ℕ} (a b : Fin l_p) :
    starRingEnd ℂ (superGraphWeight b a) = superGraphWeight a b := by
  rw [superGraphWeight_def, superGraphWeight_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, superGraphEdgePhase_def]
  push_cast
  ring

lemma superGraphWeight_ne_zero {l_p : ℕ} (a b : Fin l_p) :
    superGraphWeight a b ≠ 0 :=
  Complex.exp_ne_zero _

lemma norm_superGraphWeight {l_p : ℕ} (a b : Fin l_p) :
    ‖superGraphWeight a b‖ = 1 := by
  rw [superGraphWeight_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma exp_I_mul_edgePhase_superGraphWeight {l_p : ℕ} (a b : Fin l_p) :
    Complex.exp (Complex.I * (edgePhase (superGraphWeight a b) : ℂ)) =
      Complex.exp (Complex.I * (superGraphEdgePhase a b : ℂ)) := by
  have h := norm_mul_exp_edgePhase (superGraphWeight a b)
  rw [norm_superGraphWeight, Complex.ofReal_one, one_mul, superGraphWeight_def] at h
  exact h

/-- **Symmetric-difference triangle basis lemma**: decomposing any triangle `(i₁, i₂, i₃)` as
`T = T'_1 △ T'_2 △ T'_3` across the star triangles `T'_1 = (i₁, i₂, v₁)`, `T'_2 = (i₂, i₃, v₁)`,
and `T'_3 = (i₃, i₁, v₁)` implies that `(i₁, i₂, i₃)` has phase sum `0` mod `2π`. -/
theorem triangle_phase_sum_eq_zero_of_star_basis {l_p : ℕ} (θ : Fin l_p → Fin l_p → ℝ)
    (v₁ i₁ i₂ i₃ : Fin l_p)
    (hsymm : ∀ a b : Fin l_p, Complex.exp (Complex.I * ((θ a b + θ b a : ℝ) : ℂ)) = 1)
    (hstar : ∀ a b : Fin l_p,
      Complex.exp (Complex.I * ((θ a b + θ b v₁ + θ v₁ a : ℝ) : ℂ)) = 1) :
    Complex.exp (Complex.I * ((θ i₁ i₂ + θ i₂ i₃ + θ i₃ i₁ : ℝ) : ℂ)) = 1 := by
  have h1 := hstar i₁ i₂
  have h2 := hstar i₂ i₃
  have h3 := hstar i₃ i₁
  have hs1 := hsymm v₁ i₁
  have hs2 := hsymm v₁ i₂
  have hs3 := hsymm v₁ i₃
  have hprod :
      Complex.exp (Complex.I * ((θ i₁ i₂ + θ i₂ v₁ + θ v₁ i₁ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ i₂ i₃ + θ i₃ v₁ + θ v₁ i₂ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ i₃ i₁ + θ i₁ v₁ + θ v₁ i₃ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((θ i₁ i₂ + θ i₂ i₃ + θ i₃ i₁ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ v₁ i₁ + θ i₁ v₁ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((θ v₁ i₂ + θ i₂ v₁ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ v₁ i₃ + θ i₃ v₁ : ℝ) : ℂ)))) := by
    rw [← exp_I_mul_add, ← exp_I_mul_add, ← exp_I_mul_add, ← exp_I_mul_add, ← exp_I_mul_add]
    congr 2
    norm_cast
    ring
  simp only [h1, h2, h3, hs1, hs2, hs3, mul_one] at hprod
  exact hprod.symm

private lemma walk_phase_sum_eq_chord {α : Type*} (θ : α → α → ℝ)
    (hdiag : ∀ a : α, Complex.exp (Complex.I * (θ a a : ℂ)) = 1)
    (hsymm : ∀ a b : α, Complex.exp (Complex.I * ((θ a b + θ b a : ℝ) : ℂ)) = 1)
    (htri : ∀ a b c : α, Complex.exp (Complex.I * ((θ a b + θ b c + θ c a : ℝ) : ℂ)) = 1) :
    ∀ {a b : α} (p : (⊤ : SimpleGraph α).Walk a b),
      Complex.exp (Complex.I * ((p.darts.map fun d ↦ θ d.fst d.snd).sum : ℂ)) =
        Complex.exp (Complex.I * (θ a b : ℂ))
  | a, _, .nil => by simp [hdiag a]
  | a, _, .cons (v := x) (w := b) _ p => by
      simp only [Walk.darts_cons, List.map_cons, List.sum_cons]
      rw [exp_I_mul_add, walk_phase_sum_eq_chord θ hdiag hsymm htri p, ← exp_I_mul_add,
        exp_I_mul_eq_exp_I_mul_of_sub_sum_eq_one (htri a x b),
        exp_I_mul_eq_of_sum_eq_one (hsymm a b)]

/-- **Chord-reduction cycle induction**: if every triangle has phase sum `0` mod `2π` and every
diagonal has phase `0` mod `2π`, then every closed walk on the complete super-graph has phase `0`
mod `2π`. -/
theorem cycle_phase_sum_eq_zero_of_triangles {α : Type*} (θ : α → α → ℝ)
    (hdiag : ∀ a : α, Complex.exp (Complex.I * (θ a a : ℂ)) = 1)
    (hsymm : ∀ a b : α, Complex.exp (Complex.I * ((θ a b + θ b a : ℝ) : ℂ)) = 1)
    (htri : ∀ a b c : α, Complex.exp (Complex.I * ((θ a b + θ b c + θ c a : ℝ) : ℂ)) = 1)
    (a : α) (c : (⊤ : SimpleGraph α).Walk a a) :
    Complex.exp (Complex.I * ((c.darts.map fun d ↦ θ d.fst d.snd).sum : ℂ)) = 1 :=
  (walk_phase_sum_eq_chord θ hdiag hsymm htri c).trans (hdiag a)

/-- Hermitian complex-weighted graph supported on `H` induced by a cluster assignment
`σ : V → Fin l_p`, with intra-cluster weights `1`, inter-cluster weights
`superGraphWeight (σ i) (σ j)` on edges of `H`, and optional unit self-loops. -/
noncomputable def partitionBalancedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {l_p : ℕ} (σ : V → Fin l_p) (withSelfLoops : Bool) : ComplexWeightedGraph V where
  W := Matrix.of fun i j : V ↦
    if i = j then
      if withSelfLoops then 1 else 0
    else if H.Adj i j then
      if σ i = σ j then 1 else superGraphWeight (σ i) (σ j)
    else
      0
  isHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      cases withSelfLoops <;> simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases hadj : H.Adj j i
      · have hadj' : H.Adj i j := hadj.symm
        simp only [hadj, hadj', ↓reduceIte]
        by_cases hσ : σ j = σ i
        · simp only [hσ, ↓reduceIte, star_one]
        · have hσ' : σ i ≠ σ j := Ne.symm hσ
          simp only [hσ, hσ', ↓reduceIte]
          exact superGraphWeight_conj_symm (σ i) (σ j)
      · have hadj' : ¬ H.Adj i j := fun h ↦ hadj h.symm
        simp only [hadj, hadj', ↓reduceIte, star_zero]

lemma partitionBalancedGraph_apply {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {l_p : ℕ} (σ : V → Fin l_p) (withSelfLoops : Bool) (i j : V) :
    (partitionBalancedGraph H σ withSelfLoops).W i j =
      if i = j then
        if withSelfLoops then 1 else 0
      else if H.Adj i j then
        if σ i = σ j then 1 else superGraphWeight (σ i) (σ j)
      else
        0 := by
  unfold partitionBalancedGraph
  rfl

private lemma partitionBalancedGraph_strictlySupportedOn {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {l_p : ℕ} (σ : V → Fin l_p) (withSelfLoops : Bool) :
    (partitionBalancedGraph H σ withSelfLoops).StrictlySupportedOn H := by
  rw [ComplexWeightedGraph.strictlySupportedOn_iff]
  intro u v huv
  simp only [partitionBalancedGraph_apply, huv, ↓reduceIte]
  split_ifs with hadj hσ
  · simp [hadj]
  · exact ⟨fun _ ↦ hadj, fun _ ↦ superGraphWeight_ne_zero _ _⟩
  · simp [hadj]

private lemma partitionBalancedGraph_isBalancedPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {l_p : ℕ} (hl : 0 < l_p) {σ : V → Fin l_p} (hsurj : Function.Surjective σ)
    (withSelfLoops : Bool) :
    (partitionBalancedGraph H σ withSelfLoops).IsBalancedPartition σ := by
  let θ : Fin l_p → Fin l_p → ℝ := fun a b ↦ edgePhase (superGraphWeight a b)
  have hθ_eq : ∀ a b : Fin l_p,
      Complex.exp (Complex.I * (θ a b : ℂ)) =
        Complex.exp (Complex.I * (superGraphEdgePhase a b : ℂ)) :=
    exp_I_mul_edgePhase_superGraphWeight
  have hθ_diag : ∀ a : Fin l_p, θ a a = 0 := by
    intro a
    simp [θ]
  rw [ComplexWeightedGraph.isBalancedPartition_iff]
  refine ⟨hsurj, ?_, ⟨θ, hθ_diag, ?_, ?_, ?_⟩⟩
  · intro u v hW hσ
    by_cases huv : u = v
    · subst huv
      simp only [partitionBalancedGraph_apply, ↓reduceIte] at hW ⊢
      cases withSelfLoops <;> simp at hW ⊢
    · simp only [partitionBalancedGraph_apply, huv, hσ, ↓reduceIte] at hW ⊢
      split_ifs at hW ⊢
      · exact edgePhase_one
      · exact absurd rfl hW
  · intro a b
    rw [exp_I_mul_add, hθ_eq a b, hθ_eq b a, ← exp_I_mul_add,
      superGraphEdgePhase_add_antisymm]
    simp
  · intro u v hW
    by_cases hσ : σ u = σ v
    · rw [hσ, hθ_diag]
      by_cases huv : u = v
      · subst huv
        simp only [partitionBalancedGraph_apply, ↓reduceIte] at hW ⊢
        cases withSelfLoops <;> simp at hW ⊢
      · simp only [partitionBalancedGraph_apply, huv, hσ, ↓reduceIte] at hW ⊢
        split_ifs at hW ⊢
        · exact edgePhase_one
        · exact absurd rfl hW
    · have huv : u ≠ v := fun h ↦ hσ (congrArg σ h)
      simp only [partitionBalancedGraph_apply, huv, hσ, ↓reduceIte] at hW ⊢
      split_ifs at hW ⊢
      · rfl
      · exact absurd rfl hW
  · intro a c
    have hsum_eq :
        Complex.exp (Complex.I * ((c.darts.map fun d ↦ θ d.fst d.snd).sum : ℂ)) =
          Complex.exp
            (Complex.I * ((c.darts.map fun d ↦ superGraphEdgePhase d.fst d.snd).sum : ℂ)) := by
      induction c.darts with
      | nil => simp
      | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [exp_I_mul_add, hθ_eq, ih, ← exp_I_mul_add]
    rw [hsum_eq]
    refine cycle_phase_sum_eq_zero_of_triangles superGraphEdgePhase
      (fun x ↦ by simp)
      (fun x y ↦ by rw [superGraphEdgePhase_add_antisymm]; simp)
      (fun x y z ↦ ?_) a c
    exact triangle_phase_sum_eq_zero_of_star_basis superGraphEdgePhase ⟨0, hl⟩ x y z
      (fun u w ↦ by rw [superGraphEdgePhase_add_antisymm]; simp)
      (fun u w ↦ by rw [superGraphEdgePhase_triangle]; simp)

private lemma superGraphWeight_root_injective {l_p : ℕ} (hl : 0 < l_p) :
    Function.Injective (fun i : Fin l_p ↦ superGraphWeight ⟨0, hl⟩ i) := by
  intro i j hij
  simp only [superGraphWeight_def, superGraphEdgePhase_def, CharP.cast_eq_zero,
    sub_zero] at hij
  rw [Complex.exp_eq_exp_iff_exists_int] at hij
  rcases hij with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  have h2piC : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
    simp [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, h2piC] at him
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hlp_pos : (0 : ℝ) < (l_p : ℝ) := Nat.cast_pos.mpr hl
  have hlp_ne : (l_p : ℝ) ≠ 0 := hlp_pos.ne'
  have hdiv : (i.val : ℝ) / (l_p : ℝ) = (j.val : ℝ) / (l_p : ℝ) + (k : ℝ) := by
    apply mul_left_cancel₀ h2pi_ne
    calc
      2 * Real.pi * ((i.val : ℝ) / (l_p : ℝ))
          = 2 * Real.pi * (i.val : ℝ) / (l_p : ℝ) := by ring
      _ = 2 * Real.pi * (j.val : ℝ) / (l_p : ℝ) + (k : ℝ) * (2 * Real.pi) := him
      _ = 2 * Real.pi * ((j.val : ℝ) / (l_p : ℝ) + (k : ℝ)) := by ring
  have hval : (i.val : ℝ) = (j.val : ℝ) + (k : ℝ) * (l_p : ℝ) := by
    have hmul := congrArg (fun x : ℝ ↦ x * (l_p : ℝ)) hdiv
    rw [div_mul_cancel₀ _ hlp_ne, add_mul, div_mul_cancel₀ _ hlp_ne] at hmul
    exact hmul
  have hi_lt : (i.val : ℝ) < (l_p : ℝ) := Nat.cast_lt.mpr i.isLt
  have hj_lt : (j.val : ℝ) < (l_p : ℝ) := Nat.cast_lt.mpr j.isLt
  have hi_nonneg : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hk_lt_one : k < 1 := by
    by_contra hge
    push Not at hge
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    nlinarith
  have hk_gt_neg_one : -1 < k := by
    by_contra hle
    push Not at hle
    have hk_neg : (k : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hle
    nlinarith
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero, Nat.cast_inj] at hval
  exact Fin.ext hval

/-- Every finite simple graph `H` with a surjective `l_p`-cluster assignment `σ` (`l_p > 0`)
admits a structurally balanced complex-weighted graph `G'` strictly supported on `H` whose
weights from cluster `0` to each cluster `i` are pairwise distinct. -/
theorem exists_balanced_complexWeightedGraph_of_partition
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {l_p : ℕ} (hl : 0 < l_p)
    {σ : V → Fin l_p} (hsurj : Function.Surjective σ) :
    let G' := partitionBalancedGraph H σ false
    G'.StrictlySupportedOn H ∧ G'.IsBalancedPartition σ ∧ G'.IsStructurallyBalanced ∧
      Function.Injective (fun i : Fin l_p ↦ superGraphWeight ⟨0, hl⟩ i) := by
  dsimp only
  have hpart := partitionBalancedGraph_isBalancedPartition H hl hsurj false
  obtain ⟨v₀, _⟩ := hsurj ⟨0, hl⟩
  have : Nonempty V := ⟨v₀⟩
  refine ⟨partitionBalancedGraph_strictlySupportedOn H σ false, hpart, ?_,
    superGraphWeight_root_injective hl⟩
  exact ((partitionBalancedGraph H σ false).isStructurallyBalanced_iff_exists_balancedPartition).mpr
    ⟨l_p, σ, hpart⟩

/-- Attaching unit self-loops `W_{vv} = 1` preserves strict off-diagonal support on `H`,
structural balance, and pairwise distinct cluster weights from cluster `0`, while additionally
ensuring non-bipartiteness. -/
theorem partitionBalancedGraph_selfLoops_spec
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {l_p : ℕ} (hl : 0 < l_p)
    {σ : V → Fin l_p} (hsurj : Function.Surjective σ) :
    let G' := partitionBalancedGraph H σ true
    G'.StrictlySupportedOn H ∧ G'.IsBalancedPartition σ ∧ G'.IsStructurallyBalanced ∧
      G'.IsNonBipartite ∧ (∀ v : V, G'.W v v = 1) ∧
      Function.Injective (fun i : Fin l_p ↦ superGraphWeight ⟨0, hl⟩ i) := by
  dsimp only
  have hpart := partitionBalancedGraph_isBalancedPartition H hl hsurj true
  obtain ⟨v₀, _⟩ := hsurj ⟨0, hl⟩
  have : Nonempty V := ⟨v₀⟩
  have hloops : ∀ v : V, (partitionBalancedGraph H σ true).W v v = 1 := by
    intro v
    simp [partitionBalancedGraph_apply]
  have hnonbip : (partitionBalancedGraph H σ true).IsNonBipartite := by
    rw [ComplexWeightedGraph.isNonBipartite_iff]
    exact Or.inl ⟨v₀, by simp [hloops v₀]⟩
  refine ⟨partitionBalancedGraph_strictlySupportedOn H σ true, hpart, ?_,
    hnonbip, hloops, superGraphWeight_root_injective hl⟩
  exact ((partitionBalancedGraph H σ true).isStructurallyBalanced_iff_exists_balancedPartition).mpr
    ⟨l_p, σ, hpart⟩

/-- The 3-node Hermitian complex-weighted triangle `triangleBalancedExample` (`W_{01} = i`,
`W_{12} = i`, `W_{20} = -1`) is connected, non-bipartite, structurally balanced, and admits
the discrete partition `id : Fin 3 → Fin 3` as a balanced partition. -/
theorem triangleBalancedExample_spec :
    triangleBalancedExample.IsConnected ∧
    triangleBalancedExample.IsNonBipartite ∧
    triangleBalancedExample.IsStructurallyBalanced ∧
    triangleBalancedExample.IsBalancedPartition id := by
  have hadj01 : triangleBalancedExample.supportGraph.Adj 0 1 := by simp
  have hadj12 : triangleBalancedExample.supportGraph.Adj 1 2 := by simp
  have hadj20 : triangleBalancedExample.supportGraph.Adj 2 0 := by simp
  have hconn : triangleBalancedExample.IsConnected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact .refl 0
    · exact hadj01.reachable
    · exact hadj20.symm.reachable
    · exact hadj01.symm.reachable
    · exact .refl 1
    · exact hadj12.reachable
    · exact hadj20.reachable
    · exact hadj12.symm.reachable
    · exact .refl 2
  have hnonbip : triangleBalancedExample.IsNonBipartite := by
    rw [ComplexWeightedGraph.isNonBipartite_iff]
    refine Or.inr fun hb ↦ ?_
    rcases hb with ⟨f⟩
    have hc0 : f 0 ≠ f 1 := f.valid hadj01
    have hc1 : f 1 ≠ f 2 := f.valid hadj12
    have hc2 : f 2 ≠ f 0 := f.valid hadj20
    generalize f 0 = x0, f 1 = x1, f 2 = x2 at hc0 hc1 hc2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> simp at hc0 hc1 hc2
  let θ : Fin 3 → Fin 3 → ℝ := fun a b ↦ edgePhase (triangleBalancedExample.W a b)
  have hdiag : ∀ a : Fin 3, θ a a = 0 := by
    intro a
    fin_cases a <;> simp [θ]
  have hexp : ∀ a b : Fin 3,
      Complex.exp (Complex.I * (θ a b : ℂ)) =
        if a = b then 1 else triangleBalancedExample.W a b := by
    intro a b
    fin_cases a <;> fin_cases b
    · simp [θ]
    · simp [θ, exp_I_mul_edgePhase_eq_div Complex.I_ne_zero]
    · simp [θ, exp_I_mul_edgePhase_eq_div (neg_ne_zero.mpr one_ne_zero)]
    · simp [θ, exp_I_mul_edgePhase_eq_div (neg_ne_zero.mpr Complex.I_ne_zero)]
    · simp [θ]
    · simp [θ, exp_I_mul_edgePhase_eq_div Complex.I_ne_zero]
    · simp [θ, exp_I_mul_edgePhase_eq_div (neg_ne_zero.mpr one_ne_zero)]
    · simp [θ, exp_I_mul_edgePhase_eq_div (neg_ne_zero.mpr Complex.I_ne_zero)]
    · simp [θ]
  have hsymm : ∀ a b : Fin 3, Complex.exp (Complex.I * ((θ a b + θ b a : ℝ) : ℂ)) = 1 := by
    intro a b
    rw [exp_I_mul_add, hexp a b, hexp b a]
    fin_cases a <;> fin_cases b <;> simp
  have htri : ∀ x y z : Fin 3,
      Complex.exp (Complex.I * ((θ x y + θ y z + θ z x : ℝ) : ℂ)) = 1 := by
    intro x y z
    rw [exp_I_mul_add, exp_I_mul_add, hexp x y, hexp y z, hexp z x]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hpart : triangleBalancedExample.IsBalancedPartition id := by
    rw [ComplexWeightedGraph.isBalancedPartition_iff]
    refine ⟨Function.surjective_id, ?_, ⟨θ, hdiag, hsymm, fun _ _ _ ↦ rfl, ?_⟩⟩
    · intro u v hW huv
      have h : u = v := huv
      subst h
      fin_cases u <;> simp at hW
    · exact cycle_phase_sum_eq_zero_of_triangles θ (fun a ↦ by simp [hdiag a]) hsymm htri
  have hbal : triangleBalancedExample.IsStructurallyBalanced :=
    (triangleBalancedExample.isStructurallyBalanced_iff_exists_balancedPartition).mpr
      ⟨3, id, hpart⟩
  exact ⟨hconn, hnonbip, hbal, hpart⟩

end Papers.arxiv_2511_13937
