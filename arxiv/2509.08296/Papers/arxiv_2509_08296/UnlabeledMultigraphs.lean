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

public import Papers.arxiv_2509_08296.UnlabeledProjectors

/-!
# Unlabeled Quantum Multigraph Operators and Vertex Averaging

Formalizes Section 3.2 (lines 646–702) of Kassahun H. Betre and Nathan Lewis, *Dynamical Quantum
Multigraphs* (`arXiv:2509.08296v1`), under standard Lean axioms, building on and re-exporting
`Papers.«arxiv-2509.08296».UnlabeledProjectors` (Section 3.0–3.1):

* Unlabeled operator projection `unlabeledOp O = 𝒜 O 𝒜`, matrix-element identities, and
  conjugation-averaging formula `((1 / N!) ∑_{π ∈ S_N} π_A O π_A⁻¹) 𝒜`.
* Single-edge ladder projection `(1 / C(N, 2)) (∑_e L^±_e) 𝒜` for `2 ≤ N`, plus the
  counterexample on `undirGroundState 3 2` disproving the `1 / N!` prefactor in Eq. (656).
* Subgraph ladder projection `(|Γ(g)| / N!) (∑_{g' ∈ ℒ(g)} L^±_{g'}) 𝒜` (Eq. 662).
* Absence of local vertex operators: `S_N`-covariant vertex-family averaging
  `unlabeledOp_vertexFamily`, `vertexDegreeOp`, handshaking operator identity, and the Fig. 5
  star/triangle degree benchmark (`N = 4, D = 3`).

## Main declarations

* `unlabeledOp`, `inner_unlabeledOp`, `unlabeledOp_eq_avg_mul_antisymProjector`.
* `unlabeledOp_undirRaise`, `unlabeledOp_undirLower`,
  `unlabeledOp_undirRaise_eq656_counterexample`.
* `unlabeledOp_subgraphRaise`, `unlabeledOp_subgraphLower`.
* `unlabeledOp_vertexFamily`, `vertexDegreeOp`, `unlabeledOp_vertexDegreeOp`,
  `sum_vertexDegreeOp_eq_two_smul_edgeNumberOp`, `fig5_star_degree_benchmark`.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 3.2
  (`\label{sec:unlabeledOperators}`, lines 646–702, Fig. 5).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

private theorem perm_orbit_sum_and_card {N : ℕ} {X : Type*} [DecidableEq X] {M : Type*}
    [AddCommMonoid M] (act : Equiv.Perm (Fin N) → X → X) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ π₁ π₂ x, act (π₁ * π₂) x = act π₁ (act π₂ x)) (x₀ : X) (F : X → M) :
    let orb := Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ act π x₀)
    let stab := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ act σ x₀ = x₀)
    orb.card * stab.card = N.factorial ∧
    ∑ π : Equiv.Perm (Fin N), F (act π x₀) = stab.card • ∑ y ∈ orb, F y := by
  dsimp only
  set orb := Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ act π x₀)
  set stab := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ act σ x₀ = x₀)
  have hfib : ∀ y ∈ orb,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ act π x₀ = y)).card = stab.card := by
    intro y hy; obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun π _ ↦ τ⁻¹ * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hπ ⊢
      rw [hmul, hπ, ← hmul, inv_mul_cancel, hone]
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hσ
      exact ⟨τ * σ, by simp [hmul, hσ], by simp⟩
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin N) ↦ act π x₀)
    (s := Finset.univ) (t := orb) (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  refine ⟨by rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul], ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin N) ↦ act π x₀)
    (s := Finset.univ) (t := orb) (fun π _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ π)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.sum_congr rfl (fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]),
    Finset.sum_const, hfib y hy]

/-- Projection `O_u = 𝒜 O 𝒜` of a labeled operator `O` onto the unlabeled quantum multigraph
Hilbert space. -/
noncomputable def unlabeledOp {N D : ℕ} (O : Module.End ℂ (UndirQuantumSpace N D)) :
    Module.End ℂ (UndirQuantumSpace N D) :=
  antisymProjector * O * antisymProjector

/-- Explicit projector-sandwich formula for `unlabeledOp`. -/
theorem unlabeledOp_def {N D : ℕ} (O : Module.End ℂ (UndirQuantumSpace N D)) :
    unlabeledOp O = antisymProjector * O * antisymProjector := by rfl

/-- Matrix-element identities `⟪x, 𝒜 O 𝒜 y⟫ = ⟪𝒜 x, (𝒜 O 𝒜) (𝒜 y)⟫ = ⟪𝒜 x, O (𝒜 y)⟫` for
`unlabeledOp`. -/
theorem inner_unlabeledOp {N D : ℕ} (O : Module.End ℂ (UndirQuantumSpace N D))
    (x y : UndirQuantumSpace N D) :
    inner ℂ x (unlabeledOp O y) =
        inner ℂ (antisymProjector x) (unlabeledOp O (antisymProjector y)) ∧
      inner ℂ x (unlabeledOp O y) =
        inner ℂ (antisymProjector x) (O (antisymProjector y)) := by
  have h1 : inner ℂ x (unlabeledOp O y) =
      inner ℂ (antisymProjector x) (O (antisymProjector y)) := by
    rw [unlabeledOp, mul_assoc, mul_apply_eq_comp,
      ← inner_antisymProjector_left, mul_apply_eq_comp]
  refine ⟨?_, h1⟩
  rw [h1, unlabeledOp, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp,
    ← mul_apply_eq_comp antisymProjector antisymProjector, antisymProjector_mul_self,
    ← inner_antisymProjector_left, ← mul_apply_eq_comp antisymProjector antisymProjector,
    antisymProjector_mul_self]

/-- Conjugation-averaging formula `𝒜 O 𝒜 = ((1 / N!) ∑_{π ∈ S_N} π_A O π_A⁻¹) 𝒜`. -/
theorem unlabeledOp_eq_avg_mul_antisymProjector {N D : ℕ}
    (O : Module.End ℂ (UndirQuantumSpace N D)) :
    unlabeledOp O =
      (((N.factorial : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin N), antisymPermOp π * O * antisymPermOp π⁻¹) *
      antisymProjector := by
  have hconj (π : Equiv.Perm (Fin N)) :
      antisymPermOp π * O * antisymPermOp π⁻¹ = symPermOp π * O * symPermOp π⁻¹ := by
    rw [antisymPermOp_eq_smul_symPermOp, antisymPermOp_eq_smul_symPermOp, Equiv.Perm.sign_inv]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp_rw [hconj, unlabeledOp, antisymProjector_eq_symProjector]
  nth_rw 1 [symProjector_def]
  simp only [Algebra.smul_mul_assoc, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  nth_rw 1 [← symPermOp_mul_symProjector π⁻¹]
  simp only [mul_assoc]

private theorem exists_permUndirEdge_eq {N : ℕ} (e e' : UndirEdge N) :
    ∃ π : Equiv.Perm (Fin N), permUndirEdge π e = e' := by
  rcases e with ⟨s, hs⟩; rcases e' with ⟨s', hs'⟩
  induction s using Sym2.ind with | _ a b =>
    induction s' using Sym2.ind with | _ c d =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs hs'
      let π₁ : Equiv.Perm (Fin N) := Equiv.swap a c
      have hπ₁a : π₁ a = c := Equiv.swap_apply_left a c
      have hπ₁b_ne : π₁ b ≠ c := fun h ↦ hs (π₁.injective (hπ₁a.trans h.symm))
      let π₂ : Equiv.Perm (Fin N) := Equiv.swap (π₁ b) d
      refine ⟨π₂ * π₁, Subtype.ext ?_⟩
      rw [permUndirEdge_val]
      simp [hπ₁a, Equiv.swap_apply_of_ne_of_ne hπ₁b_ne.symm hs', π₂]

private theorem cancel_orbit_scalar {c s f : ℕ} (hc : 0 < c) (hf : f ≠ 0) (hmul : c * s = f) :
    (f : ℂ)⁻¹ * (s : ℂ) = (c : ℂ)⁻¹ := by
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc)
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf
  have hmulC : (c : ℂ) * (s : ℂ) = (f : ℂ) := by exact_mod_cast hmul
  apply mul_left_cancel₀ hc_ne
  rw [mul_inv_cancel₀ hc_ne, ← mul_assoc, mul_comm (c : ℂ), mul_assoc, hmulC,
    inv_mul_cancel₀ hf_ne]

private theorem avg_edge_family {N D : ℕ} (hN : 2 ≤ N)
    (F : UndirEdge N → Module.End ℂ (UndirQuantumSpace N D)) (e : UndirEdge N) :
    ((N.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin N), F (permUndirEdge π e) =
      ((N.choose 2 : ℂ))⁻¹ • ∑ e' : UndirEdge N, F e' := by
  classical
  obtain ⟨hmul, hsum⟩ := perm_orbit_sum_and_card permUndirEdge permUndirEdge_one permUndirEdge_mul
    e F
  have horb :
      Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ permUndirEdge π e) = Finset.univ := by
    ext e'; simp [exists_permUndirEdge_eq e e']
  rw [horb, Finset.card_univ, card_undirEdge] at hmul
  rw [hsum, horb, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    cancel_orbit_scalar (Nat.choose_pos hN) (Nat.factorial_ne_zero N) hmul]

/-- Single-edge raising operator projection for `2 ≤ N`:
`𝒜 L⁺_e 𝒜 = (1 / C(N, 2)) (∑_{e'} L⁺_{e'}) 𝒜`. -/
theorem unlabeledOp_undirRaise {N D : ℕ} (hN : 2 ≤ N) (e : UndirEdge N) :
    unlabeledOp (D := D) (undirRaise e) =
      ((N.choose 2 : ℂ))⁻¹ • (∑ e' : UndirEdge N, undirRaise e') * antisymProjector := by
  rw [unlabeledOp_eq_avg_mul_antisymProjector]
  simp_rw [antisymPermOp_conj_undirRaise]
  rw [avg_edge_family hN undirRaise e]

/-- Single-edge lowering operator projection for `2 ≤ N`:
`𝒜 L⁻_e 𝒜 = (1 / C(N, 2)) (∑_{e'} L⁻_{e'}) 𝒜`. -/
theorem unlabeledOp_undirLower {N D : ℕ} (hN : 2 ≤ N) (e : UndirEdge N) :
    unlabeledOp (D := D) (undirLower e) =
      ((N.choose 2 : ℂ))⁻¹ • (∑ e' : UndirEdge N, undirLower e') * antisymProjector := by
  rw [unlabeledOp_eq_avg_mul_antisymProjector]
  simp_rw [antisymPermOp_conj_undirLower]
  rw [avg_edge_family hN undirLower e]

private theorem noncommProd_const_one {N D : ℕ} (s : Finset (UndirEdge N))
    (hc : Set.Pairwise ↑s (Function.onFun Commute
      (fun _ : UndirEdge N ↦ (1 : Module.End ℂ (UndirQuantumSpace N D))))) :
    s.noncommProd (fun _ ↦ (1 : Module.End ℂ (UndirQuantumSpace N D))) hc = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finset.noncommProd_empty _ _
  | @insert a t ha ih => rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, one_mul, ih]

private theorem undirGroundState_eq_undirKet_zero (N D : ℕ) [NeZero D] :
    undirGroundState N D = undirKet (fun _ : UndirEdge N ↦ (0 : Fin D)) := by
  have h := undirKet_eq_prod_undirRaise_groundState (fun _ : UndirEdge N ↦ (0 : Fin D))
  simp only [Fin.val_zero, pow_zero] at h
  rwa [noncommProd_const_one] at h

/-- Genuine-carrier counterexample at `N = 3, D = 2` on the projected ground state
`undirGroundState 3 2` showing that `unlabeledOp (undirRaise e)` carries prefactor
`1 / C(3, 2) = 1 / 3` rather than `1 / 3! = 1 / 6`. -/
theorem unlabeledOp_undirRaise_eq656_counterexample :
    let e₀ : UndirEdge 3 := ⟨s(0, 1), by decide⟩
    antisymProjector (undirGroundState 3 2) = undirGroundState 3 2 ∧
    unlabeledOp (undirRaise e₀) (undirGroundState 3 2) ≠
      (((3).factorial : ℂ))⁻¹ •
        (∑ e' : UndirEdge 3, undirRaise e') (undirGroundState 3 2) := by
  classical
  dsimp only
  let e₀ : UndirEdge 3 := ⟨s(0, 1), by decide⟩
  have hgs_proj : antisymProjector (undirGroundState 3 2) = undirGroundState 3 2 := by
    rw [antisymProjector_eq_symProjector, symProjector_def]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply,
      symPermOp_undirGroundState, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num [Nat.factorial]
  refine ⟨hgs_proj, fun heq ↦ ?_⟩
  rw [unlabeledOp_undirRaise (by decide) e₀, mul_apply_eq_comp, hgs_proj] at heq
  let target : UndirMultigraphConfig 3 2 := Function.update (fun _ ↦ 0) e₀ 1
  have heval := congrArg (fun v : UndirQuantumSpace 3 2 ↦ v.ofLp target) heq
  rw [undirGroundState_eq_undirKet_zero] at heval
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, undirRaise_undirKet, Fin.val_zero,
    zero_add, Nat.one_lt_ofNat, ↓reduceDIte, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    undirKet_ofLp, smul_eq_mul] at heval
  have h1 : (⟨1, Nat.one_lt_ofNat⟩ : Fin 2) = 1 := rfl
  simp only [h1] at heval
  have hsum1 : (∑ x : UndirEdge 3,
      if target = Function.update (fun _ ↦ 0) x 1 then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single e₀]
    · simp [target]
    · intro x _ hx
      have hne : target ≠ Function.update (fun _ ↦ 0) x 1 := fun h ↦ by
        have hx1 := congrFun h x; simp [target, hx] at hx1
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    · intro h; exact (h (Finset.mem_univ e₀)).elim
  rw [hsum1] at heval
  norm_num [Nat.choose, Nat.factorial] at heval

private theorem antisymPermOp_conj_noncommProd {N D : ℕ} [DecidableEq (UndirEdge N)]
    (π : Equiv.Perm (Fin N)) (f : UndirEdge N → Module.End ℂ (UndirQuantumSpace N D))
    (hcomm : ∀ a b, Commute (f a) (f b))
    (hcov : ∀ e, antisymPermOp π * f e * antisymPermOp π⁻¹ = f (permUndirEdge π e))
    (E_g : Finset (UndirEdge N)) :
    antisymPermOp π * E_g.noncommProd f (fun a _ b _ _ ↦ hcomm a b) * antisymPermOp π⁻¹ =
      (E_g.image (permUndirEdge π)).noncommProd f (fun a _ b _ _ ↦ hcomm a b) := by
  have hf : ∀ s' : Finset (UndirEdge N), Set.Pairwise ↑s' (Function.onFun Commute f) :=
    fun _ a _ b _ _ ↦ hcomm a b
  change antisymPermOp π * E_g.noncommProd f (hf E_g) * antisymPermOp π⁻¹ =
    (E_g.image (permUndirEdge π)).noncommProd f (hf (E_g.image (permUndirEdge π)))
  have hinj : Function.Injective (permUndirEdge π : UndirEdge N → UndirEdge N) :=
    fun e₁ e₂ h ↦ by simpa using congrArg (permUndirEdge π⁻¹) h
  induction E_g using Finset.induction_on with
  | empty =>
    rw [Finset.image_empty, Finset.noncommProd_empty, mul_one, ← antisymPermOp_mul,
      mul_inv_cancel, antisymPermOp_one]
  | @insert a s ha ih =>
    have ha_img : permUndirEdge π a ∉ s.image (permUndirEdge π) := by simp [hinj.eq_iff, ha]
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.image_insert,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha_img, ← ih, ← hcov]
    have hinv :
        (antisymPermOp π⁻¹ : Module.End ℂ (UndirQuantumSpace N D)) * antisymPermOp π = 1 := by
      rw [← antisymPermOp_mul, inv_mul_cancel, antisymPermOp_one]
    calc
      antisymPermOp π * (f a * s.noncommProd f (hf s)) * antisymPermOp π⁻¹
          = antisymPermOp π * f a * (antisymPermOp π⁻¹ * antisymPermOp π) *
              s.noncommProd f (hf s) * antisymPermOp π⁻¹ := by
            rw [hinv, mul_one]; simp only [mul_assoc]
      _ = (antisymPermOp π * f a * antisymPermOp π⁻¹) *
            (antisymPermOp π * s.noncommProd f (hf s) * antisymPermOp π⁻¹) := by
            simp only [mul_assoc]

/-- `S_N`-conjugation covariance of `subgraphRaise`: `π_A L⁺_E π_A⁻¹ = L⁺_{π(E)}`. -/
theorem antisymPermOp_conj_subgraphRaise {N D : ℕ} (π : Equiv.Perm (Fin N))
    (E_g : Finset (UndirEdge N)) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * subgraphRaise E_g *
      antisymPermOp π⁻¹ = subgraphRaise (E_g.image (permUndirEdge π)) := by
  classical
  rw [subgraphRaise_def, subgraphRaise_def]
  exact antisymPermOp_conj_noncommProd π undirRaise commute_undirRaise
    (antisymPermOp_conj_undirRaise π) E_g

/-- `S_N`-conjugation covariance of `subgraphLower`: `π_A L⁻_E π_A⁻¹ = L⁻_{π(E)}`. -/
theorem antisymPermOp_conj_subgraphLower {N D : ℕ} (π : Equiv.Perm (Fin N))
    (E_g : Finset (UndirEdge N)) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * subgraphLower E_g *
      antisymPermOp π⁻¹ = subgraphLower (E_g.image (permUndirEdge π)) := by
  classical
  rw [subgraphLower_def, subgraphLower_def]
  exact antisymPermOp_conj_noncommProd π undirLower commute_undirLower
    (antisymPermOp_conj_undirLower π) E_g

private theorem image_permUndirEdge_simpleGraphUndirEdges {N : ℕ} (π : Equiv.Perm (Fin N))
    (g : SimpleGraph (Fin N)) :
    (simpleGraphUndirEdges g).image (permUndirEdge π) =
      simpleGraphUndirEdges (permSimpleGraph π g) := by
  classical
  ext e; simp only [Finset.mem_image, mem_simpleGraphUndirEdges]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [permUndirEdge_val]; rcases e' with ⟨s, _⟩
    induction s using Sym2.ind with | _ a b =>
      change s(π a, π b) ∈ (permSimpleGraph π g).edgeSet
      rw [SimpleGraph.mem_edgeSet] at he' ⊢; rw [permSimpleGraph_adj]; simpa using he'
  · intro he
    refine ⟨permUndirEdge π⁻¹ e, ?_, permUndirEdge_mul_inv π e⟩
    rw [permUndirEdge_val]; rcases e with ⟨s, _⟩
    induction s using Sym2.ind with | _ a b =>
      change s(π⁻¹ a, π⁻¹ b) ∈ g.edgeSet
      rw [SimpleGraph.mem_edgeSet] at he ⊢; rwa [permSimpleGraph_adj] at he

private theorem avg_simpleGraph_family {N D : ℕ}
    (F : SimpleGraph (Fin N) → Module.End ℂ (UndirQuantumSpace N D)) (g : SimpleGraph (Fin N)) :
    ((N.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin N), F (permSimpleGraph π g) =
      ((Nat.card (simpleGraphAutSubgroup g) : ℂ) / (N.factorial : ℂ)) •
        ∑ g' ∈ graphLabelings g, F g' := by
  classical
  have h :=
    (perm_orbit_sum_and_card permSimpleGraph permSimpleGraph_one permSimpleGraph_mul g F).2
  have horb : Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ permSimpleGraph π g) =
      graphLabelings g := by ext h'; simp
  have hstab : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permSimpleGraph σ g = g)).card =
      Nat.card (simpleGraphAutSubgroup g) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (mem_simpleGraphAutSubgroup g σ).mpr hσ⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (mem_simpleGraphAutSubgroup g σ).mp hσ⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [h, horb, hstab, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_eq_div]

/-- Subgraph raising operator projection onto the unlabeled Hilbert space:
`𝒜 L⁺_g 𝒜 = (|Γ(g)| / N!) (∑_{g' ∈ ℒ(g)} L⁺_{g'}) 𝒜`. -/
theorem unlabeledOp_subgraphRaise {N D : ℕ} (g : SimpleGraph (Fin N)) :
    unlabeledOp (D := D) (subgraphRaise (simpleGraphUndirEdges g)) =
      ((Nat.card (simpleGraphAutSubgroup g) : ℂ) / (N.factorial : ℂ)) •
        (∑ g' ∈ graphLabelings g, subgraphRaise (simpleGraphUndirEdges g')) *
          antisymProjector := by
  rw [unlabeledOp_eq_avg_mul_antisymProjector]
  simp_rw [antisymPermOp_conj_subgraphRaise, image_permUndirEdge_simpleGraphUndirEdges]
  rw [avg_simpleGraph_family (fun h ↦ subgraphRaise (simpleGraphUndirEdges h)) g]

/-- Subgraph lowering operator projection onto the unlabeled Hilbert space:
`𝒜 L⁻_g 𝒜 = (|Γ(g)| / N!) (∑_{g' ∈ ℒ(g)} L⁻_{g'}) 𝒜`. -/
theorem unlabeledOp_subgraphLower {N D : ℕ} (g : SimpleGraph (Fin N)) :
    unlabeledOp (D := D) (subgraphLower (simpleGraphUndirEdges g)) =
      ((Nat.card (simpleGraphAutSubgroup g) : ℂ) / (N.factorial : ℂ)) •
        (∑ g' ∈ graphLabelings g, subgraphLower (simpleGraphUndirEdges g')) *
          antisymProjector := by
  rw [unlabeledOp_eq_avg_mul_antisymProjector]
  simp_rw [antisymPermOp_conj_subgraphLower, image_permUndirEdge_simpleGraphUndirEdges]
  rw [avg_simpleGraph_family (fun h ↦ subgraphLower (simpleGraphUndirEdges h)) g]

/-- Absence of local vertex operators: for `1 ≤ N` and any `S_N`-covariant vertex-indexed operator
family `O : Fin N → Module.End ℂ (UndirQuantumSpace N D)`, projecting `O i` produces the global
vertex average `(1 / N) (∑_j O_j) 𝒜`. -/
theorem unlabeledOp_vertexFamily {N D : ℕ} (hN : 1 ≤ N)
    (O : Fin N → Module.End ℂ (UndirQuantumSpace N D))
    (hcov : ∀ (π : Equiv.Perm (Fin N)) (j : Fin N),
      antisymPermOp π * O j * antisymPermOp π⁻¹ = O (π j))
    (i : Fin N) :
    unlabeledOp (O i) = ((N : ℂ))⁻¹ • (∑ j : Fin N, O j) * antisymProjector := by
  rw [unlabeledOp_eq_avg_mul_antisymProjector]
  simp_rw [hcov]
  congr 1
  obtain ⟨hmul, hsum⟩ := perm_orbit_sum_and_card (fun (π : Equiv.Perm (Fin N)) (j : Fin N) ↦ π j)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) i O
  have horb : Finset.univ.image (fun π : Equiv.Perm (Fin N) ↦ π i) = Finset.univ := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩
  rw [horb, Finset.card_univ, Fintype.card_fin] at hmul
  rw [hsum, horb, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    cancel_orbit_scalar hN (Nat.factorial_ne_zero N) hmul]

/-- Vertex degree operator `deg^k_i = ∑_{e ∋ i} ℐ^k_e` counting edges incident to vertex `i` in
single-particle state `|k⟩`. -/
noncomputable def vertexDegreeOp {N D : ℕ} (k : Fin D) (i : Fin N) :
    Module.End ℂ (UndirQuantumSpace N D) := by
  classical exact ∑ e ∈ Finset.univ.filter (fun e : UndirEdge N ↦ i ∈ e.1), edgeIndicator k e

/-- Explicit sum formula for `vertexDegreeOp`. -/
theorem vertexDegreeOp_def {N D : ℕ} (k : Fin D) (i : Fin N) :
    vertexDegreeOp (D := D) k i =
      ∑ e ∈ (by classical exact Finset.univ.filter (fun e : UndirEdge N ↦ i ∈ e.1)),
        edgeIndicator k e := by classical rfl

/-- Eigenvalue action of `vertexDegreeOp k i` on `|c⟩`: counts incident edges in `G_k`. -/
@[simp]
theorem vertexDegreeOp_undirKet {N D : ℕ} (k : Fin D) (i : Fin N)
    (c : UndirMultigraphConfig N D) :
    vertexDegreeOp k i (undirKet c) =
      ((((occupationSets c).part k).filter (fun e ↦ i ∈ e.1)).card : ℂ) • undirKet c := by
  classical
  simp only [vertexDegreeOp, LinearMap.sum_apply, edgeIndicator_undirKet, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 3; ext e; simp [Finset.mem_filter, and_comm]

/-- `S_N`-conjugation covariance of `edgeIndicator`: `π_A ℐ^k_e π_A⁻¹ = ℐ^k_{π(e)}`. -/
theorem antisymPermOp_conj_edgeIndicator {N D : ℕ} (π : Equiv.Perm (Fin N)) (k : Fin D)
    (e : UndirEdge N) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * edgeIndicator k e *
      antisymPermOp π⁻¹ = edgeIndicator k (permUndirEdge π e) := by
  refine undirQuantumSpace_ext_ket _ _ fun b ↦ ?_
  have hsgn : (((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp only [mul_apply_eq_comp, antisymPermOp_undirKet, map_smul, edgeIndicator_undirKet,
    permUndirConfig_apply, inv_inv]
  by_cases h : b (permUndirEdge π e) = k
  · simp only [h, ↓reduceIte, antisymPermOp_undirKet, smul_smul]
    rw [mul_comm (((Equiv.Perm.sign π⁻¹ : ℤ) : ℂ)), hsgn, one_smul]
    congr 1; ext e'; simp [permUndirConfig_apply, ← permUndirEdge_mul]
  · simp [h]

/-- `S_N`-conjugation covariance of `vertexDegreeOp`: `π_A deg^k_i π_A⁻¹ = deg^k_{π(i)}`. -/
theorem antisymPermOp_conj_vertexDegreeOp {N D : ℕ} (π : Equiv.Perm (Fin N)) (k : Fin D)
    (i : Fin N) :
    (antisymPermOp π : Module.End ℂ (UndirQuantumSpace N D)) * vertexDegreeOp k i *
      antisymPermOp π⁻¹ = vertexDegreeOp k (π i) := by
  classical
  simp only [vertexDegreeOp, Finset.mul_sum, Finset.sum_mul, antisymPermOp_conj_edgeIndicator]
  refine Finset.sum_bij (fun e _ ↦ permUndirEdge π e) ?_
    (fun e₁ _ e₂ _ h ↦ by simpa using congrArg (permUndirEdge π⁻¹) h) ?_ (fun _ _ ↦ rfl)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [permUndirEdge_val, Sym2.mem_map]; exact ⟨i, he, rfl⟩
  · intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    refine ⟨permUndirEdge π⁻¹ e', ?_, permUndirEdge_mul_inv π e'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permUndirEdge_val, Sym2.mem_map]
    exact ⟨π i, he', by simp⟩

/-- Unlabeled projection of `vertexDegreeOp`: for `1 ≤ N`,
`𝒜 deg^k_i 𝒜 = (1 / N) (∑_j deg^k_j) 𝒜`. -/
theorem unlabeledOp_vertexDegreeOp {N D : ℕ} (hN : 1 ≤ N) (k : Fin D) (i : Fin N) :
    unlabeledOp (D := D) (vertexDegreeOp k i) =
      ((N : ℂ))⁻¹ • (∑ j : Fin N, vertexDegreeOp k j) * antisymProjector :=
  unlabeledOp_vertexFamily hN (vertexDegreeOp k)
    (fun π j ↦ antisymPermOp_conj_vertexDegreeOp π k j) i

/-- Handshaking operator identity: summing `vertexDegreeOp k i` over all vertices yields twice
`edgeNumberOp k`. -/
theorem sum_vertexDegreeOp_eq_two_smul_edgeNumberOp {N D : ℕ} (k : Fin D) :
    ∑ i : Fin N, vertexDegreeOp (D := D) k i = (2 : ℂ) • edgeNumberOp k := by
  classical
  simp only [vertexDegreeOp, edgeNumberOp_def, Finset.smul_sum]
  have hswap : (∑ i : Fin N,
      ∑ e ∈ Finset.univ.filter (fun e : UndirEdge N ↦ i ∈ e.1), edgeIndicator (D := D) k e) =
      ∑ e : UndirEdge N,
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ∈ e.1), edgeIndicator (D := D) k e := by
    simp only [Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hcard : (Finset.univ.filter (fun i : Fin N ↦ i ∈ e.1)).card = 2 := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      have hset : Finset.univ.filter (fun i : Fin N ↦ i ∈ s(a, b)) = {a, b} := by
        ext i; simp [Sym2.mem_iff]
      rw [hset, Finset.card_pair hs]
  rw [hcard, Nat.cast_ofNat]

/-- Star/triangle configuration `|{01, 12, 13}, ∅, {02, 03, 23}⟩` on `N = 4, D = 3` (star centered
at vertex `1 : Fin 4` in state `0`, complementary triangle in state `2`). -/
def fig5StarConfig : UndirMultigraphConfig 4 3 :=
  fun e ↦ if (1 : Fin 4) ∈ e.1 then 0 else 2

/-- Star/triangle vertex-averaging benchmark on `N = 4, D = 3`: in state `0`, `vertexDegreeOp`
has eigenvalue `3` at center vertex `1` and eigenvalue `1` at leaf vertices `0, 2, 3`, whereas its
unlabeled counterpart `unlabeledOp (vertexDegreeOp 0 i)` acts on the nonzero projected state
`antisymProjector (undirKet fig5StarConfig)` with uniform average eigenvalue `3 / 2`. -/
theorem fig5_star_degree_benchmark :
    vertexDegreeOp 0 1 (undirKet fig5StarConfig) = (3 : ℂ) • undirKet fig5StarConfig ∧
    vertexDegreeOp 0 0 (undirKet fig5StarConfig) = (1 : ℂ) • undirKet fig5StarConfig ∧
    vertexDegreeOp 0 2 (undirKet fig5StarConfig) = (1 : ℂ) • undirKet fig5StarConfig ∧
    vertexDegreeOp 0 3 (undirKet fig5StarConfig) = (1 : ℂ) • undirKet fig5StarConfig ∧
    antisymProjector (undirKet fig5StarConfig) ≠ 0 ∧
    ∀ i : Fin 4,
      unlabeledOp (vertexDegreeOp 0 i) (antisymProjector (undirKet fig5StarConfig)) =
        (3 / 2 : ℂ) • antisymProjector (undirKet fig5StarConfig) := by
  classical
  have hp0 (v : Fin 4) :
      (((occupationSets fig5StarConfig).part 0).filter (fun e ↦ v ∈ e.1)).card =
        (Finset.univ.filter (fun e : UndirEdge 4 ↦ fig5StarConfig e = 0 ∧ v ∈ e.1)).card := by
    congr 1; ext e; simp
  have hc1 : (((occupationSets fig5StarConfig).part 0).filter (fun e ↦ (1 : Fin 4) ∈ e.1)).card =
      3 := by rw [hp0]; decide
  have hc0 : (((occupationSets fig5StarConfig).part 0).filter (fun e ↦ (0 : Fin 4) ∈ e.1)).card =
      1 := by rw [hp0]; decide
  have hc2 : (((occupationSets fig5StarConfig).part 0).filter (fun e ↦ (2 : Fin 4) ∈ e.1)).card =
      1 := by rw [hp0]; decide
  have hc3 : (((occupationSets fig5StarConfig).part 0).filter (fun e ↦ (3 : Fin 4) ∈ e.1)).card =
      1 := by rw [hp0]; decide
  refine ⟨by simp [hc1], by simp [hc0], by simp [hc2], by simp [hc3],
    antisymProjector_undirKet_ne_zero fig5StarConfig, fun i ↦ ?_⟩
  rw [unlabeledOp_vertexDegreeOp (by decide) 0 i, sum_vertexDegreeOp_eq_two_smul_edgeNumberOp,
    smul_smul, mul_apply_eq_comp, ← mul_apply_eq_comp antisymProjector antisymProjector,
    antisymProjector_mul_self]
  have hcomm : edgeNumberOp 0 (antisymProjector (undirKet fig5StarConfig)) =
      (3 : ℂ) • antisymProjector (undirKet fig5StarConfig) := by
    rw [antisymProjector_eq_symProjector, symProjector_def]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      symPermOp_undirKet, edgeNumberOp_undirKet, card_part_occupationSets_permUndirConfig]
    have hcard3 : ((occupationSets fig5StarConfig).part 0).card = 3 := by
      have hp : (occupationSets fig5StarConfig).part 0 =
          Finset.univ.filter (fun e : UndirEdge 4 ↦ fig5StarConfig e = 0) := by ext e; simp
      rw [hp]; decide
    rw [hcard3, Nat.cast_ofNat, ← Finset.smul_sum, smul_comm]
  simp only [LinearMap.smul_apply, hcomm, smul_smul]
  norm_num

end Papers.arxiv_2509_08296
