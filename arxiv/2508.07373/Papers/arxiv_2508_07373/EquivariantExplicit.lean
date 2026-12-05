module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07373.EquivariantGraph

/-!
# Explicit Determinant Formula for the Equivariant Ihara Zeta Function

Formalizes §4.5 and Example 4.7 of Gambheera and Vallières
(`arXiv:2508.07373v1`) under standard Lean axioms: directed adjacency counts $a_w(w')$ and their
$G$-equivariance, the $K[G]$-linear coefficient functionals $\ell_w : C_0(Y) \to K[G]$, the orbit
decomposition of the equivariant adjacency operator $\mathcal{A}$, the idempotent direct-sum model
$\widetilde{C}_0(Y) = \prod_{v \in V_X} K[G] e_{G_v}$ and its commuting operators, the idempotent
absorption identities for $\ell_w$, the explicit $g \times g$ determinant formula
$\eta_Y(u) = \det(\mathbf{I} - \mathbf{A} u + \mathbf{Q} u^2)$, and the cyclic-order-four branched
cover example.

## Main declarations

- `adjCount`, `adjCount_smul`, `adjCount_smul_same`: directed edge count $a_w(w')$ from $w'$ to
  $w$ and its $G$-equivariance.
- `ellMap`, `dec_adj`: $K[G]$-linear coefficient morphisms $\ell_w : C_0(Y) \to K[G]$ and orbit
  expansion $\mathcal{A}(D) = \sum_{v \in V_X} \ell_{w_v}(D) w_v$.
- `TildeChain0`, `equivChain0EquivTilde`, `tildeValencyOp`, `tildeAdjOp`, `tildeQOp`,
  `tildeDeltaPoly`: idempotent model $\widetilde{C}_0(Y)$ and operator conjugation diagrams.
- `ellMap_mul_subgroupIdem`, `ellMap_permBasisVec_mul_subgroupIdem`, `sim_for`: idempotent
  absorption identities $\ell_i(D) e_i = \ell_i(D)$ and $\ell_i(w_j) e_j = \ell_i(w_j)$.
- `equivAdjMatrix`, `equivDegMatrix`, `equivQMatrix`, `equivDeltaMatrix`, `equi_exp`: explicit
  equivariant matrices $\mathbf{A}, \mathbf{D}, \mathbf{Q}$ and determinant formula for
  $\eta_Y(u)$.
- `ex11BaseGraph`, `ex11Group`, `ex11Subgroups`, `ex11Voltage`, `ex11Graph`, `ex11_card_vertices`,
  `ex11_card_geomEdges`, `ex11_equivEta`: concrete $\mathbb{Z}/4\mathbb{Z}$ voltage graph example.

## Source correspondence

- §4.5, Equation `(4.5)`: `adjCount`,
  `adjCount_smul`, `adjCount_smul_same`, `ellMap`.
- Proposition 4.4: `dec_adj`.
- Equation `(4.6)` and commutative diagrams: `TildeChain0`,
  `equivChain0EquivTilde`, `tildeAdjOp_comm`, `tildeValencyOp_comm`.
- Lemma 4.5: `sim_for`, `ellMap_mul_subgroupIdem`,
  `ellMap_permBasisVec_mul_subgroupIdem`.
- Theorem 4.6: `equivAdjMatrix`, `equivDegMatrix`, `equivQMatrix`,
  `equi_exp`.
- Example 4.7: `ex11BaseGraph`, `ex11Graph`, `ex11_equivAdjMatrix`,
  `ex11_equivQMatrix`, `ex11_equivEta`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ModulePowerSeries
noncomputable section
open Finset Polynomial PowerSeries TauCeti TauCeti.SerreGraph

/-! ### Directed Adjacency Counts and Equivariance -/

section AdjCount
variable (Y : SerreGraph) [Fintype Y.E] [DecidableEq Y.V]

/-- Directed adjacency count `a_w(w') = |{ε ∈ 𝐄_Y : o(ε) = w' ∧ t(ε) = w}|` from `w'` to `w`. -/
def adjCount (w w' : Y.V) : ℕ :=
  (Finset.univ.filter fun e : Y.E ↦ Y.src e = w' ∧ Y.tgt e = w).card

/-- Unfolding equation for `adjCount`. -/
theorem adjCount_def (w w' : Y.V) :
    adjCount Y w w' = (Finset.univ.filter fun e : Y.E ↦ Y.src e = w' ∧ Y.tgt e = w).card := by
  unfold adjCount; rfl

/-- Connection between `adjCount` and `adjMatrix`. -/
theorem adjMatrix_apply_eq_adjCount (R : Type*) [CommRing R] (w w' : Y.V) :
    adjMatrix Y R w w' = (adjCount Y w w' : R) := by rw [adjMatrix_apply, adjCount_def]

variable {Y}

/-- Simultaneous `G`-invariance `a_{σ • w}(σ • w') = a_w(w')` of directed adjacency counts. -/
@[simp] theorem adjCount_smul_same {G : Type*} [Group G] [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] (σ : G) (w w' : Y.V) :
    adjCount Y (σ • w) (σ • w') = adjCount Y w w' := by
  rw [adjCount_def, adjCount_def]
  refine Finset.card_bij (fun e _ ↦ σ⁻¹ • e) ?_ ?_ ?_
  · intro e he; obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [serre_src_smul, hs, inv_smul_smul], by rw [serre_tgt_smul, ht, inv_smul_smul]⟩
  · intro _ _ _ _ h; simpa using congrArg (σ • ·) h
  · intro e he; obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp he
    exact ⟨σ • e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [serre_src_smul, hs], by rw [serre_tgt_smul, ht]⟩, inv_smul_smul σ e⟩

/-- Equation `(4.5)`: `a_w(σ • w') = a_{σ⁻¹ • w}(w')`. -/
theorem adjCount_smul {G : Type*} [Group G] [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] (σ : G) (w w' : Y.V) :
    adjCount Y w (σ • w') = adjCount Y (σ⁻¹ • w) w' := by
  have h := adjCount_smul_same σ (σ⁻¹ • w) w'; rwa [smul_inv_smul] at h

end AdjCount

/-! ### Coefficient Morphisms $\ell_w$ and Decomposition of $\mathcal{A}$ -/

private lemma subgroupIdem_smul_permBasisVec {K G : Type*} [Field K] [CharZero K]
    [Group G] [Fintype G] {T : Type*} [MulAction G T] (w : T) :
    subgroupIdem K (MulAction.stabilizer G w) • permBasisVec K G w = permBasisVec K G w := by
  classical
  let _ := Fintype.ofFinite (MulAction.stabilizer G w)
  have hH : (Nat.card (MulAction.stabilizer G w) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def, smul_assoc,
    Finset.sum_smul]
  have hterm (h : MulAction.stabilizer G w) :
      ((1 : G →* K) (h : G) • MonoidAlgebra.of K G (h : G)) • permBasisVec K G w =
        permBasisVec K G w := by
    simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, single_smul_permBasisVec,
      MulAction.mem_stabilizer_iff.mp h.2]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hH, one_smul]

section EllMapDef
variable (K G : Type*) [Field K] [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [Fintype Y.E] [DecidableEq Y.V]

/-- `K[G]`-linear coefficient morphism `ℓ_w : C₀(Y) →ₗ[K[G]] K[G]` sending a vertex `w'` to
`|G_w|⁻¹ ∑_{σ ∈ G} a_w(σ • w') σ⁻¹`. -/
def ellMap (w : Y.V) : EquivChain0 K G Y →ₗ[MonoidAlgebra K G] MonoidAlgebra K G := by
  let term (w' : Y.V) : MonoidAlgebra K G :=
    (Nat.card (MulAction.stabilizer G w) : K)⁻¹ •
      ∑ σ : G, (adjCount Y w (σ • w') : K) • MonoidAlgebra.single σ⁻¹ (1 : K)
  let fK : EquivChain0 K G Y →ₗ[K] MonoidAlgebra K G := (permModuleBasis K G Y.V).constr K term
  refine { toFun := fK, map_add' := fK.map_add, map_smul' := ?_ }
  intro r x; change fK (r • x) = r * fK x
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ => rw [add_smul, map_add, h₁, h₂, add_mul]
  | single τ c =>
    have hsc : MonoidAlgebra.single τ c = c • MonoidAlgebra.single τ (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc, smul_assoc, map_smul, smul_mul_assoc]; congr 1
    let actM : EquivChain0 K G Y →ₗ[K] EquivChain0 K G Y :=
      { toFun := (MonoidAlgebra.single τ (1 : K) • ·), map_add' := smul_add _,
        map_smul' := fun a y ↦ smul_comm _ a y }
    let actR : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
      { toFun := (MonoidAlgebra.single τ (1 : K) * ·), map_add' := mul_add _,
        map_smul' := fun a y ↦ mul_smul_comm a _ y }
    suffices fK.comp actM = actR.comp fK from DFunLike.congr_fun this x
    refine (permModuleBasis K G Y.V).ext fun w' ↦ ?_
    simp only [LinearMap.comp_apply, actM, actR, LinearMap.coe_mk, AddHom.coe_mk,
      permModuleBasis_apply, single_smul_permBasisVec, one_smul]
    rw [← permModuleBasis_apply (K := K) (G := G) (τ • w'),
      ← permModuleBasis_apply (K := K) (G := G) w',
      (permModuleBasis K G Y.V).constr_basis K term, (permModuleBasis K G Y.V).constr_basis K term]
    dsimp only [term]; rw [mul_smul_comm, Finset.mul_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
    change (adjCount Y w (σ • (τ • w')) : K) • MonoidAlgebra.single σ⁻¹ (1 : K) =
      MonoidAlgebra.single τ (1 : K) *
        ((adjCount Y w ((σ * τ) • w') : K) • MonoidAlgebra.single (σ * τ)⁻¹ (1 : K))
    rw [← mul_smul, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
    have hinv : τ * (σ * τ)⁻¹ = σ⁻¹ := by group
    rw [hinv]

/-- Evaluation of `ellMap K G Y w` on a basis vertex `permBasisVec K G w'`. -/
@[simp] theorem ellMap_permBasisVec (w w' : Y.V) :
    ellMap K G Y w (permBasisVec K G w') =
      (Nat.card (MulAction.stabilizer G w) : K)⁻¹ •
        ∑ σ : G, (adjCount Y w (σ • w') : K) • MonoidAlgebra.single σ⁻¹ (1 : K) := by
  unfold ellMap
  change (permModuleBasis K G Y.V).constr K _ (permModuleBasis K G Y.V w') = _
  exact (permModuleBasis K G Y.V).constr_basis K _ w'

/-- Right multiplication by `e_{G_{w'}}` fixes `ellMap K G Y w [w']` (`ℓ_i(w_j) e_j = ℓ_i(w_j)`). -/
theorem ellMap_permBasisVec_mul_subgroupIdem [CharZero K] (w w' : Y.V) :
    ellMap K G Y w (permBasisVec K G w') * subgroupIdem K (MulAction.stabilizer G w') =
      ellMap K G Y w (permBasisVec K G w') := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, subgroupIdem_smul_permBasisVec]

end EllMapDef

section EllMapProps
variable (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
  [Fintype Y.E] [DecidableEq Y.V]

/-- Proposition 4.4: for any orbit-representative section `rep : V_X → V_Y`,
`𝓐(D) = ∑_{v ∈ V_X} ℓ_{rep v}(D) • [rep v]` for every `D ∈ C₀(Y)`. -/
theorem dec_adj [ActsWithoutInversion G Y] [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    (D : EquivChain0 K G Y) :
    equivAdjOp K G Y D =
      ∑ v : (quotientGraph G Y).V, ellMap K G Y (rep v) D • permBasisVec K G (rep v) := by
  classical
  let qV (u : Y.V) : (quotientGraph G Y).V := Quotient.mk (MulAction.orbitRel G Y.V) u
  let rhs : EquivChain0 K G Y →ₗ[K] EquivChain0 K G Y :=
    { toFun := fun x ↦
        ∑ v : (quotientGraph G Y).V, ellMap K G Y (rep v) x • permBasisVec K G (rep v)
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← algebraMap_smul (MonoidAlgebra K G) c x, map_smul, smul_assoc, algebraMap_smul] }
  suffices ((equivAdjOp K G Y).restrictScalars K) = rhs from DFunLike.congr_fun this D
  refine (permModuleBasis K G Y.V).ext fun w ↦ ?_
  simp only [LinearMap.restrictScalars_apply, permModuleBasis_apply, equivAdjOp_permBasisVec, rhs,
    LinearMap.coe_mk, AddHom.coe_mk, ellMap_permBasisVec]
  have hv_sum (v : (quotientGraph G Y).V) :
      ((Nat.card (MulAction.stabilizer G (rep v)) : K)⁻¹ •
          ∑ σ : G, (adjCount Y (rep v) (σ • w) : K) • MonoidAlgebra.single σ⁻¹ (1 : K)) •
        permBasisVec K G (rep v) =
      ∑ e ∈ outgoingDarts Y w,
        if qV (Y.tgt e) = v then permBasisVec K G (Y.tgt e) else 0 := by
    rw [smul_assoc, Finset.sum_smul, Finset.smul_sum]
    have hσ_eq (σ : G) :
        ((adjCount Y (rep v) (σ • w) : K) • MonoidAlgebra.single σ⁻¹ (1 : K)) •
          permBasisVec K G (rep v) =
        ∑ e ∈ outgoingDarts Y w,
          if σ • Y.tgt e = rep v then permBasisVec K G (Y.tgt e) else 0 := by
      rw [smul_assoc, single_smul_permBasisVec, one_smul, adjCount_smul, adjCount_def,
        ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun e : Y.E ↦ Y.src e = w ∧ Y.tgt e = σ⁻¹ • rep v) =
          (outgoingDarts Y w).filter (fun e ↦ σ • Y.tgt e = rep v) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_outgoingDarts]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ by rw [h, smul_inv_smul], fun h ↦ by rw [← h, inv_smul_smul]⟩
      have hcongr : (∑ e ∈ (outgoingDarts Y w).filter (fun e ↦ σ • Y.tgt e = rep v),
            permBasisVec K G (Y.tgt e)) =
          ∑ _e ∈ (outgoingDarts Y w).filter (fun e ↦ σ • Y.tgt e = rep v),
            permBasisVec K G (σ⁻¹ • rep v) :=
        Finset.sum_congr rfl fun e he ↦ by rw [← (Finset.mem_filter.mp he).2, inv_smul_smul]
      rw [hfilt, hcongr, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    simp_rw [hσ_eq, ← Finset.smul_sum]; rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hm : qV (Y.tgt e) = v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      have horb : Quotient.mk (MulAction.orbitRel G Y.V) (Y.tgt e) =
          Quotient.mk (MulAction.orbitRel G Y.V) (rep v) := hm.trans (hrep v).symm
      obtain ⟨g₀, hg₀⟩ := Quotient.exact horb
      change g₀ • rep v = Y.tgt e at hg₀
      rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K]
      have hcard : (Finset.univ.filter fun σ : G ↦ σ • Y.tgt e = rep v).card =
          Nat.card (MulAction.stabilizer G (rep v)) := by
        let _ := Fintype.ofFinite (MulAction.stabilizer G (rep v))
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; symm
        refine Finset.card_bij (fun (h : MulAction.stabilizer G (rep v)) _ ↦ (h : G) * g₀⁻¹)
          ?_ ?_ ?_
        · intro h _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hg₀, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp h.2]
        · intro _ _ _ _ heq; exact Subtype.ext (mul_right_cancel heq)
        · intro σ hσ
          have hσ' : (σ * g₀) • rep v = rep v := by
            rw [mul_smul, hg₀, (Finset.mem_filter.mp hσ).2]
          exact ⟨⟨σ * g₀, MulAction.mem_stabilizer_iff.mpr hσ'⟩, Finset.mem_univ _,
            mul_inv_cancel_right σ g₀⟩
      rw [hcard, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hnone : ∀ σ : G, σ • Y.tgt e ≠ rep v := fun σ hσ ↦ hm <| by
        have hq : qV (Y.tgt e) = Quotient.mk (MulAction.orbitRel G Y.V) (rep v) :=
          Quotient.sound (s := MulAction.orbitRel G Y.V)
            ⟨σ⁻¹, by change σ⁻¹ • rep v = Y.tgt e; rw [← hσ, inv_smul_smul]⟩
        exact hq.trans (hrep v)
      simp [hnone]
  simp_rw [hv_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]

/-- Right multiplication by `e_{G_w}` fixes `ellMap K G Y w D` (`ℓ_i(D) e_i = ℓ_i(D)`). -/
theorem ellMap_mul_subgroupIdem (w : Y.V) (D : EquivChain0 K G Y) :
    ellMap K G Y w D * subgroupIdem K (MulAction.stabilizer G w) = ellMap K G Y w D := by
  let lhs : EquivChain0 K G Y →ₗ[K] MonoidAlgebra K G :=
    { toFun := fun x ↦ ellMap K G Y w x * subgroupIdem K (MulAction.stabilizer G w)
      map_add' := fun x y ↦ by rw [map_add, add_mul]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (MonoidAlgebra K G) c x, map_smul, smul_mul_assoc,
          algebraMap_smul] }
  suffices lhs = (ellMap K G Y w).restrictScalars K from DFunLike.congr_fun this D
  refine (permModuleBasis K G Y.V).ext fun w' ↦ ?_
  simp only [lhs, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.restrictScalars_apply,
    permModuleBasis_apply]
  have hsingle : ∀ h ∈ MulAction.stabilizer G w,
      ellMap K G Y w (permBasisVec K G w') * MonoidAlgebra.single h (1 : K) =
        ellMap K G Y w (permBasisVec K G w') := by
    intro h hh; rw [ellMap_permBasisVec, smul_mul_assoc, Finset.sum_mul]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun σ ↦ ?_
    change ((adjCount Y w (σ • w') : K) • MonoidAlgebra.single σ⁻¹ (1 : K)) *
        MonoidAlgebra.single h (1 : K) =
      (adjCount Y w ((h⁻¹ * σ) • w') : K) • MonoidAlgebra.single (h⁻¹ * σ)⁻¹ (1 : K)
    rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    have hgrp : σ⁻¹ * h = (h⁻¹ * σ)⁻¹ := by group
    have hadj : adjCount Y w (σ • w') = adjCount Y w ((h⁻¹ * σ) • w') :=
      (calc adjCount Y w ((h⁻¹ * σ) • w')
          _ = adjCount Y ((h⁻¹)⁻¹ • w) (σ • w') := by rw [mul_smul, adjCount_smul]
          _ = adjCount Y w (σ • w') := by rw [inv_inv, MulAction.mem_stabilizer_iff.mp hh]).symm
    rw [hgrp, hadj]
  classical
  let _ := Fintype.ofFinite (MulAction.stabilizer G w)
  have hH : (Nat.card (MulAction.stabilizer G w) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def,
    mul_smul_comm, Finset.mul_sum]
  have hterm (h : MulAction.stabilizer G w) :
      ellMap K G Y w (permBasisVec K G w') *
          ((1 : G →* K) (h : G) • MonoidAlgebra.of K G (h : G)) =
        ellMap K G Y w (permBasisVec K G w') := by
    simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply]; exact hsingle h.1 h.2
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hH, one_smul]

/-- Lemma 4.5: for any orbit-representative section `rep : V_X → V_Y`,
`ℓ_{rep v}(D) * e_{G_v} = ℓ_{rep v}(D)` and
`ℓ_{rep v}([rep v']) * e_{G_{v'}} = ℓ_{rep v}([rep v'])`. -/
theorem sim_for [ActsWithoutInversion G Y]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    (v v' : (quotientGraph G Y).V) (D : EquivChain0 K G Y) :
    ellMap K G Y (rep v) D * subgroupIdem K (orbitStabilizer G v) = ellMap K G Y (rep v) D ∧
      ellMap K G Y (rep v) (permBasisVec K G (rep v')) * subgroupIdem K (orbitStabilizer G v') =
        ellMap K G Y (rep v) (permBasisVec K G (rep v')) := by
  have hv : orbitStabilizer G v = MulAction.stabilizer G (rep v) := by
    have h1 := orbitStabilizer_mk G (rep v); rwa [hrep v] at h1
  have hv' : orbitStabilizer G v' = MulAction.stabilizer G (rep v') := by
    have h1 := orbitStabilizer_mk G (rep v'); rwa [hrep v'] at h1
  rw [hv, hv']
  exact ⟨ellMap_mul_subgroupIdem K G Y (rep v) D,
    ellMap_permBasisVec_mul_subgroupIdem K G Y (rep v) (rep v')⟩

end EllMapProps

/-! ### Idempotent Model $\widetilde{C}_0(Y)$ and Operator Conjugation Diagrams -/

section OrbitCoord
variable (K G : Type*) [Field K] [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
  [ActsWithoutInversion G Y]

/-- Idempotent direct-sum `K[G]`-module `C̃₀(Y) = ∏_{v ∈ V_X} K[G] e_{G_v}`. -/
abbrev TildeChain0 : Type _ :=
  (v : MulAction.orbitRel.Quotient G Y.V) →
    (Ideal.span ({subgroupIdem K (orbitStabilizer G v)} : Set (MonoidAlgebra K G)) :
      Ideal (MonoidAlgebra K G))

private def orbitCoord (rep : (quotientGraph G Y).V → Y.V)
    (v : MulAction.orbitRel.Quotient G Y.V) (w : Y.V) : MonoidAlgebra K G := by
  classical
  exact (Nat.card (MulAction.stabilizer G (rep v)) : K)⁻¹ •
    ∑ τ : G, if τ • rep v = w then MonoidAlgebra.single τ (1 : K) else 0

private lemma orbitCoord_smul (rep : (quotientGraph G Y).V → Y.V)
    (v : MulAction.orbitRel.Quotient G Y.V) (g : G) (w : Y.V) :
    orbitCoord K G Y rep v (g • w) =
      MonoidAlgebra.single g (1 : K) * orbitCoord K G Y rep v w := by
  classical
  dsimp only [orbitCoord]; rw [mul_smul_comm, Finset.mul_sum]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun τ ↦ ?_
  change (if τ • rep v = g • w then MonoidAlgebra.single τ (1 : K) else 0) =
    MonoidAlgebra.single g (1 : K) *
      (if (g⁻¹ * τ) • rep v = w then MonoidAlgebra.single (g⁻¹ * τ) (1 : K) else 0)
  have heq : (τ • rep v = g • w) ↔ ((g⁻¹ * τ) • rep v = w) := by
    rw [mul_smul]
    exact ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by rw [← h, smul_inv_smul]⟩
  rw [heq]; split_ifs
  · rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel_left]
  · rw [mul_zero]

private lemma orbitCoord_rep_self (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    (v : MulAction.orbitRel.Quotient G Y.V) :
    orbitCoord K G Y rep v (rep v) = subgroupIdem K (orbitStabilizer G v) := by
  classical
  have hv : orbitStabilizer G v = MulAction.stabilizer G (rep v) := by
    have h1 := orbitStabilizer_mk G (rep v); rwa [hrep v] at h1
  rw [hv]; let _ := Fintype.ofFinite (MulAction.stabilizer G (rep v))
  dsimp only [orbitCoord]
  rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  congr 1; symm; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (h : MulAction.stabilizer G (rep v)) _ ↦ (h : G)) ?_ ?_ ?_ ?_
  · intro h _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, MulAction.mem_stabilizer_iff.mp h.2⟩
  · intro _ _ _ _ heq; exact Subtype.ext heq
  · intro τ hτ
    exact ⟨⟨τ, MulAction.mem_stabilizer_iff.mpr (Finset.mem_filter.mp hτ).2⟩,
      Finset.mem_univ _, rfl⟩
  · intro _ _; simp [MonoidAlgebra.of_apply]

private lemma orbitCoord_rep_of_ne (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    {v v' : MulAction.orbitRel.Quotient G Y.V} (hne : v ≠ v') :
    orbitCoord K G Y rep v (rep v') = 0 := by
  classical
  dsimp only [orbitCoord]
  have hzero : ∀ τ : G, τ • rep v ≠ rep v' := fun τ hτ ↦ hne <| by
    rw [← hrep v, ← hrep v']
    exact (Quotient.sound (s := MulAction.orbitRel G Y.V) ⟨τ, hτ⟩).symm
  simp [hzero]

private lemma orbitCoord_mem_span (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    (v : MulAction.orbitRel.Quotient G Y.V) (w : Y.V) :
    orbitCoord K G Y rep v w ∈
      Ideal.span ({subgroupIdem K (orbitStabilizer G v)} : Set (MonoidAlgebra K G)) := by
  classical
  by_cases horb : Quotient.mk (MulAction.orbitRel G Y.V) w = v
  · obtain ⟨g, hg⟩ := Quotient.exact (horb.trans (hrep v).symm)
    change g • rep v = w at hg
    rw [← hg, orbitCoord_smul, orbitCoord_rep_self K G Y rep hrep v]
    exact Ideal.mem_span_singleton.mpr ⟨MonoidAlgebra.single g (1 : K), mul_comm _ _⟩
  · have hzero : ∀ τ : G, τ • rep v ≠ w := fun τ hτ ↦ horb <|
      (Quotient.sound (s := MulAction.orbitRel G Y.V) ⟨τ, hτ⟩).trans (hrep v)
    have hc0 : orbitCoord K G Y rep v w = 0 := by dsimp only [orbitCoord]; simp [hzero]
    rw [hc0]; exact zero_mem _

end OrbitCoord

section TildeChain0
variable (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
  [ActsWithoutInversion G Y]

/-- Equation `(4.6)`: `K[G]`-module isomorphism `C₀(Y) ≃ₗ[K[G]] C̃₀(Y)`
associated to an orbit-representative section `rep : V_X → V_Y`. -/
def equivChain0EquivTilde [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) :
    EquivChain0 K G Y ≃ₗ[MonoidAlgebra K G] TildeChain0 K G Y := by
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) := ‹Fintype (quotientGraph G Y).V›
  let R := MonoidAlgebra K G
  let fwdTerm (w : Y.V) : TildeChain0 K G Y :=
    fun v ↦ ⟨orbitCoord K G Y rep v w, orbitCoord_mem_span K G Y rep hrep v w⟩
  let fwdK : EquivChain0 K G Y →ₗ[K] TildeChain0 K G Y :=
    (permModuleBasis K G Y.V).constr K fwdTerm
  have hfwd_smul (r : R) (x : EquivChain0 K G Y) : fwdK (r • x) = r • fwdK x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => rw [add_smul, map_add, h₁, h₂, add_smul]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : K) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, smul_assoc, map_smul, smul_assoc]; congr 1
      let actM : EquivChain0 K G Y →ₗ[K] EquivChain0 K G Y :=
        { toFun := (MonoidAlgebra.single g (1 : K) • ·), map_add' := smul_add _,
          map_smul' := fun a y ↦ smul_comm _ a y }
      let actN : TildeChain0 K G Y →ₗ[K] TildeChain0 K G Y :=
        { toFun := (MonoidAlgebra.single g (1 : K) • ·), map_add' := smul_add _,
          map_smul' := fun a y ↦ by
            ext v : 1; apply Subtype.ext
            exact mul_smul_comm a (MonoidAlgebra.single g (1 : K)) (y v : R) }
      suffices fwdK.comp actM = actN.comp fwdK from DFunLike.congr_fun this x
      refine (permModuleBasis K G Y.V).ext fun w ↦ ?_
      ext v : 1; apply Subtype.ext
      simp only [LinearMap.comp_apply, actM, actN, LinearMap.coe_mk, AddHom.coe_mk,
        permModuleBasis_apply, single_smul_permBasisVec, one_smul]
      rw [← permModuleBasis_apply (K := K) (G := G) (g • w),
        ← permModuleBasis_apply (K := K) (G := G) w,
        (permModuleBasis K G Y.V).constr_basis K fwdTerm,
        (permModuleBasis K G Y.V).constr_basis K fwdTerm]
      exact orbitCoord_smul K G Y rep v g w
  let fwd : EquivChain0 K G Y →ₗ[R] TildeChain0 K G Y :=
    { toFun := fwdK, map_add' := fwdK.map_add, map_smul' := hfwd_smul }
  let inv : TildeChain0 K G Y →ₗ[R] EquivChain0 K G Y :=
    { toFun := fun φ ↦ ∑ v : MulAction.orbitRel.Quotient G Y.V,
        (φ v : R) • permBasisVec K G (rep v)
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hleft : inv.comp fwd = LinearMap.id := by
    suffices (inv.comp fwd).restrictScalars K = LinearMap.id from
      LinearMap.ext fun x ↦ DFunLike.congr_fun this x
    refine (permModuleBasis K G Y.V).ext fun w ↦ ?_
    simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.id_apply,
      fwd, LinearMap.coe_mk, AddHom.coe_mk, inv]
    rw [(permModuleBasis K G Y.V).constr_basis K fwdTerm, permModuleBasis_apply]
    let v₀ : MulAction.orbitRel.Quotient G Y.V := Quotient.mk (MulAction.orbitRel G Y.V) w
    obtain ⟨g, hg⟩ := Quotient.exact (hrep v₀).symm
    change g • rep v₀ = w at hg
    change (∑ v : MulAction.orbitRel.Quotient G Y.V,
      orbitCoord K G Y rep v w • permBasisVec K G (rep v)) = permBasisVec K G w
    rw [← hg, Finset.sum_eq_single v₀]
    · rw [orbitCoord_smul, orbitCoord_rep_self K G Y rep hrep v₀]
      have hv₀ : orbitStabilizer G v₀ = MulAction.stabilizer G (rep v₀) := by
        have h1 := orbitStabilizer_mk G (rep v₀); rwa [hrep v₀] at h1
      rw [hv₀, mul_smul, subgroupIdem_smul_permBasisVec, single_smul_permBasisVec, one_smul]
    · intro v _ hne
      rw [orbitCoord_smul, orbitCoord_rep_of_ne K G Y rep hrep hne, mul_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  have hright : fwd.comp inv = LinearMap.id := by
    refine LinearMap.ext fun φ ↦ ?_
    ext v : 1; apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, Submodule.coe_smul,
      smul_eq_mul]
    have hbasis (v' : MulAction.orbitRel.Quotient G Y.V) :
        ((fwd (permBasisVec K G (rep v')) v :
          Ideal.span ({subgroupIdem K (orbitStabilizer G v)} : Set R)) : R) =
          orbitCoord K G Y rep v (rep v') := by
      change ((fwdK (permModuleBasis K G Y.V (rep v')) v : _) : R) = _
      rw [(permModuleBasis K G Y.V).constr_basis K fwdTerm]
    simp_rw [hbasis]; rw [Finset.sum_eq_single v]
    · rw [orbitCoord_rep_self K G Y rep hrep v]
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (φ v).2; rw [hr]
      calc subgroupIdem K (orbitStabilizer G v) * r * subgroupIdem K (orbitStabilizer G v)
        _ = (subgroupIdem K (orbitStabilizer G v) *
              subgroupIdem K (orbitStabilizer G v)) * r := by ring
        _ = subgroupIdem K (orbitStabilizer G v) * r := by
              rw [(isIdempotentElem_subgroupIdem (orbitStabilizer G v)).eq]
    · intro v' _ hne; rw [orbitCoord_rep_of_ne K G Y rep hrep hne.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ v) h
  exact LinearEquiv.ofLinearMap fwd inv hright hleft

@[simp] theorem coe_equivChain0EquivTilde_permBasisVec_self [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    (v : MulAction.orbitRel.Quotient G Y.V) :
    ((equivChain0EquivTilde K G Y rep hrep (permBasisVec K G (rep v)) v :
      Ideal.span ({subgroupIdem K (orbitStabilizer G v)} : Set (MonoidAlgebra K G))) :
        MonoidAlgebra K G) = subgroupIdem K (orbitStabilizer G v) := by
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) := ‹Fintype (quotientGraph G Y).V›
  let fwdTerm (w : Y.V) : TildeChain0 K G Y :=
    fun s ↦ ⟨orbitCoord K G Y rep s w, orbitCoord_mem_span K G Y rep hrep s w⟩
  unfold equivChain0EquivTilde
  change (((permModuleBasis K G Y.V).constr K fwdTerm
    (permModuleBasis K G Y.V (rep v)) v : _) : MonoidAlgebra K G) = _
  rw [(permModuleBasis K G Y.V).constr_basis K fwdTerm (rep v)]
  exact orbitCoord_rep_self K G Y rep hrep v

@[simp] theorem coe_equivChain0EquivTilde_permBasisVec_of_ne [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    {v v' : MulAction.orbitRel.Quotient G Y.V} (hne : v ≠ v') :
    ((equivChain0EquivTilde K G Y rep hrep (permBasisVec K G (rep v')) v :
      Ideal.span ({subgroupIdem K (orbitStabilizer G v)} : Set (MonoidAlgebra K G))) :
        MonoidAlgebra K G) = 0 := by
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) := ‹Fintype (quotientGraph G Y).V›
  let fwdTerm (w : Y.V) : TildeChain0 K G Y :=
    fun s ↦ ⟨orbitCoord K G Y rep s w, orbitCoord_mem_span K G Y rep hrep s w⟩
  unfold equivChain0EquivTilde
  change (((permModuleBasis K G Y.V).constr K fwdTerm
    (permModuleBasis K G Y.V (rep v')) v : _) : MonoidAlgebra K G) = 0
  rw [(permModuleBasis K G Y.V).constr_basis K fwdTerm (rep v')]
  exact orbitCoord_rep_of_ne K G Y rep hrep hne

@[simp] theorem equivChain0EquivTilde_symm_apply [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) (φ : TildeChain0 K G Y) :
    (equivChain0EquivTilde K G Y rep hrep).symm φ =
      ∑ v : (quotientGraph G Y).V, (φ v : MonoidAlgebra K G) • permBasisVec K G (rep v) := by
  unfold equivChain0EquivTilde; rfl

/-- Conjugated valency operator `𝓓̃ ∈ End_{K[G]}(C̃₀(Y))`. -/
def tildeValencyOp [Fintype (quotientGraph G Y).V] (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) :
    Module.End (MonoidAlgebra K G) (TildeChain0 K G Y) :=
  (equivChain0EquivTilde K G Y rep hrep).conj (equivValencyOp K G Y)

/-- Conjugated adjacency operator `𝓐̃ ∈ End_{K[G]}(C̃₀(Y))`. -/
def tildeAdjOp [Fintype Y.E] [Fintype (quotientGraph G Y).V] (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) :
    Module.End (MonoidAlgebra K G) (TildeChain0 K G Y) :=
  (equivChain0EquivTilde K G Y rep hrep).conj (equivAdjOp K G Y)

/-- Conjugated operator `𝓠̃ = 𝓓̃ - 𝓘̃ ∈ End_{K[G]}(C̃₀(Y))`. -/
def tildeQOp [Fintype (quotientGraph G Y).V] (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) :
    Module.End (MonoidAlgebra K G) (TildeChain0 K G Y) :=
  tildeValencyOp K G Y rep hrep - LinearMap.id

/-- Commutativity of the adjacency diagram `C₀(Y) → C̃₀(Y)` for `𝓐` and `𝓐̃`. -/
theorem tildeAdjOp_comm [Fintype Y.E] [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) (D : EquivChain0 K G Y) :
    tildeAdjOp K G Y rep hrep (equivChain0EquivTilde K G Y rep hrep D) =
      equivChain0EquivTilde K G Y rep hrep (equivAdjOp K G Y D) := by
  unfold tildeAdjOp; simp [LinearEquiv.conj_apply]

/-- Commutativity of the valency diagram `C₀(Y) → C̃₀(Y)` for `𝓓` and `𝓓̃`. -/
theorem tildeValencyOp_comm [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) (D : EquivChain0 K G Y) :
    tildeValencyOp K G Y rep hrep (equivChain0EquivTilde K G Y rep hrep D) =
      equivChain0EquivTilde K G Y rep hrep (equivValencyOp K G Y D) := by
  unfold tildeValencyOp; simp [LinearEquiv.conj_apply]

/-- Conjugated three-term operator polynomial
`Δ̃(u) = 𝓘̃ - 𝓐̃ u + 𝓠̃ u² ∈ End_{K[G]}(C̃₀(Y))[u]`. -/
def tildeDeltaPoly [Fintype Y.E] [Fintype (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) :
    Polynomial (Module.End (MonoidAlgebra K G) (TildeChain0 K G Y)) :=
  1 - Polynomial.C (tildeAdjOp K G Y rep hrep) * Polynomial.X +
    Polynomial.C (tildeQOp K G Y rep hrep) * Polynomial.X ^ 2

end TildeChain0

/-! ### Explicit Equivariant Matrices and Determinant Formula (Theorem 4.6) -/

section ExplicitMatrices
variable (K G : Type*) [Field K] [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
  [ActsWithoutInversion G Y]

/-- Explicit equivariant adjacency matrix `𝐀 ∈ M_{V_X}(K[G])` with `(i, j)` entry
`ℓ_{rep i}([rep j])`. -/
def equivAdjMatrix [Fintype Y.E] [DecidableEq Y.V] (rep : (quotientGraph G Y).V → Y.V) :
    Matrix (quotientGraph G Y).V (quotientGraph G Y).V (MonoidAlgebra K G) :=
  Matrix.of fun i j ↦ ellMap K G Y (rep i) (permBasisVec K G (rep j))

@[simp] theorem equivAdjMatrix_apply [Fintype Y.E] [DecidableEq Y.V]
    (rep : (quotientGraph G Y).V → Y.V) (i j : (quotientGraph G Y).V) :
    equivAdjMatrix K G Y rep i j = ellMap K G Y (rep i) (permBasisVec K G (rep j)) := by
  unfold equivAdjMatrix; rfl

/-- Explicit equivariant valency matrix `𝐃 ∈ M_{V_X}(K[G])`, diagonal with `(i, i)` entry
`val_Y(rep i) · e_{G_i}`. -/
def equivDegMatrix [DecidableEq (quotientGraph G Y).V] (rep : (quotientGraph G Y).V → Y.V) :
    Matrix (quotientGraph G Y).V (quotientGraph G Y).V (MonoidAlgebra K G) :=
  Matrix.diagonal fun i ↦
    (valency Y (rep i) : MonoidAlgebra K G) * subgroupIdem K (orbitStabilizer G i)

@[simp] theorem equivDegMatrix_apply_eq [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V) (i : (quotientGraph G Y).V) :
    equivDegMatrix K G Y rep i i =
      (valency Y (rep i) : MonoidAlgebra K G) * subgroupIdem K (orbitStabilizer G i) := by
  unfold equivDegMatrix; exact Matrix.diagonal_apply_eq _ i

@[simp] theorem equivDegMatrix_apply_ne [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V) {i j : (quotientGraph G Y).V} (hne : i ≠ j) :
    equivDegMatrix K G Y rep i j = 0 := by
  unfold equivDegMatrix; exact Matrix.diagonal_apply_ne _ hne

/-- Explicit equivariant matrix `𝐐 ∈ M_{V_X}(K[G])`, diagonal with `(i, i)` entry
`(val_Y(rep i) - 1) · e_{G_i}`. -/
def equivQMatrix [DecidableEq (quotientGraph G Y).V] (rep : (quotientGraph G Y).V → Y.V) :
    Matrix (quotientGraph G Y).V (quotientGraph G Y).V (MonoidAlgebra K G) :=
  Matrix.diagonal fun i ↦
    ((valency Y (rep i) : MonoidAlgebra K G) - 1) * subgroupIdem K (orbitStabilizer G i)

@[simp] theorem equivQMatrix_apply_eq [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V) (i : (quotientGraph G Y).V) :
    equivQMatrix K G Y rep i i =
      ((valency Y (rep i) : MonoidAlgebra K G) - 1) * subgroupIdem K (orbitStabilizer G i) := by
  unfold equivQMatrix; exact Matrix.diagonal_apply_eq _ i

@[simp] theorem equivQMatrix_apply_ne [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V) {i j : (quotientGraph G Y).V} (hne : i ≠ j) :
    equivQMatrix K G Y rep i j = 0 := by
  unfold equivQMatrix; exact Matrix.diagonal_apply_ne _ hne

/-- Three-term polynomial matrix `𝐈 - 𝐀 u + 𝐐 u² ∈ M_{V_X}(K[G][u])`. -/
def equivDeltaMatrix [Fintype Y.E] [DecidableEq Y.V] [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V) :
    Matrix (quotientGraph G Y).V (quotientGraph G Y).V (Polynomial (MonoidAlgebra K G)) :=
  1 - (equivAdjMatrix K G Y rep).map (fun r ↦ Polynomial.C r * Polynomial.X) +
    (equivQMatrix K G Y rep).map (fun r ↦ Polynomial.C r * Polynomial.X ^ 2)

/-- Unfolding equation for `equivDeltaMatrix`. -/
theorem equivDeltaMatrix_def [Fintype Y.E] [DecidableEq Y.V] [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V) :
    equivDeltaMatrix K G Y rep =
      1 - (equivAdjMatrix K G Y rep).map (fun r ↦ Polynomial.C r * Polynomial.X) +
        (equivQMatrix K G Y rep).map (fun r ↦ Polynomial.C r * Polynomial.X ^ 2) := by
  unfold equivDeltaMatrix; rfl

end ExplicitMatrices

section ExplicitFormula
variable (K G : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
  (Y : SerreGraph) [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
  [ActsWithoutInversion G Y]

private def tildeProdSupplementEquiv :
    (TildeChain0 K G Y × PermSupplement K G Y.V) ≃ₗ[MonoidAlgebra K G]
      (MulAction.orbitRel.Quotient G Y.V → MonoidAlgebra K G) :=
  let R := MonoidAlgebra K G
  { toFun := fun p v ↦ (p.1 v : R) + (p.2 v : R)
    invFun := fun f ↦
      (fun v ↦ ⟨f v * subgroupIdem K (orbitStabilizer G v),
          Ideal.mem_span_singleton.mpr ⟨f v, mul_comm _ _⟩⟩,
       fun v ↦ ⟨f v * (1 - subgroupIdem K (orbitStabilizer G v)),
          Ideal.mem_span_singleton.mpr ⟨f v, mul_comm _ _⟩⟩)
    left_inv := fun ⟨φ, ψ⟩ ↦ by
      refine Prod.ext (funext fun v ↦ Subtype.ext ?_) (funext fun v ↦ Subtype.ext ?_) <;>
        (set e := subgroupIdem K (orbitStabilizer G v)
         have he : e * e = e := (isIdempotentElem_subgroupIdem (orbitStabilizer G v)).eq
         obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp (φ v).2
         obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.mp (ψ v).2)
      · change ((φ v : R) + (ψ v : R)) * e = (φ v : R)
        rw [hr₁, hr₂]; calc (e * r₁ + (1 - e) * r₂) * e
          _ = r₁ * (e * e) + r₂ * (e - e * e) := by ring
          _ = e * r₁ := by rw [he]; ring
      · change ((φ v : R) + (ψ v : R)) * (1 - e) = (ψ v : R)
        rw [hr₁, hr₂]; calc (e * r₁ + (1 - e) * r₂) * (1 - e)
          _ = r₁ * (e - e * e) + r₂ * (1 - 2 * e + e * e) := by ring
          _ = (1 - e) * r₂ := by rw [he]; ring
    right_inv := fun f ↦ funext fun v ↦ by
      change f v * subgroupIdem K (orbitStabilizer G v) +
        f v * (1 - subgroupIdem K (orbitStabilizer G v)) = f v; ring
    map_add' := fun _ _ ↦ funext fun _ ↦ by
      simp only [Prod.fst_add, Pi.add_apply, Submodule.coe_add, Prod.snd_add]; ring
    map_smul' := fun _ _ ↦ funext fun _ ↦ by
      simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, Prod.smul_snd,
        RingHom.id_apply]; ring }

private def modulePolyCongr {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : M₁ ≃ₗ[R] M₂) : ModulePoly R M₁ ≃ₗ[R[X]] ModulePoly R M₂ where
  toLinearMap := ModulePoly.map e.toLinearMap
  invFun := ModulePoly.map e.symm.toLinearMap
  left_inv z := PolynomialModule.ext <| Finsupp.ext fun k ↦ e.symm_apply_apply (z.coeff k)
  right_inv z := PolynomialModule.ext <| Finsupp.ext fun k ↦ e.apply_symm_apply (z.coeff k)

/-- Theorem 4.6: explicit matrix determinant formula
`η_Y(u) = det(𝐈 - 𝐀 u + 𝐐 u²)` over `K[G][u]`. -/
theorem equi_exp [Finite Y.V] [Fintype Y.E] [DecidableEq Y.V]
    [Fintype (quotientGraph G Y).V] [DecidableEq (quotientGraph G Y).V]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v) :
    equivEta K G Y =
      (1 - (equivAdjMatrix K G Y rep).map (fun r ↦ Polynomial.C r * Polynomial.X) +
        (equivQMatrix K G Y rep).map (fun r ↦ Polynomial.C r * Polynomial.X ^ 2)).det := by
  let R := MonoidAlgebra K G
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) := ‹Fintype (quotientGraph G Y).V›
  let _ : DecidableEq (MulAction.orbitRel.Quotient G Y.V) := ‹DecidableEq (quotientGraph G Y).V›
  let M := EquivChain0 K G Y
  let N := PermSupplement K G Y.V
  let eTilde := equivChain0EquivTilde K G Y rep hrep
  let eFree : (M × N) ≃ₗ[R] (MulAction.orbitRel.Quotient G Y.V → R) :=
    (LinearEquiv.prodCongr eTilde (LinearEquiv.refl R N)).trans (tildeProdSupplementEquiv K G Y)
  let ePolyFree :
      (ModulePoly R M × ModulePoly R N) ≃ₗ[R[X]]
        ModulePoly R (MulAction.orbitRel.Quotient G Y.V → R) :=
    (modulePolyProdEquiv R M N).trans (modulePolyCongr eFree)
  let bS : Module.Basis (MulAction.orbitRel.Quotient G Y.V) R
      (MulAction.orbitRel.Quotient G Y.V → R) :=
    Pi.basisFun R (MulAction.orbitRel.Quotient G Y.V)
  let bPoly : Module.Basis (MulAction.orbitRel.Quotient G Y.V) R[X]
      (ModulePoly R (MulAction.orbitRel.Quotient G Y.V → R)) :=
    ModulePoly.basis bS
  have _ : Module.Finite R[X] (ModulePoly R (MulAction.orbitRel.Quotient G Y.V → R)) :=
    Module.Finite.of_basis bPoly
  have _ : Module.Free R[X] (ModulePoly R (MulAction.orbitRel.Quotient G Y.V → R)) :=
    Module.Free.of_basis bPoly
  rw [← equivDeltaMatrix_def, equivEta_def, projectiveDet_eq_det_of_equiv_prod ePolyFree,
    ← LinearMap.det_toMatrix bPoly]
  change (LinearMap.toMatrix bPoly bPoly
      (ePolyFree.conj ((omegaPoly R M (equivDeltaPoly K G Y)).prodMap LinearMap.id))).det =
    (equivDeltaMatrix K G Y rep :
      Matrix (MulAction.orbitRel.Quotient G Y.V) (MulAction.orbitRel.Quotient G Y.V) R[X]).det
  congr 1; apply Matrix.ext; intro i j; rw [LinearMap.toMatrix_apply]
  let iQ : (quotientGraph G Y).V := i
  let jQ : (quotientGraph G Y).V := j
  set supJ : N := fun v ↦
    ⟨if v = j then 1 - subgroupIdem K (orbitStabilizer G v) else 0, by
      split_ifs
      · exact Ideal.mem_span_singleton.mpr ⟨1, (mul_one _).symm⟩
      · exact zero_mem _⟩
  have hbS (v : MulAction.orbitRel.Quotient G Y.V) :
      bS j v = (Pi.single j (1 : R) : MulAction.orbitRel.Quotient G Y.V → R) v := by
    dsimp only [bS]
    exact congrFun (Pi.basisFun_apply R (MulAction.orbitRel.Quotient G Y.V) j) v
  have heFree_symm : eFree.symm (bS j) = (permBasisVec K G (rep jQ), supJ) := by
    refine Prod.ext ?_ (funext fun v ↦ Subtype.ext ?_)
    · change eTilde.symm (fun v ↦ ⟨bS j v * subgroupIdem K (orbitStabilizer G v), _⟩) = _
      rw [equivChain0EquivTilde_symm_apply]
      change (∑ v : MulAction.orbitRel.Quotient G Y.V,
        (bS j v * subgroupIdem K (orbitStabilizer G v)) •
          permBasisVec K G (rep (v : (quotientGraph G Y).V))) = _
      simp_rw [hbS]
      rw [Finset.sum_eq_single j]
      · have hj : orbitStabilizer G j = MulAction.stabilizer G (rep jQ) := by
          have h1 := orbitStabilizer_mk G (rep jQ); rwa [hrep jQ] at h1
        rw [Pi.single_eq_same, one_mul, hj]
        exact subgroupIdem_smul_permBasisVec (rep jQ)
      · intro v _ hvj; rw [Pi.single_eq_of_ne hvj, zero_mul, zero_smul]
      · intro h; exact absurd (Finset.mem_univ j) h
    · change bS j v * (1 - subgroupIdem K (orbitStabilizer G v)) = (supJ v : R)
      rw [hbS v]; dsimp only [supJ]
      by_cases hvj : v = j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvj h, Pi.single_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hvj h, one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvj, Pi.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hvj, zero_mul]
  have hDelta :
      ((equivDeltaMatrix K G Y rep :
          Matrix (MulAction.orbitRel.Quotient G Y.V) (MulAction.orbitRel.Quotient G Y.V) R[X])
        i j) =
        (if i = j then 1 else 0) -
          Polynomial.C (ellMap K G Y (rep iQ) (permBasisVec K G (rep jQ))) * Polynomial.X +
          if i = j then
            Polynomial.C (((valency Y (rep iQ) : R) - 1) * subgroupIdem K (orbitStabilizer G i)) *
              Polynomial.X ^ 2
          else 0 := by
    change equivDeltaMatrix K G Y rep iQ jQ = _
    by_cases hij : i = j
    · subst hij
      have hijQ : iQ = jQ := rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        equivDeltaMatrix_def, Matrix.add_apply, Matrix.sub_apply, hijQ,
        Matrix.one_apply_eq, Matrix.map_apply, equivAdjMatrix_apply,
        Matrix.map_apply, equivQMatrix_apply_eq]
    · have hijQ : iQ ≠ jQ := hij
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      simp [equivDeltaMatrix_def, hijQ]
  have hself (u : MulAction.orbitRel.Quotient G Y.V) :
      ((eTilde (permBasisVec K G (rep (u : (quotientGraph G Y).V))) u :
        Ideal.span ({subgroupIdem K (orbitStabilizer G u)} : Set R)) : R) =
        subgroupIdem K (orbitStabilizer G u) :=
    coe_equivChain0EquivTilde_permBasisVec_self K G Y rep hrep u
  have hne_tilde {u w : MulAction.orbitRel.Quotient G Y.V} (huw : u ≠ w) :
      ((eTilde (permBasisVec K G (rep (w : (quotientGraph G Y).V))) u :
        Ideal.span ({subgroupIdem K (orbitStabilizer G u)} : Set R)) : R) = 0 :=
    coe_equivChain0EquivTilde_permBasisVec_of_ne K G Y rep hrep huw
  let F := ePolyFree.conj ((omegaPoly R M (equivDeltaPoly K G Y)).prodMap LinearMap.id)
  have hF_coeff (k : ℕ) : (F (bPoly j)).coeff k i =
      ((equivDeltaMatrix K G Y rep :
        Matrix (MulAction.orbitRel.Quotient G Y.V) (MulAction.orbitRel.Quotient G Y.V) R[X])
          i j).coeff k := by
    rw [hDelta]
    have hb_symm : ePolyFree.symm (bPoly j) =
        (ModulePoly.ofModule R M (permBasisVec K G (rep jQ)), ModulePoly.ofModule R N supJ) := by
      rw [ModulePoly.basis_apply]
      refine Prod.ext ?_ ?_ <;>
        (ext n; rcases n with _ | n <;>
          simp [ePolyFree, modulePolyCongr, PolynomialModule.lsingle_apply, heFree_symm])
    have hFc : (F (bPoly j)).coeff k =
        eFree (((omegaPoly R M (equivDeltaPoly K G Y))
            (ModulePoly.ofModule R M (permBasisVec K G (rep jQ)))).coeff k,
          (ModulePoly.ofModule R N supJ).coeff k) := by
      simp only [F, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        hb_symm, LinearMap.prodMap_apply, LinearMap.id_apply]
      simp [ePolyFree, modulePolyCongr]
    have homega : ((omegaPoly R M (equivDeltaPoly K G Y))
        (ModulePoly.ofModule R M (permBasisVec K G (rep jQ)))).coeff k =
        (equivDeltaPoly K G Y).coeff k (permBasisVec K G (rep jQ)) := by
      rw [coeff_omegaPoly_apply, Finset.sum_eq_single (k, 0)]
      · simp [PolynomialModule.lsingle_apply]
      · intro ab hab hne
        have h2 : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hab; omega) h0)
        rw [PolynomialModule.lsingle_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm h2, map_zero]
      · intro h; exact absurd (mem_antidiagonal.mpr (Nat.add_zero k)) h
    rw [hFc, homega]
    have hzeroN : ((0 : N) i : R) = 0 := rfl
    rcases k with _ | _ | _ | k
    · have hd0 : (equivDeltaPoly K G Y).coeff 0 = 1 := by simp [equivDeltaPoly_def]
      have hn0 : (ModulePoly.ofModule R N supJ).coeff 0 = supJ := by
        simp [PolynomialModule.lsingle_apply]
      rw [hd0, hn0, one_apply_eq_self]
      change (eTilde (permBasisVec K G (rep jQ)) i : R) + (supJ i : R) = _
      by_cases hij : i = j
      · subst hij
        change (eTilde (permBasisVec K G (rep (i : (quotientGraph G Y).V))) i : R) +
          (supJ i : R) = _
        rw [hself i]; dsimp only [supJ, iQ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        simp
      · rw [hne_tilde hij]; dsimp only [supJ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        simp
    · have hd1 : (equivDeltaPoly K G Y).coeff 1 = -equivAdjOp K G Y := by
        simp [equivDeltaPoly_def, Polynomial.coeff_one]
      have hn1 : (ModulePoly.ofModule R N supJ).coeff 1 = 0 := by
        simp [PolynomialModule.lsingle_apply]
      have hdec : equivAdjOp K G Y (permBasisVec K G (rep jQ)) =
          ∑ v : MulAction.orbitRel.Quotient G Y.V,
            ellMap K G Y (rep (v : (quotientGraph G Y).V)) (permBasisVec K G (rep jQ)) •
              permBasisVec K G (rep (v : (quotientGraph G Y).V)) :=
        dec_adj K G Y rep hrep (permBasisVec K G (rep jQ))
      have hsim_ij :
          ellMap K G Y (rep iQ) (permBasisVec K G (rep jQ)) * subgroupIdem K (orbitStabilizer G i) =
            ellMap K G Y (rep iQ) (permBasisVec K G (rep jQ)) :=
        (sim_for K G Y rep hrep iQ jQ (permBasisVec K G (rep jQ))).1
      rw [hd1, hn1, LinearMap.neg_apply, hdec]
      change (eTilde (-∑ v : MulAction.orbitRel.Quotient G Y.V,
          ellMap K G Y (rep (v : (quotientGraph G Y).V)) (permBasisVec K G (rep jQ)) •
            permBasisVec K G (rep (v : (quotientGraph G Y).V))) i : R) + ((0 : N) i : R) = _
      rw [hzeroN, add_zero, map_neg, map_sum, Pi.neg_apply, Submodule.coe_neg, Finset.sum_apply,
        Submodule.coe_sum, Finset.sum_eq_single i]
      · rw [map_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, hself i]
        change -(ellMap K G Y (rep iQ) (permBasisVec K G (rep jQ)) *
          subgroupIdem K (orbitStabilizer G i)) = _
        rw [hsim_ij]
        by_cases hij : i = j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
            ite_eq_left_iff.mpr fun h ↦ absurd hij h,
            Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
          simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
            ite_eq_right_iff.mpr fun h ↦ absurd h hij,
            Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X]
          simp
      · intro v _ hvi
        rw [map_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, hne_tilde hvi.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have hd2 : (equivDeltaPoly K G Y).coeff 2 = equivQOp K G Y := by
        simp [equivDeltaPoly_def, Polynomial.coeff_one]
      have hn2 : (ModulePoly.ofModule R N supJ).coeff 2 = 0 := by
        simp [PolynomialModule.lsingle_apply]
      rw [hd2, hn2, equivQOp_apply, equivValencyOp_permBasisVec]
      have hq : ((valency Y (rep jQ) : K) • permBasisVec K G (rep jQ) -
          permBasisVec K G (rep jQ)) =
          ((valency Y (rep jQ) : R) - 1) • permBasisVec K G (rep jQ) := by
        rw [sub_smul, one_smul]; congr 1
        rw [Nat.cast_smul_eq_nsmul K, Nat.cast_smul_eq_nsmul R]
      rw [hq]
      change (eTilde (((valency Y (rep jQ) : R) - 1) • permBasisVec K G (rep jQ)) i : R) +
        ((0 : N) i : R) = _
      rw [hzeroN, add_zero, map_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        change ((valency Y (rep (i : (quotientGraph G Y).V)) : R) - 1) *
          (eTilde (permBasisVec K G (rep (i : (quotientGraph G Y).V))) i : R) = _
        rw [hself i]; dsimp only [iQ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
        simp
      · rw [hne_tilde hij, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        simp
    · have hdk : (equivDeltaPoly K G Y).coeff (k + 3) = 0 := by
        rw [equivDeltaPoly_def, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]; simp
      have hnk : (ModulePoly.ofModule R N supJ).coeff (k + 3) = 0 := by
        simp [PolynomialModule.lsingle_apply]
      rw [hdk, hnk, LinearMap.zero_apply]
      change (eTilde 0 i : R) + ((0 : N) i : R) = _
      rw [hzeroN, add_zero, map_zero, Pi.zero_apply, Submodule.coe_zero]
      by_cases hij : i = j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h,
          ite_eq_left_iff.mpr fun h ↦ absurd hij h,
          Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X]
        simp
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_); rw [← hF_coeff k]
  have hrepr (z : ModulePoly R (MulAction.orbitRel.Quotient G Y.V → R)) :
      (bPoly.repr z i).coeff k = z.coeff k i := by
    have hz := congrArg (fun w : ModulePoly R (MulAction.orbitRel.Quotient G Y.V → R) ↦
      w.coeff k i) (bPoly.sum_repr z).symm
    have h2 := congrArg (fun w : ModulePowerSeries R (MulAction.orbitRel.Quotient G Y.V → R) ↦
      w.coeff k i)
      (map_sum (ModulePoly.toPowerSeries (R := R) (M := MulAction.orbitRel.Quotient G Y.V → R))
        (fun s : MulAction.orbitRel.Quotient G Y.V ↦ bPoly.repr z s • bPoly s) Finset.univ)
    simp only [ModulePoly.coeff_toPowerSeries, ModulePowerSeries.coeff_sum, Finset.sum_apply] at h2
    rw [hz, h2]
    have hterm (s : MulAction.orbitRel.Quotient G Y.V) :
        ((bPoly.repr z s • bPoly s).coeff k) i =
          if s = i then (bPoly.repr z i).coeff k else 0 := by
      rw [← ModulePoly.coeff_toPowerSeries, map_smul, ModulePoly.basis_apply]
      change (((bPoly.repr z s : R⟦X⟧) •
        ModulePoly.toPowerSeries
          (ModulePoly.ofModule R (MulAction.orbitRel.Quotient G Y.V → R) (bS s))).coeff k) i = _
      rw [ModulePowerSeries.coeff_smul, Finset.sum_apply, Finset.sum_eq_single (k, 0)]
      · simp only [Polynomial.coeff_coe, ModulePoly.coeff_toPowerSeries,
          PolynomialModule.lsingle_apply, ↓reduceIte, Pi.smul_apply, bS, Pi.basisFun_apply]
        by_cases hsi : s = i
        · subst hsi; rw [Pi.single_eq_same, smul_eq_mul, mul_one,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [Pi.single_eq_of_ne (Ne.symm hsi), smul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hsi]
      · intro ab hab hne
        have h0 : ab.2 ≠ 0 := fun h2 ↦ hne (Prod.ext (by have := mem_antidiagonal.mp hab; omega) h2)
        rw [ModulePoly.coeff_toPowerSeries, PolynomialModule.lsingle_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm h0, smul_zero, Pi.zero_apply]
      · intro h; exact absurd (mem_antidiagonal.mpr (Nat.add_zero k)) h
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  exact hrepr (F (bPoly j))

end ExplicitFormula

/-! ### Example 4.7: Branched $\mathbb{Z}/4\mathbb{Z}$-Cover of a Two-Edge Graph -/

section Example47

/-- Base Serre graph `X` of Example 4.7: two vertices `0, 1` joined by two geometric edges
(`0, 1` directed from `0` to `1` and `2, 3` their reverses from `1` to `0`). -/
abbrev ex11BaseGraph : SerreGraph where
  V := Fin 2
  E := Fin 4
  src | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
  rev | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  rev_rev := by decide
  rev_ne := by decide

/-- Cyclic group `G = ℤ/4ℤ` (written multiplicatively) of Example 4.7. -/
abbrev ex11Group : Type := Multiplicative (ZMod 4)

/-- Order-two subgroup `G₂ = ⟨2̄⟩ = {0̄, 2̄} ≤ G` of Example 4.7. -/
def ex11Subgroup2 : Subgroup ex11Group := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- Explicit membership characterization `g ∈ ex11Subgroup2 ↔ g = 0̄ ∨ g = 2̄`. -/
theorem mem_ex11Subgroup2_iff (g : ex11Group) :
    g ∈ ex11Subgroup2 ↔ g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 2 := by
  refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ h0 ▸ ⟨0, rfl⟩) (fun h2 ↦ h2 ▸ ⟨1, zpow_one _⟩)⟩
  rintro ⟨n, rfl⟩; dsimp only
  have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  rw [hn, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
  rcases hmod with h | h <;> rw [h] <;> decide

/-- Vertex stabilizer assignment `𝒢(0) = ⊥`, `𝒢(1) = ⟨2̄⟩` of Example 4.7. -/
abbrev ex11Subgroups : Fin 2 → Subgroup ex11Group | 0 => ⊥ | 1 => ex11Subgroup2

/-- Voltage assignment `α : 𝐄_X → G` of Example 4.7 with `α(s₁) = 1̄` and `α(s₂) = 2̄`. -/
abbrev ex11Voltage : Fin 4 → ex11Group
  | 0 => Multiplicative.ofAdd 1 | 1 => Multiplicative.ofAdd 2
  | 2 => Multiplicative.ofAdd (-1) | 3 => Multiplicative.ofAdd (-2)

/-- Verification that `ex11Voltage` satisfies `α(s̄) = α(s)⁻¹`. -/
theorem isVoltageAssignment_ex11Voltage : IsVoltageAssignment ex11BaseGraph ex11Voltage :=
  (isVoltageAssignment_iff ex11BaseGraph ex11Voltage).mpr (by decide)

/-- Branched cover Serre graph `Y = X(G, 𝒢, α)` of Example 4.7. -/
abbrev ex11Graph : SerreGraph :=
  voltageGraph ex11BaseGraph ex11Subgroups ex11Voltage isVoltageAssignment_ex11Voltage

/-- Decidable membership predicate matching `ex11Subgroups v`. -/
abbrev ex11MemSubgroup (v : Fin 2) (x : ex11Group) : Prop :=
  (v = 0 ∧ x = Multiplicative.ofAdd 0) ∨
    (v = 1 ∧ (x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2))

theorem mem_ex11Subgroups_iff (v : Fin 2) (x : ex11Group) :
    x ∈ ex11Subgroups v ↔ ex11MemSubgroup v x := by
  fin_cases v
  · simp [ex11Subgroups, ex11MemSubgroup, Subgroup.mem_bot]
  · simp [ex11Subgroups, ex11MemSubgroup, mem_ex11Subgroup2_iff]

/-- Decidable membership instance for the vertex stabilizers `ex11Subgroups v`. -/
scoped instance instDecidableMemEx11Subgroups (v : Fin 2) :
    DecidablePred (· ∈ ex11Subgroups v) :=
  fun x ↦ decidable_of_iff' _ (mem_ex11Subgroups_iff v x)

/-- Decidable equality on the coset quotients `ex11Group ⧸ ex11Subgroups v`. -/
scoped instance instDecidableEqEx11Quotient (v : Fin 2) :
    DecidableEq (ex11Group ⧸ ex11Subgroups v) := inferInstance

/-- Explicit `Fintype` instance on the vertex set of `ex11Graph`. -/
scoped instance instFintypeEx11GraphV : Fintype ex11Graph.V := instFintypeVoltageVertex
/-- Explicit `Finite` instance on the vertex set of `ex11Graph`. -/
scoped instance instFiniteEx11GraphV : Finite ex11Graph.V := instFiniteVoltageVertex
/-- Explicit `Fintype` instance on the directed edge set of `ex11Graph`. -/
scoped instance instFintypeEx11GraphE : Fintype ex11Graph.E := instFintypeVoltageDart
/-- Explicit `Finite` instance on the directed edge set of `ex11Graph`. -/
scoped instance instFiniteEx11GraphE : Finite ex11Graph.E := instFiniteVoltageDart
/-- Decidable equality on the directed edge set of `ex11Graph`. -/
scoped instance instDecidableEqEx11GraphE : DecidableEq ex11Graph.E := instDecidableEqVoltageDart
/-- Decidable equality on the vertex set of `ex11Graph`. -/
scoped instance instDecidableEqEx11GraphV : DecidableEq ex11Graph.V := instDecidableEqVoltageVertex

theorem ex11_card_subgroup2 : Nat.card ex11Subgroup2 = 2 := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_of_subtype ({Multiplicative.ofAdd 0, Multiplicative.ofAdd 2} : Finset ex11Group)
      (fun g ↦ by simp [mem_ex11Subgroup2_iff])]
  decide

/-- The voltage graph `Y` of Example 4.7 has `6` vertices. -/
theorem ex11_card_vertices : Nat.card ex11Graph.V = 6 := by
  classical
  change Nat.card (VoltageVertex ex11BaseGraph ex11Subgroups) = 6
  rw [Nat.card_congr (voltageVertexEquivSigma ex11BaseGraph ex11Subgroups), Nat.card_sigma,
    Fin.sum_univ_two]
  have hG : Nat.card ex11Group = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have h0 : Nat.card (ex11Group ⧸ ex11Subgroups 0) = 4 := by
    have hmul := Subgroup.card_mul_index (⊥ : Subgroup ex11Group)
    have hbot : Nat.card (⊥ : Subgroup ex11Group) = 1 := by simp
    rw [hbot, hG] at hmul
    dsimp [ex11Subgroups, Subgroup.index] at hmul ⊢; omega
  have h1 : Nat.card (ex11Group ⧸ ex11Subgroups 1) = 2 := by
    have hmul := Subgroup.card_mul_index ex11Subgroup2
    rw [ex11_card_subgroup2, hG] at hmul
    dsimp [ex11Subgroups, Subgroup.index] at hmul ⊢; omega
  omega

/-- The voltage graph `Y` of Example 4.7 has `16` directed edges. -/
theorem ex11_card_darts : Fintype.card ex11Graph.E = 16 := by
  change Fintype.card (VoltageDart ex11BaseGraph ex11Group) = 16
  rw [Fintype.card_congr (voltageDartEquivProd ex11BaseGraph ex11Group)]; decide

/-- The voltage graph `Y` of Example 4.7 has `8` geometric edges. -/
theorem ex11_card_geomEdges : Nat.card ex11Graph.GeomEdge = 8 := by
  have h := two_mul_card_geomEdge ex11Graph; rw [ex11_card_darts] at h; omega

theorem ex11Graph_src_eq_iff (p : ex11Graph.E) (v : Fin 2) (σ : ex11Group) :
    ex11Graph.src p = ⟨v, QuotientGroup.mk σ⟩ ↔
      ex11BaseGraph.src p.edge = v ∧ ex11MemSubgroup v (p.label⁻¹ * σ) := by
  rcases p with ⟨s, τ⟩
  change (⟨ex11BaseGraph.src s, QuotientGroup.mk τ⟩ : VoltageVertex ex11BaseGraph ex11Subgroups) =
    ⟨v, QuotientGroup.mk σ⟩ ↔ _
  by_cases hv : ex11BaseGraph.src s = v
  · subst hv
    simp only [VoltageVertex.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq, mem_ex11Subgroups_iff]
  · exact ⟨fun h ↦ absurd (VoltageVertex.mk.inj h).1 hv, fun h ↦ absurd h.1 hv⟩

theorem ex11Graph_tgt_eq_iff (p : ex11Graph.E) (v : Fin 2) (σ : ex11Group) :
    ex11Graph.tgt p = ⟨v, QuotientGroup.mk σ⟩ ↔
      ex11BaseGraph.tgt p.edge = v ∧
        ex11MemSubgroup v ((p.label * ex11Voltage p.edge)⁻¹ * σ) :=
  ex11Graph_src_eq_iff (ex11Graph.rev p) v σ

theorem ex11_valency_mk (v : Fin 2) (σ : ex11Group) :
    valency ex11Graph ⟨v, QuotientGroup.mk σ⟩ =
      ((Finset.univ : Finset (Fin 4 × ex11Group)).filter fun p ↦
        ex11BaseGraph.src p.1 = v ∧ ex11MemSubgroup v (p.2⁻¹ * σ)).card := by
  classical
  rw [valency_eq_card_outgoingDarts ex11Graph (⟨v, QuotientGroup.mk σ⟩ : ex11Graph.V)]
  refine Finset.card_bij (fun p _ ↦ (p.edge, p.label)) ?_ ?_ ?_
  · intro p hp
    rw [mem_outgoingDarts ex11Graph (⟨v, QuotientGroup.mk σ⟩ : ex11Graph.V) p,
      ex11Graph_src_eq_iff] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact VoltageDart.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · rintro ⟨s, τ⟩ hp
    exact ⟨⟨s, τ⟩, (mem_outgoingDarts ex11Graph _ _).mpr
      ((ex11Graph_src_eq_iff ⟨s, τ⟩ v σ).mpr (Finset.mem_filter.mp hp).2), rfl⟩

theorem ex11_adjCount_mk
    (v₁ : Fin 2) (σ₁ : ex11Group) (v₂ : Fin 2) (σ₂ : ex11Group) :
    adjCount ex11Graph ⟨v₁, QuotientGroup.mk σ₁⟩ ⟨v₂, QuotientGroup.mk σ₂⟩ =
      ((Finset.univ : Finset (Fin 4 × ex11Group)).filter fun p ↦
        (ex11BaseGraph.src p.1 = v₂ ∧ ex11MemSubgroup v₂ (p.2⁻¹ * σ₂)) ∧
        (ex11BaseGraph.tgt p.1 = v₁ ∧
          ex11MemSubgroup v₁ ((p.2 * ex11Voltage p.1)⁻¹ * σ₁))).card := by
  let w₁ : ex11Graph.V := ⟨v₁, QuotientGroup.mk σ₁⟩
  let w₂ : ex11Graph.V := ⟨v₂, QuotientGroup.mk σ₂⟩
  change adjCount ex11Graph w₁ w₂ = _
  rw [adjCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.edge, p.label)) ?_ ?_ ?_
  · intro p hp; obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp hp
    rw [ex11Graph_src_eq_iff] at hs; rw [ex11Graph_tgt_eq_iff] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact VoltageDart.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · rintro ⟨s, τ⟩ hp; obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨s, τ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ex11Graph_src_eq_iff ⟨s, τ⟩ v₂ σ₂).mpr hs,
      (ex11Graph_tgt_eq_iff ⟨s, τ⟩ v₁ σ₁).mpr ht⟩, rfl⟩

/-- Quotient isomorphism `Y_G ≃ X` for Example 4.7. -/
@[expose] def ex11QuotIso : (quotientGraph ex11Group ex11Graph).Iso ex11BaseGraph where
  equivV :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun w : ex11Graph.V ↦ w.base)
        fun _ _ ⟨_, hh⟩ ↦ (VoltageVertex.mk.inj hh).1.symm
      invFun := fun v ↦ Quotient.mk (MulAction.orbitRel ex11Group ex11Graph.V) ⟨v, 1⟩
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h w =>
          rcases w with ⟨v, c⟩
          induction c using Quotient.inductionOn' with
          | h σ =>
            exact Quotient.sound ⟨σ⁻¹, by
              change (⟨v, QuotientGroup.mk (σ⁻¹ * σ)⟩ : ex11Graph.V) = ⟨v, 1⟩
              rw [inv_mul_cancel]; rfl⟩
      right_inv := fun _ ↦ rfl }
  equivE :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun p : ex11Graph.E ↦ p.edge)
        fun _ _ ⟨_, hh⟩ ↦ (VoltageDart.mk.inj hh).1.symm
      invFun := fun s ↦ Quotient.mk (MulAction.orbitRel ex11Group ex11Graph.E) ⟨s, 1⟩
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h p =>
          rcases p with ⟨s, σ⟩
          exact Quotient.sound ⟨σ⁻¹, VoltageDart.ext rfl (inv_mul_cancel σ)⟩
      right_inv := fun _ ↦ rfl }
  map_src x := by induction x using Quotient.inductionOn' with | h _ => rfl
  map_rev x := by induction x using Quotient.inductionOn' with | h _ => rfl

/-- Orbit-representative section `w₁ = (v₁, 0̄)`, `w₂ = (v₂, G₂)` of Example 4.7. -/
@[expose] def ex11Rep (q : (quotientGraph ex11Group ex11Graph).V) : ex11Graph.V :=
  ⟨ex11QuotIso.equivV q, 1⟩

theorem ex11Rep_spec (q : (quotientGraph ex11Group ex11Graph).V) :
    Quotient.mk (MulAction.orbitRel ex11Group ex11Graph.V) (ex11Rep q) = q :=
  ex11QuotIso.equivV.symm_apply_apply q

theorem ex11_subgroupNorm_top (K : Type*) [CommRing K] :
    subgroupNorm K (⊤ : Subgroup ex11Group) =
      MonoidAlgebra.single (Multiplicative.ofAdd 0) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 3) 1 := by
  let _ := Fintype.ofFinite (⊤ : Subgroup ex11Group)
  rw [subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  let eTop : ex11Group ≃ (⊤ : Subgroup ex11Group) :=
    ⟨fun g ↦ ⟨g, Subgroup.mem_top g⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp eTop]
  simp only [eTop, Equiv.coe_fn_mk, MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply]
  let eFin : Fin 4 ≃ ex11Group := (ZMod.finEquiv 4).toEquiv.trans Multiplicative.ofAdd
  rw [← Equiv.sum_comp eFin, Fin.sum_univ_four]; rfl

theorem ex11_subgroupIdem_bot (K : Type*) [Field K] :
    subgroupIdem K (⊥ : Subgroup ex11Group) = 1 := by
  classical
  let _ := Fintype.ofFinite (⊥ : Subgroup ex11Group)
  rw [subgroupIdem_def, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  have hcard : Nat.card (⊥ : Subgroup ex11Group) = 1 := by simp
  let uBot : Unique (⊥ : Subgroup ex11Group) :=
    ⟨⟨⟨1, Subgroup.one_mem _⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx)⟩
  rw [hcard, @Finset.univ_unique _ _ uBot, Finset.sum_singleton]
  simp only [Nat.cast_one, inv_one, one_smul, MonoidHom.one_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.one_def]
  rfl

theorem ex11_subgroupIdem_subgroup2 (K : Type*) [Field K] :
    subgroupIdem K ex11Subgroup2 =
      (2 : K)⁻¹ • (MonoidAlgebra.single (Multiplicative.ofAdd 0) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) 1) := by
  have h20 : (Multiplicative.ofAdd 2 : ex11Group) ≠ Multiplicative.ofAdd 0 := by decide
  let e2 : Fin 2 ≃ ex11Subgroup2 :=
    { toFun := fun | 0 => ⟨Multiplicative.ofAdd 0, (mem_ex11Subgroup2_iff _).mpr (Or.inl rfl)⟩
                   | 1 => ⟨Multiplicative.ofAdd 2, (mem_ex11Subgroup2_iff _).mpr (Or.inr rfl)⟩
      invFun := fun h ↦ if h.1 = Multiplicative.ofAdd 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨g, hg⟩ ↦ by
        rcases (mem_ex11Subgroup2_iff g).mp hg with rfl | rfl
        · exact Subtype.ext rfl
        · apply Subtype.ext
          have hidx : (if (Multiplicative.ofAdd 2 : ex11Group) = Multiplicative.ofAdd 0
              then (0 : Fin 2) else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h h20
          dsimp only; rw [hidx] }
  classical
  let _ := Fintype.ofFinite ex11Subgroup2
  rw [subgroupIdem_def, ex11_card_subgroup2, Nat.cast_ofNat, subgroupNorm_eq_subgroupCharSum,
    TauCeti.subgroupCharSum_def]; congr 1
  rw [← Equiv.sum_comp e2, Fin.sum_univ_two]; simp [e2, MonoidAlgebra.of_apply]

/-- Explicit `2 × 2` equivariant adjacency matrix `𝐀 = !![0, N_G; 2⁻¹ • N_G, 0]` of Example 4.7. -/
theorem ex11_equivAdjMatrix (K : Type*) [Field K] :
    (equivAdjMatrix K ex11Group ex11Graph ex11Rep).submatrix
        ex11QuotIso.equivV.symm ex11QuotIso.equivV.symm =
      !![0, subgroupNorm K (⊤ : Subgroup ex11Group);
         (2 : K)⁻¹ • subgroupNorm K (⊤ : Subgroup ex11Group), 0] := by
  have hstab_v (i : Fin 2) :
      MulAction.stabilizer ex11Group (ex11Rep (ex11QuotIso.equivV.symm i)) = ex11Subgroups i :=
    stabilizer_voltageGraph_vertex ex11BaseGraph ex11Subgroups i 1
  have hsum_top : (∑ σ : ex11Group, MonoidAlgebra.single σ⁻¹ (1 : K)) =
      subgroupNorm K (⊤ : Subgroup ex11Group) := by
    rw [Fintype.sum_equiv (Equiv.inv ex11Group) _ (fun σ ↦ MonoidAlgebra.single σ (1 : K))
      (fun _ ↦ by simp), ex11_subgroupNorm_top]
    let eFin : Fin 4 ≃ ex11Group := (ZMod.finEquiv 4).toEquiv.trans Multiplicative.ofAdd
    rw [← Equiv.sum_comp eFin, Fin.sum_univ_four]; rfl
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, equivAdjMatrix_apply, ellMap_permBasisVec, hstab_v]
  · have hadj (σ : ex11Group) :
        adjCount ex11Graph (ex11Rep (ex11QuotIso.equivV.symm 0))
          (σ • ex11Rep (ex11QuotIso.equivV.symm 0)) = 0 := by
      change adjCount ex11Graph ⟨0, QuotientGroup.mk 1⟩ ⟨0, QuotientGroup.mk (σ * 1)⟩ = 0
      rw [ex11_adjCount_mk]; revert σ; decide
    simp [hadj]
  · have hadj (σ : ex11Group) :
        adjCount ex11Graph (ex11Rep (ex11QuotIso.equivV.symm 0))
          (σ • ex11Rep (ex11QuotIso.equivV.symm 1)) = 1 := by
      change adjCount ex11Graph ⟨0, QuotientGroup.mk 1⟩ ⟨1, QuotientGroup.mk (σ * 1)⟩ = 1
      rw [ex11_adjCount_mk]; revert σ; decide
    simp [hadj, hsum_top]
  · have hadj (σ : ex11Group) :
        adjCount ex11Graph (ex11Rep (ex11QuotIso.equivV.symm 1))
          (σ • ex11Rep (ex11QuotIso.equivV.symm 0)) = 1 := by
      change adjCount ex11Graph ⟨1, QuotientGroup.mk 1⟩ ⟨0, QuotientGroup.mk (σ * 1)⟩ = 1
      rw [ex11_adjCount_mk]; revert σ; decide
    have hcard : Nat.card (ex11Subgroups 1) = 2 := ex11_card_subgroup2
    simp [hadj, hcard, hsum_top]
  · have hadj (σ : ex11Group) :
        adjCount ex11Graph (ex11Rep (ex11QuotIso.equivV.symm 1))
          (σ • ex11Rep (ex11QuotIso.equivV.symm 1)) = 0 := by
      change adjCount ex11Graph ⟨1, QuotientGroup.mk 1⟩ ⟨1, QuotientGroup.mk (σ * 1)⟩ = 0
      rw [ex11_adjCount_mk]; revert σ; decide
    simp [hadj]

/-- Explicit `2 × 2` equivariant matrix `𝐐 = !![1, 0; 0, 3 • e_{G₂}]` of Example 4.7. -/
theorem ex11_equivQMatrix (K : Type*) [Field K]
    [DecidableEq (quotientGraph ex11Group ex11Graph).V] :
    (equivQMatrix K ex11Group ex11Graph ex11Rep).submatrix
        ex11QuotIso.equivV.symm ex11QuotIso.equivV.symm =
      !![1, 0; 0, (3 : K) • subgroupIdem K ex11Subgroup2] := by
  have hrep_v (i : Fin 2) : ex11Rep (ex11QuotIso.equivV.symm i) = (⟨i, 1⟩ : ex11Graph.V) := rfl
  have hstab (i : Fin 2) :
      orbitStabilizer ex11Group (ex11QuotIso.equivV.symm i) = ex11Subgroups i := by
    rw [← ex11Rep_spec (ex11QuotIso.equivV.symm i), orbitStabilizer_mk, hrep_v]
    exact stabilizer_voltageGraph_vertex ex11BaseGraph ex11Subgroups i 1
  have hval0 : valency ex11Graph (⟨0, 1⟩ : ex11Graph.V) = 2 := by
    change valency ex11Graph ⟨0, QuotientGroup.mk 1⟩ = 2; rw [ex11_valency_mk]; decide
  have hval1 : valency ex11Graph (⟨1, 1⟩ : ex11Graph.V) = 4 := by
    change valency ex11Graph ⟨1, QuotientGroup.mk 1⟩ = 4; rw [ex11_valency_mk]; decide
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.submatrix_apply, equivQMatrix_apply_eq, Fin.zero_eta, hrep_v, hval0, hstab,
      ex11Subgroups, ex11_subgroupIdem_bot, Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  · have hne : ex11QuotIso.equivV.symm 0 ≠ ex11QuotIso.equivV.symm 1 := fun h ↦ by
      simpa using ex11QuotIso.equivV.symm.injective h
    simp [Matrix.submatrix_apply, hne]
  · have hne : ex11QuotIso.equivV.symm 1 ≠ ex11QuotIso.equivV.symm 0 := fun h ↦ by
      simpa using ex11QuotIso.equivV.symm.injective h
    simp [Matrix.submatrix_apply, hne]
  · simp only [Matrix.submatrix_apply, equivQMatrix_apply_eq, Fin.mk_one, hrep_v, hval1, hstab,
      ex11Subgroups, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Algebra.smul_def, map_ofNat]; norm_num

/-- Example 4.7: explicit polynomial formula
`η_Y(u) = 1 + 2⁻¹ (0̄ - 4·1̄ - 2̄ - 4·3̄) u² + (3/2) (0̄ + 2̄) u⁴ ∈ K[G][u]`. -/
theorem ex11_equivEta (K : Type*) [Field K] [CharZero K] :
    equivEta K ex11Group ex11Graph =
      1 + Polynomial.C ((2 : K)⁻¹ •
          (MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : K) -
            (4 : K) • MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : K) -
            MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : K) -
            (4 : K) • MonoidAlgebra.single (Multiplicative.ofAdd 3) (1 : K))) *
          Polynomial.X ^ 2 +
        Polynomial.C (((3 : K) / 2) •
          (MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : K) +
            MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : K))) *
          Polynomial.X ^ 4 := by
  classical
  let _ : Fintype (quotientGraph ex11Group ex11Graph).V :=
    Fintype.ofEquiv (Fin 2) ex11QuotIso.equivV.symm
  rw [equi_exp K ex11Group ex11Graph ex11Rep ex11Rep_spec,
    ← Matrix.det_submatrix_equiv_self ex11QuotIso.equivV.symm]
  have hsub :
      (1 - (equivAdjMatrix K ex11Group ex11Graph ex11Rep).map
          (fun r ↦ Polynomial.C r * Polynomial.X) +
        (equivQMatrix K ex11Group ex11Graph ex11Rep).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2)).submatrix
        ex11QuotIso.equivV.symm ex11QuotIso.equivV.symm =
      1 - ((equivAdjMatrix K ex11Group ex11Graph ex11Rep).submatrix
          ex11QuotIso.equivV.symm ex11QuotIso.equivV.symm).map
          (fun r ↦ Polynomial.C r * Polynomial.X) +
        ((equivQMatrix K ex11Group ex11Graph ex11Rep).submatrix
          ex11QuotIso.equivV.symm ex11QuotIso.equivV.symm).map
          (fun r ↦ Polynomial.C r * Polynomial.X ^ 2) := by
    apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, ex11_equivAdjMatrix, ex11_equivQMatrix, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply,
    Fin.zero_eq_one_iff, one_ne_zero, ↓reduceIte, map_zero,
    zero_mul, sub_zero, zero_sub, add_zero, map_one, one_mul]
  norm_num only [↓reduceIte, zero_sub]
  simp only [one_div]
  have hsq : subgroupNorm K (⊤ : Subgroup ex11Group) * subgroupNorm K (⊤ : Subgroup ex11Group) =
      (4 : K) • subgroupNorm K (⊤ : Subgroup ex11Group) := by
    rw [subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_mul_self,
      ← Nat.cast_smul_eq_nsmul K]
    have htop : Nat.card (⊤ : Subgroup ex11Group) = 4 := by
      rw [Subgroup.card_top, Nat.card_eq_fintype_card]; decide
    rw [htop, Nat.cast_ofNat]
  have hprod : (-(Polynomial.C (subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X)) *
      (-(Polynomial.C ((2 : K)⁻¹ • subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X)) =
      Polynomial.C ((2 : K) • subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X ^ 2 := by
    calc (-(Polynomial.C (subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X)) *
          (-(Polynomial.C ((2 : K)⁻¹ • subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X))
      _ = Polynomial.C (subgroupNorm K (⊤ : Subgroup ex11Group) *
            ((2 : K)⁻¹ • subgroupNorm K (⊤ : Subgroup ex11Group))) * Polynomial.X ^ 2 := by
          rw [neg_mul_neg, mul_mul_mul_comm, ← Polynomial.C_mul, sq]
      _ = Polynomial.C ((2 : K) • subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X ^ 2 := by
          rw [mul_smul_comm, hsq, smul_smul]; norm_num
  rw [hprod]
  have hpoly : (1 + Polynomial.X ^ 2) *
      (1 + Polynomial.C ((3 : K) • subgroupIdem K ex11Subgroup2) * Polynomial.X ^ 2) -
      Polynomial.C ((2 : K) • subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X ^ 2 =
      1 + Polynomial.C (1 + (3 : K) • subgroupIdem K ex11Subgroup2 -
          (2 : K) • subgroupNorm K (⊤ : Subgroup ex11Group)) * Polynomial.X ^ 2 +
        Polynomial.C ((3 : K) • subgroupIdem K ex11Subgroup2) * Polynomial.X ^ 4 := by
    rw [map_sub, map_add, map_one]; ring
  rw [hpoly]; congr 2
  · apply congrArg (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)
    rw [ex11_subgroupIdem_subgroup2, ex11_subgroupNorm_top, MonoidAlgebra.one_def]
    have h0 : (1 : ex11Group) = Multiplicative.ofAdd 0 := rfl
    rw [h0]
    let l (g : ex11Group) : MonoidAlgebra K ex11Group →ₗ[K] K :=
      { toFun := fun x ↦ x.coeff g, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hl (x y : MonoidAlgebra K ex11Group) (h : ∀ g, l g x = l g y) : x = y := by
      apply MonoidAlgebra.ext; ext g; exact h g
    refine hl _ _ fun g ↦ ?_
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    have _ : (2 : K) ≠ 0 := two_ne_zero
    field_simp; ring
  · congr 1
    rw [ex11_subgroupIdem_subgroup2, smul_smul, div_eq_mul_inv]

end Example47

end
end Papers.arxiv_2508_07373
