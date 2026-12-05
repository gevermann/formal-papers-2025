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

public import Papers.arxiv_2508_07373.ArtinLFunction
public import Papers.arxiv_2508_07373.EquivariantExplicit
import Mathlib.LinearAlgebra.Matrix.Block
/-!
# Ihara $L$-Functions, Voltage Assignments, and Zakharov's Determinant Formula
Formalizes §6.2 of Gambheera and Vallières (`arXiv:2508.07373v1`) under standard
Lean axioms over arbitrary characteristic-zero fields $K$ and commutative coefficient rings $R$.
## Main declarations
- `voltageBaseVertex`, `voltageOrbitEquiv`, `voltageOrbitRep`, `exp_adj_op_ring`, `exp_adj_op`,
  `map_int_exp_adj_op_coeff`: orbit representatives $w_v = (v, G_v)$ and adjacency expansion.
- `voltageAdjMatrix`, `voltageNormMatrix`, `voltageXiMatrix`, `voltageXiPoly`, `voltageXiPolyK`,
  `voltageZPoly`: voltage matrices $\mathbf{A}_\alpha, \mathbf{C}$, $\xi_Y(u)$, and $z(u, \psi)$.
- `voltageRamifiedCount`, `UnramifiedFor`, `link_zak`, `link_zak_unramified`,
  `eval_one_artinHChar_voltage`, `voltageZPoly_eq_det_transpose`, `iharaLCharUnit_inv_voltage`:
  ramified comparison, unramified submatrix formula, $u = 1$ value, and Zakharov's formula.
- `ex11_voltageXiPoly`, `ex67Char0`–`ex67Char3`, `ex67_ramifiedCount`, `ex67_voltageZPoly`,
  `ex67_voltageZPoly_eq_artinHChar`: explicit $\mathbb{Z}/4\mathbb{Z}$ cover computations.
## Source correspondence
- §6.2, Proposition 6.4: `exp_adj_op_ring`, `exp_adj_op`.
- Definition 6.5: `voltageAdjMatrix`, `voltageNormMatrix`, `voltageXiPoly`,
  `voltageZPoly`.
- Theorem 6.6 & lines 1841–1853: `link_zak`, `link_zak_unramified`,
  `eval_one_artinHChar_voltage`, `voltageZPoly_eq_det_transpose`, `iharaLCharUnit_inv_voltage`.
- Example 6.7: `ex11_voltageAdjMatrix`, `ex11_voltageNormMatrix`, `ex11_degMatrix`,
  `ex11_voltageXiPoly`, `ex67_ramifiedCount`, `ex67_voltageZPoly`,
  `ex67_voltageZPoly_eq_artinHChar`.
## Formalization Notes
None.
-/
public section
open scoped BigOperators Matrix PowerSeries Polynomial
namespace Papers.arxiv_2508_07373
noncomputable section
open Finset Polynomial TauCeti TauCeti.SerreGraph
/-! ### §6.2 Canonical Orbit Representatives and Equivariant Adjacency Expansion -/
/-- Finiteness of `(voltageGraph X 𝒢 α hα).V` for finite `X.V` and `G`. -/
scoped instance instFiniteVoltageGraphV {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} {α : X.E → G} {hα : IsVoltageAssignment X α} [Finite X.V] [Finite G] :
    Finite (voltageGraph X 𝒢 α hα).V := instFiniteVoltageVertex
/-- Finiteness of `(voltageGraph X 𝒢 α hα).E` for finite `X.E` and `G`. -/
scoped instance instFiniteVoltageGraphE {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} {α : X.E → G} {hα : IsVoltageAssignment X α} [Finite X.E] [Finite G] :
    Finite (voltageGraph X 𝒢 α hα).E := instFiniteVoltageDart
/-- `Fintype` instance on `(voltageGraph X 𝒢 α hα).E` from `[Fintype X.E]` and `[Fintype G]`. -/
scoped instance instFintypeVoltageGraphE {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} {α : X.E → G} {hα : IsVoltageAssignment X α} [Fintype X.E] [Fintype G] :
    Fintype (voltageGraph X 𝒢 α hα).E := instFintypeVoltageDart
section VoltageOrbitGroup
variable (X : SerreGraph) {G : Type*} [Group G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
  (hα : IsVoltageAssignment X α)
/-- Canonical vertex section `w_v = (v, G_v)` in the voltage graph `Y = X(G, 𝒢, α)`. -/
def voltageBaseVertex (v : X.V) : (voltageGraph X 𝒢 α hα).V := ⟨v, QuotientGroup.mk 1⟩
theorem voltageBaseVertex_def (v : X.V) : voltageBaseVertex X 𝒢 α hα v =
    (⟨v, QuotientGroup.mk 1⟩ : VoltageVertex X 𝒢) := by unfold voltageBaseVertex; rfl
@[simp] theorem voltageBaseVertex_base (v : X.V) :
    (voltageBaseVertex X 𝒢 α hα v).base = v := by rw [voltageBaseVertex_def]
@[simp] theorem voltageBaseVertex_coset (v : X.V) :
    (voltageBaseVertex X 𝒢 α hα v).coset = QuotientGroup.mk 1 := by rw [voltageBaseVertex_def]
/-- Every vertex `w = (v, σ G_v)` of `X(G, 𝒢, α)` lies in the `G`-orbit of `w_v = (v, G_v)`. -/
theorem exists_smul_voltageBaseVertex_eq (w : (voltageGraph X 𝒢 α hα).V) :
    ∃ σ : G, σ • voltageBaseVertex X 𝒢 α hα w.base = w := by
  rcases w with ⟨v, c⟩; refine Quotient.inductionOn' c fun σ ↦ ⟨σ, by
    change (⟨v, QuotientGroup.mk (σ * 1)⟩ : VoltageVertex X 𝒢) = _; rw [mul_one]⟩
end VoltageOrbitGroup
section VoltageOrbitCommGroup
variable (X : SerreGraph) {G : Type*} [CommGroup G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
  (hα : IsVoltageAssignment X α)
@[simp] theorem stabilizer_voltageBaseVertex (v : X.V) :
    MulAction.stabilizer G (voltageBaseVertex X 𝒢 α hα v) = 𝒢 v :=
  stabilizer_voltageGraph_vertex X 𝒢 v (QuotientGroup.mk 1)
/-- Canonical equivalence `(G \ Y).V ≃ X.V` for `Y = X(G, 𝒢, α)`, sending `⟦w_v⟧` to `v`. -/
def voltageOrbitEquiv : (quotientGraph G (voltageGraph X 𝒢 α hα)).V ≃ X.V where
  toFun q := Quotient.liftOn' q (fun w : VoltageVertex X 𝒢 ↦ w.base)
    fun _ _ ⟨_, hh⟩ ↦ (VoltageVertex.mk.inj hh).1.symm
  invFun v := Quotient.mk _ (voltageBaseVertex X 𝒢 α hα v)
  left_inv q := Quotient.inductionOn' q fun ⟨v, c⟩ ↦ Quotient.inductionOn' c fun σ ↦
    Quotient.sound ⟨σ⁻¹, by change (⟨v, QuotientGroup.mk (σ⁻¹ * σ)⟩ : VoltageVertex X 𝒢) =
      ⟨v, QuotientGroup.mk 1⟩; rw [inv_mul_cancel]⟩
  right_inv _ := rfl
@[simp] theorem voltageOrbitEquiv_mk (w : (voltageGraph X 𝒢 α hα).V) : voltageOrbitEquiv X 𝒢 α hα
    (Quotient.mk (MulAction.orbitRel G (voltageGraph X 𝒢 α hα).V) w) = w.base := by
  unfold voltageOrbitEquiv; rfl
@[simp] theorem voltageOrbitEquiv_symm_apply (v : X.V) : (voltageOrbitEquiv X 𝒢 α hα).symm v =
    Quotient.mk (MulAction.orbitRel G (voltageGraph X 𝒢 α hα).V)
      (voltageBaseVertex X 𝒢 α hα v) := by unfold voltageOrbitEquiv; rfl
/-- Complete `G`-orbit representative section `(quotientGraph G Y).V → Y.V` from `w_v`. -/
def voltageOrbitRep (q : (quotientGraph G (voltageGraph X 𝒢 α hα)).V) :
    (voltageGraph X 𝒢 α hα).V := voltageBaseVertex X 𝒢 α hα (voltageOrbitEquiv X 𝒢 α hα q)
theorem voltageOrbitRep_def (q : (quotientGraph G (voltageGraph X 𝒢 α hα)).V) : voltageOrbitRep
    X 𝒢 α hα q = voltageBaseVertex X 𝒢 α hα (voltageOrbitEquiv X 𝒢 α hα q) := by
  unfold voltageOrbitRep; rfl
@[simp] theorem quotient_mk_voltageOrbitRep (q : (quotientGraph G (voltageGraph X 𝒢 α hα)).V) :
    Quotient.mk (MulAction.orbitRel G (voltageGraph X 𝒢 α hα).V)
      (voltageOrbitRep X 𝒢 α hα q) = q := (voltageOrbitEquiv X 𝒢 α hα).symm_apply_apply q
theorem voltageOrbitRep_symm (v : X.V) : voltageOrbitRep X 𝒢 α hα
    ((voltageOrbitEquiv X 𝒢 α hα).symm v) = voltageBaseVertex X 𝒢 α hα v := by
  rw [voltageOrbitRep_def, Equiv.apply_symm_apply]
end VoltageOrbitCommGroup
/-- Isomorphic finite Serre graphs have equal Euler characteristics. -/
theorem serreGraphIso_eulerChar_eq {Y Z : SerreGraph} [Finite Y.V] [Finite Y.E] [Finite Z.V]
    [Finite Z.E] (e : Y.Iso Z) : eulerChar Y = eulerChar Z := by
  classical
  let _ := Fintype.ofFinite Y.V; let _ := Fintype.ofFinite Y.E
  let _ := Fintype.ofFinite Z.V; let _ := Fintype.ofFinite Z.E
  have hE : 2 * Nat.card Y.GeomEdge = 2 * Nat.card Z.GeomEdge := by
    rw [two_mul_card_geomEdge, two_mul_card_geomEdge]; exact Fintype.card_congr e.equivE
  rw [eul_form, eul_form, Fintype.card_congr e.equivV,
    show Nat.card Y.GeomEdge = Nat.card Z.GeomEdge by omega]
/-- `G \ X(G, 𝒢, α)` and `X` have the same Euler characteristic via `quotientTopVoltageGraphIso`. -/
theorem eulerChar_quotientGraph_voltageGraph (X : SerreGraph) [Finite X.V] [Finite X.E]
    {G : Type*} [CommGroup G] [Finite G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
    (hα : IsVoltageAssignment X α) :
    eulerChar (quotientGraph G (voltageGraph X 𝒢 α hα)) = eulerChar X := by
  have _ : Finite (quotientGraph G (voltageGraph X 𝒢 α hα)).V := Quotient.finite _
  have _ : Finite (quotientGraph G (voltageGraph X 𝒢 α hα)).E := Quotient.finite _
  exact serreGraphIso_eulerChar_eq (quotientTopVoltageGraphIso X 𝒢 α hα)
private lemma coeff_subgroupNorm {R G : Type*} [Semiring R] [Group G] [Fintype G] (H : Subgroup G)
    (g : G) [Decidable (g ∈ H)] : (subgroupNorm R H).coeff g = if g ∈ H then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite H
  rw [subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_coeff]; split_ifs <;> simp
/-- Explicit sum formula `N_H = ∑_{h ∈ H} h` in `R[G]` over any semiring `R`. -/
theorem subgroupNorm_eq_sum_filter (R : Type*) [Semiring R] {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] :
    subgroupNorm R H = ∑ h ∈ Finset.univ.filter (· ∈ H), MonoidAlgebra.single h (1 : R) := by
  let _ : Fintype H := Fintype.ofFinset (univ.filter (· ∈ H)) (by simp)
  rw [subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def]
  exact sum_bij (fun (h : H) _ ↦ (h : G)) (fun h _ ↦ mem_filter.mpr ⟨mem_univ _, h.2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun g hg ↦ ⟨⟨g, (mem_filter.mp hg).2⟩, mem_univ _, rfl⟩)
    fun _ _ ↦ by simp [MonoidAlgebra.of_apply]
/-- Mapping `subgroupNorm R₁ H` along `MonoidAlgebra.mapRingHom G f` gives `subgroupNorm R₂ H`. -/
theorem mapRingHom_subgroupNorm {R₁ R₂ G : Type*} [Semiring R₁] [Semiring R₂] [Group G]
    [Fintype G] (f : R₁ →+* R₂) (H : Subgroup G) :
    MonoidAlgebra.mapRingHom G f (subgroupNorm R₁ H) = subgroupNorm R₂ H := by
  classical
  exact MonoidAlgebra.ext (Finsupp.ext fun g ↦ by
    change (MonoidAlgebra.mapRingHom G f (subgroupNorm R₁ H)).coeff g = (subgroupNorm R₂ H).coeff g
    rw [MonoidAlgebra.coeff_mapRingHom, coeff_subgroupNorm, coeff_subgroupNorm]; split_ifs <;> simp)
/-- Expansion of `equivAdjOp` on `w_j = (v_j, G_j)` in `X(G, 𝒢, α)` over any commutative ring. -/
theorem exp_adj_op_ring (R : Type*) [CommRing R] (X : SerreGraph) [Fintype X.V] [DecidableEq X.V]
    [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
    (hα : IsVoltageAssignment X α) (v_j : X.V) :
    equivAdjOp R G (voltageGraph X 𝒢 α hα) (permBasisVec R G (voltageBaseVertex X 𝒢 α hα v_j)) =
      ∑ v_i : X.V, (∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
        MonoidAlgebra.single (α s) (1 : R) * subgroupNorm R (𝒢 v_j)) •
        permBasisVec R G (voltageBaseVertex X 𝒢 α hα v_i) := by
  classical
  rw [equivAdjOp_permBasisVec]; let Y := voltageGraph X 𝒢 α hα
  let S := (univ.filter fun s : X.E ↦ X.src s = v_j) ×ˢ univ.filter (· ∈ 𝒢 v_j)
  let mkE (p : X.E × G) : Y.E := VoltageDart.mk p.1 p.2
  have hbij : (∑ e ∈ outgoingDarts Y (voltageBaseVertex X 𝒢 α hα v_j),
        permBasisVec R G (Y.tgt e)) = ∑ p ∈ S, permBasisVec R G (Y.tgt (mkE p)) := by
    symm; refine sum_bij (fun p _ ↦ mkE p) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨s, h⟩ hp; rcases mem_product.mp hp with ⟨hs, hh⟩; rw [mem_outgoingDarts Y]
      change (⟨X.src s, QuotientGroup.mk h⟩ : VoltageVertex X 𝒢) = ⟨v_j, QuotientGroup.mk 1⟩
      rw [(mem_filter.mp hs).2]; congr 1
      exact (QuotientGroup.eq_one_iff h).mpr (mem_filter.mp hh).2
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact Prod.ext (VoltageDart.mk.inj h).1 (VoltageDart.mk.inj h).2
    · intro e he; rw [mem_outgoingDarts Y] at he; rcases e with ⟨s, h⟩
      change (⟨X.src s, QuotientGroup.mk h⟩ : VoltageVertex X 𝒢) = ⟨v_j, QuotientGroup.mk 1⟩ at he
      have hs' : X.src s = v_j := (VoltageVertex.mk.inj he).1; subst hs'
      exact ⟨(s, h), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _,
        (QuotientGroup.eq_one_iff h).mp (eq_of_heq (VoltageVertex.mk.inj he).2)⟩⟩, rfl⟩
  rw [hbij, sum_product]
  have hinner (s : X.E) : (∑ h ∈ univ.filter (· ∈ 𝒢 v_j),
        permBasisVec R G (Y.tgt (mkE (s, h)))) = (MonoidAlgebra.single (α s) (1 : R) *
        subgroupNorm R (𝒢 v_j)) • permBasisVec R G (voltageBaseVertex X 𝒢 α hα (X.tgt s)) := by
    rw [subgroupNorm_eq_sum_filter R (𝒢 v_j), mul_sum, sum_smul]; refine sum_congr rfl fun h _ ↦ ?_
    rw [show Y.tgt (mkE (s, h)) = (α s * h) • voltageBaseVertex X 𝒢 α hα (X.tgt s) by
      change (⟨X.tgt s, QuotientGroup.mk (h * α s)⟩ : VoltageVertex X 𝒢) =
        ⟨X.tgt s, QuotientGroup.mk ((α s * h) * 1)⟩; rw [mul_one, mul_comm],
      MonoidAlgebra.single_mul_single, one_mul, single_smul_permBasisVec, one_smul]
  simp_rw [hinner]; rw [← sum_fiberwise_of_maps_to (g := X.tgt)
    (s := univ.filter fun s ↦ X.src s = v_j) (t := univ) fun _ _ ↦ mem_univ _]
  refine sum_congr rfl fun v_i _ ↦ ?_; rw [filter_filter, sum_smul]
  exact sum_congr rfl fun s hs ↦ by rw [(mem_filter.mp hs).2.2]
/-- Expansion of `equivAdjOp` on `w_j = (v_j, G_j)` in `X(G, 𝒢, α)` over a field `K`. -/
theorem exp_adj_op (K : Type*) [Field K] (X : SerreGraph) [Fintype X.V] [DecidableEq X.V]
    [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
    (hα : IsVoltageAssignment X α) (v_j : X.V) :
    equivAdjOp K G (voltageGraph X 𝒢 α hα) (permBasisVec K G (voltageBaseVertex X 𝒢 α hα v_j)) =
      ∑ v_i : X.V, (∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
        MonoidAlgebra.single (α s) (1 : K) * subgroupNorm K (𝒢 v_j)) •
        permBasisVec K G (voltageBaseVertex X 𝒢 α hα v_i) := exp_adj_op_ring K X 𝒢 α hα v_j
/-- Integral-group-ring lift of the expansion coefficients `λ_{ij}` from `ℤ[G]` to `R[G]`. -/
theorem map_int_exp_adj_op_coeff (R : Type*) [CommRing R] (X : SerreGraph) [DecidableEq X.V]
    [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
    (v_i v_j : X.V) : MonoidAlgebra.mapRingHom G (Int.castRingHom R)
      (∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
        MonoidAlgebra.single (α s) (1 : ℤ) * subgroupNorm ℤ (𝒢 v_j)) =
      ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
        MonoidAlgebra.single (α s) (1 : R) * subgroupNorm R (𝒢 v_j) := by
  rw [map_sum]; exact sum_congr rfl fun s _ ↦ by
    rw [map_mul, mapRingHom_subgroupNorm, MonoidAlgebra.mapRingHom_single, map_one]
/-! ### §6.2 Voltage Matrices, $\xi_Y(u)$, and Character Polynomial $z(u, \psi)$ -/
section AdjMatrix
variable (R : Type*) [CommRing R] (X : SerreGraph) [Fintype X.E] [DecidableEq X.V] {G : Type*}
  (α : X.E → G)
/-- Voltage-weighted adjacency matrix `𝐀_α ∈ M_{V_X}(R[G])`. -/
def voltageAdjMatrix : Matrix X.V X.V (MonoidAlgebra R G) :=
  Matrix.of fun v_i v_j ↦ ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
    MonoidAlgebra.single (α s) (1 : R)
theorem voltageAdjMatrix_def : voltageAdjMatrix R X α = Matrix.of fun v_i v_j ↦
    ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
      MonoidAlgebra.single (α s) (1 : R) := by unfold voltageAdjMatrix; rfl
@[simp] theorem voltageAdjMatrix_apply (v_i v_j : X.V) : voltageAdjMatrix R X α v_i v_j =
    ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v_j ∧ X.tgt s = v_i),
      MonoidAlgebra.single (α s) (1 : R) := by rw [voltageAdjMatrix_def]; rfl
end AdjMatrix
section NormMatrix
variable (R : Type*) [CommRing R] {X : SerreGraph} {G : Type*} [Group G] [Fintype G]
  (𝒢 : X.V → Subgroup G) [DecidableEq X.V]
/-- Diagonal vertex-stabilizer norm matrix `𝐂 ∈ M_{V_X}(R[G])` with `(v, v)` entry `N_{G_v}`. -/
def voltageNormMatrix : Matrix X.V X.V (MonoidAlgebra R G) :=
  Matrix.diagonal fun v ↦ subgroupNorm R (𝒢 v)
theorem voltageNormMatrix_def : voltageNormMatrix R 𝒢 =
    Matrix.diagonal fun v ↦ subgroupNorm R (𝒢 v) := by unfold voltageNormMatrix; rfl
@[simp] theorem voltageNormMatrix_apply_eq (v : X.V) : voltageNormMatrix R 𝒢 v v =
    subgroupNorm R (𝒢 v) := by rw [voltageNormMatrix_def, Matrix.diagonal_apply_eq]
@[simp] theorem voltageNormMatrix_apply_ne {v₁ v₂ : X.V} (hne : v₁ ≠ v₂) :
    voltageNormMatrix R 𝒢 v₁ v₂ = 0 := by rw [voltageNormMatrix_def, Matrix.diagonal_apply_ne _ hne]
theorem voltageNormMatrix_apply_eq_sum (v : X.V) [DecidablePred (· ∈ 𝒢 v)] :
    voltageNormMatrix R 𝒢 v v = ∑ h ∈ univ.filter (· ∈ 𝒢 v), MonoidAlgebra.single h (1 : R) := by
  rw [voltageNormMatrix_apply_eq, subgroupNorm_eq_sum_filter]
@[simp] theorem transpose_voltageNormMatrix : (voltageNormMatrix R 𝒢).transpose =
    voltageNormMatrix R 𝒢 := by rw [voltageNormMatrix_def, Matrix.diagonal_transpose]
end NormMatrix
section XiMatrix
variable (R : Type*) [CommRing R] (X : SerreGraph) [Fintype X.V] [DecidableEq X.V] [Fintype X.E]
  {G : Type*} [Group G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
@[simp] theorem voltageAdjMatrix_mul_voltageNormMatrix_apply (v_i v_j : X.V) :
    (voltageAdjMatrix R X α * voltageNormMatrix R 𝒢) v_i v_j =
      voltageAdjMatrix R X α v_i v_j * subgroupNorm R (𝒢 v_j) := by
  rw [voltageNormMatrix_def, Matrix.mul_diagonal]
/-- Three-term voltage polynomial matrix `𝐈 - 𝐀_α 𝐂 u + (𝐃 𝐂 - 𝐈) u² ∈ M_{V_X}(R[G][u])`. -/
def voltageXiMatrix : Matrix X.V X.V (Polynomial (MonoidAlgebra R G)) :=
  1 - (voltageAdjMatrix R X α * voltageNormMatrix R 𝒢).map (fun r ↦ C r * Polynomial.X) +
    ((degMatrix X R).map (algebraMap R (MonoidAlgebra R G)) * voltageNormMatrix R 𝒢 - 1).map
      (fun r ↦ C r * Polynomial.X ^ 2)
theorem voltageXiMatrix_def : voltageXiMatrix R X 𝒢 α =
    1 - (voltageAdjMatrix R X α * voltageNormMatrix R 𝒢).map (fun r ↦ C r * Polynomial.X) +
      ((degMatrix X R).map (algebraMap R (MonoidAlgebra R G)) * voltageNormMatrix R 𝒢 - 1).map
        (fun r ↦ C r * Polynomial.X ^ 2) := by unfold voltageXiMatrix; rfl
@[simp] theorem voltageXiMatrix_apply (v_i v_j : X.V) : voltageXiMatrix R X 𝒢 α v_i v_j =
    (1 : Matrix X.V X.V (Polynomial (MonoidAlgebra R G))) v_i v_j -
      C ((voltageAdjMatrix R X α * voltageNormMatrix R 𝒢) v_i v_j) * Polynomial.X +
      C (((degMatrix X R).map (algebraMap R (MonoidAlgebra R G)) *
        voltageNormMatrix R 𝒢 - 1) v_i v_j) * Polynomial.X ^ 2 := by rw [voltageXiMatrix_def]; rfl
end XiMatrix
private lemma mapMatrix_polyMap_voltageXiMatrix {R S G : Type*} [CommRing R] [CommRing S]
    {X : SerreGraph} [Fintype X.V] [DecidableEq X.V] [Fintype X.E] [Group G] [Fintype G]
    (𝒢 : X.V → Subgroup G) (α : X.E → G) (φ : MonoidAlgebra R G →+* S) :
    RingHom.mapMatrix (mapRingHom φ) (voltageXiMatrix R X 𝒢 α) =
      1 - ((voltageAdjMatrix R X α).map φ * (voltageNormMatrix R 𝒢).map φ).map
          (fun s ↦ C s * Polynomial.X) +
        (((degMatrix X R).map (algebraMap R (MonoidAlgebra R G))).map φ *
          (voltageNormMatrix R 𝒢).map φ - 1).map (fun s ↦ C s * Polynomial.X ^ 2) := by
  have hmap (M : Matrix X.V X.V (MonoidAlgebra R G)) (f₁ : _ → (MonoidAlgebra R G)[X])
      (f₂ : S → S[X]) (hf : ∀ r, (f₁ r).map φ = f₂ (φ r)) :
      RingHom.mapMatrix (mapRingHom φ) (M.map f₁) = (RingHom.mapMatrix φ M).map f₂ :=
    Matrix.ext fun i j ↦ by simp [hf]
  rw [voltageXiMatrix_def, map_add, map_sub, map_one,
    hmap _ _ (fun t ↦ C t * Polynomial.X) (fun _ ↦ by simp),
    hmap _ _ (fun t ↦ C t * Polynomial.X ^ 2) (fun _ ↦ by simp), map_sub, map_one, map_mul, map_mul]
  rfl
section XiPoly
variable (R : Type*) [CommRing R] (X : SerreGraph) [Fintype X.V] [DecidableEq X.V] [Fintype X.E]
  {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
/-- Integral voltage determinant polynomial `ξ_Y(u) ∈ 1 + u ℤ[G][u]`. -/
def voltageXiPoly : Polynomial (MonoidAlgebra ℤ G) := (voltageXiMatrix ℤ X 𝒢 α).det
theorem voltageXiPoly_def :
    voltageXiPoly X 𝒢 α = (voltageXiMatrix ℤ X 𝒢 α).det := by unfold voltageXiPoly; rfl
/-- Voltage determinant polynomial `ξ_{Y,R}(u) ∈ 1 + u R[G][u]` over any commutative ring `R`. -/
def voltageXiPolyK : Polynomial (MonoidAlgebra R G) := (voltageXiMatrix R X 𝒢 α).det
theorem voltageXiPolyK_def :
    voltageXiPolyK R X 𝒢 α = (voltageXiMatrix R X 𝒢 α).det := by unfold voltageXiPolyK; rfl
@[simp] theorem coeff_zero_voltageXiPolyK : (voltageXiPolyK R X 𝒢 α).coeff 0 = 1 := by
  rw [← constantCoeff_apply, voltageXiPolyK_def,
    RingHom.map_det Polynomial.constantCoeff (voltageXiMatrix R X 𝒢 α)]
  suffices RingHom.mapMatrix Polynomial.constantCoeff (voltageXiMatrix R X 𝒢 α) = 1 by simp [this]
  exact Matrix.ext fun i j ↦ by obtain rfl | h := eq_or_ne i j <;> simp [*]
@[simp] theorem coeff_zero_voltageXiPoly :
    (voltageXiPoly X 𝒢 α).coeff 0 = 1 := coeff_zero_voltageXiPolyK ℤ X 𝒢 α
/-- Base-change compatibility of `voltageXiPoly` along `ℤ[G] →+* R[G]`. -/
theorem map_int_voltageXiPoly :
    Polynomial.map (MonoidAlgebra.mapRingHom G (Int.castRingHom R)) (voltageXiPoly X 𝒢 α) =
      voltageXiPolyK R X 𝒢 α := by
  let φ := MonoidAlgebra.mapRingHom G (Int.castRingHom R)
  rw [← coe_mapRingHom, voltageXiPoly_def, voltageXiPolyK_def, RingHom.map_det (mapRingHom φ),
    mapMatrix_polyMap_voltageXiMatrix, voltageXiMatrix_def,
    show (voltageAdjMatrix ℤ X α).map φ = voltageAdjMatrix R X α from Matrix.ext fun i j ↦ by
      simp [voltageAdjMatrix_apply, map_sum, φ, MonoidAlgebra.mapRingHom_single],
    show (voltageNormMatrix ℤ 𝒢).map φ = voltageNormMatrix R 𝒢 from Matrix.ext fun i j ↦ by
      obtain rfl | h := eq_or_ne i j <;> simp [*, φ, mapRingHom_subgroupNorm],
    show ((degMatrix X ℤ).map (algebraMap ℤ (MonoidAlgebra ℤ G))).map φ =
      (degMatrix X R).map (algebraMap R (MonoidAlgebra R G)) from Matrix.ext fun i j ↦ by
      obtain rfl | h := eq_or_ne i j <;>
        simp [*, Matrix.map_apply, φ, MonoidAlgebra.mapRingHom_single]]
end XiPoly
section VoltageZPoly
variable (K : Type*) [Field K] (X : SerreGraph) [Fintype X.V] [DecidableEq X.V] [Fintype X.E]
  {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G) (ψ : DualChars K G)
/-- Character specialization `z(u, ψ) = ψ(ξ_Y(u)) ∈ 1 + u K[u]` for `ψ : DualChars K G`. -/
def voltageZPoly : K[X] := polyMapAlgHom (charAlgHom ψ) (voltageXiPolyK K X 𝒢 α)
theorem voltageZPoly_def : voltageZPoly K X 𝒢 α ψ =
    polyMapAlgHom (charAlgHom ψ) (voltageXiPolyK K X 𝒢 α) := by unfold voltageZPoly; rfl
@[simp] theorem coeff_voltageZPoly (n : ℕ) : (voltageZPoly K X 𝒢 α ψ).coeff n =
    charAlgHom ψ ((voltageXiPolyK K X 𝒢 α).coeff n) := by
  rw [voltageZPoly_def, polyMapAlgHom_apply, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
theorem coeff_zero_voltageZPoly : (voltageZPoly K X 𝒢 α ψ).coeff 0 = 1 := by
  rw [coeff_voltageZPoly, coeff_zero_voltageXiPolyK, map_one]
/-- Matrix-determinant expression `z(u, ψ) = det(I - ψ(𝐀_α) ψ(𝐂) u + (𝐃 ψ(𝐂) - I) u²)`. -/
theorem voltageZPoly_eq_det : voltageZPoly K X 𝒢 α ψ =
    (1 - ((voltageAdjMatrix K X α).map (charAlgHom ψ) *
        (voltageNormMatrix K 𝒢).map (charAlgHom ψ)).map (fun c ↦ C c * Polynomial.X) +
      (degMatrix X K * (voltageNormMatrix K 𝒢).map (charAlgHom ψ) - 1).map
        (fun c ↦ C c * Polynomial.X ^ 2)).det := by
  rw [voltageZPoly_def, polyMapAlgHom_apply, ← coe_mapRingHom, voltageXiPolyK_def,
    RingHom.map_det (mapRingHom (charAlgHom ψ).toRingHom), mapMatrix_polyMap_voltageXiMatrix,
    show ((degMatrix X K).map (algebraMap K (MonoidAlgebra K G))).map (charAlgHom ψ).toRingHom =
      degMatrix X K from Matrix.ext fun i j ↦ by simp]; rfl
end VoltageZPoly
/-! ### §6.2 Unramified Submatrices, Special Value at $u = 1$, and Zakharov Comparison -/
/-- Number `r_0(ψ) = |{v ∈ V_X : G_v ⊈ ker ψ}|` of base vertices ramified for `ψ`. -/
def voltageRamifiedCount {X : SerreGraph} [Fintype X.V] {K G : Type*} [Field K] [CommGroup G]
    (𝒢 : X.V → Subgroup G) (ψ : DualChars K G) : ℕ := by
  classical exact (univ.filter fun v : X.V ↦ ¬ 𝒢 v ≤ ψ.ker).card
theorem voltageRamifiedCount_def {X : SerreGraph} [Fintype X.V] {K G : Type*} [Field K]
    [CommGroup G] (𝒢 : X.V → Subgroup G) (ψ : DualChars K G)
    [DecidablePred fun v : X.V ↦ ¬ 𝒢 v ≤ ψ.ker] :
    voltageRamifiedCount 𝒢 ψ = (univ.filter fun v : X.V ↦ ¬ 𝒢 v ≤ ψ.ker).card := by
  unfold voltageRamifiedCount; congr 1; ext v; simp
/-- Identification of `voltageRamifiedCount 𝒢 ψ` with `ramifiedOrbitCount` on `Y = X(G, 𝒢, α)`. -/
theorem voltageRamifiedCount_eq_ramifiedOrbitCount (K : Type*) [Field K] (X : SerreGraph)
    [Fintype X.V] {G : Type*} [CommGroup G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
    (hα : IsVoltageAssignment X α) (ψ : DualChars K G) : voltageRamifiedCount 𝒢 ψ =
      ramifiedOrbitCount (K := K) (G := G) (T := (voltageGraph X 𝒢 α hα).V) ψ := by
  classical
  let eQ := voltageOrbitEquiv X 𝒢 α hα
  have hstab (q : (quotientGraph G (voltageGraph X 𝒢 α hα)).V) :
      orbitStabilizer G (q : MulAction.orbitRel.Quotient G (voltageGraph X 𝒢 α hα).V) =
        𝒢 (eQ q) := by conv_lhs => rw [← quotient_mk_voltageOrbitRep X 𝒢 α hα q, orbitStabilizer_mk,
          voltageOrbitRep_def, stabilizer_voltageBaseVertex]
  rw [voltageRamifiedCount_def, ramifiedOrbitCount_def, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]; exact Nat.card_congr
    { toFun := fun v ↦ ⟨eQ.symm v.1, by rw [hstab (eQ.symm v.1), eQ.apply_symm_apply]; exact v.2⟩
      invFun := fun q ↦ ⟨eQ q.1, by have hq := q.2; rwa [hstab q.1] at hq⟩
      left_inv := fun v ↦ Subtype.ext (eQ.apply_symm_apply v.1)
      right_inv := fun q ↦ Subtype.ext (eQ.symm_apply_apply q.1) }
/-- Subtype `{v ∈ V_X : G_v ≤ ker ψ}` of base vertices unramified for `ψ`. -/
abbrev UnramifiedFor {X : SerreGraph} {K G : Type*} [Field K] [CommGroup G]
    (𝒢 : X.V → Subgroup G) (ψ : DualChars K G) : Type _ := {v : X.V // 𝒢 v ≤ ψ.ker}
/-- Cardinality formula `|UnramifiedFor 𝒢 ψ| = |V_X| - r_0(ψ)`. -/
theorem card_unramifiedFor {X : SerreGraph} [Fintype X.V] {K G : Type*} [Field K] [CommGroup G]
    (𝒢 : X.V → Subgroup G) (ψ : DualChars K G) [Fintype (UnramifiedFor 𝒢 ψ)] :
    Fintype.card (UnramifiedFor 𝒢 ψ) = Fintype.card X.V - voltageRamifiedCount 𝒢 ψ := by
  classical
  rw [Fintype.card_of_subtype (univ.filter fun v : X.V ↦ 𝒢 v ≤ ψ.ker) (by simp),
    voltageRamifiedCount_def]
  have hs := card_sdiff_add_card_eq_card
    (filter_subset (fun v : X.V ↦ ¬ 𝒢 v ≤ ψ.ker) (univ : Finset X.V))
  rw [show univ \ univ.filter (fun v : X.V ↦ ¬ 𝒢 v ≤ ψ.ker) =
    univ.filter (fun v : X.V ↦ 𝒢 v ≤ ψ.ker) by ext v; simp, card_univ] at hs
  exact Nat.eq_sub_of_add_eq hs
section UnramifiedSubmatrices
variable (R : Type*) [CommRing R] (X : SerreGraph) [DecidableEq X.V] {K G : Type*} [Field K]
  [CommGroup G] (𝒢 : X.V → Subgroup G) (ψ : DualChars K G)
/-- Principal submatrix `𝐀̃_α` of `voltageAdjMatrix` restricted to `UnramifiedFor 𝒢 ψ`. -/
def unramifiedVoltageAdjMatrix [Fintype X.E] (α : X.E → G) :
    Matrix (UnramifiedFor 𝒢 ψ) (UnramifiedFor 𝒢 ψ) (MonoidAlgebra R G) :=
  (voltageAdjMatrix R X α).submatrix Subtype.val Subtype.val
theorem unramifiedVoltageAdjMatrix_def [Fintype X.E] (α : X.E → G) : unramifiedVoltageAdjMatrix
    R X 𝒢 ψ α = (voltageAdjMatrix R X α).submatrix Subtype.val Subtype.val := by
  unfold unramifiedVoltageAdjMatrix; rfl
@[simp] theorem unramifiedVoltageAdjMatrix_apply [Fintype X.E] (α : X.E → G)
    (u₁ u₂ : UnramifiedFor 𝒢 ψ) : unramifiedVoltageAdjMatrix R X 𝒢 ψ α u₁ u₂ =
      voltageAdjMatrix R X α u₁.1 u₂.1 := by rw [unramifiedVoltageAdjMatrix_def]; rfl
/-- Principal submatrix `𝐂̃` of `voltageNormMatrix` restricted to `UnramifiedFor 𝒢 ψ`. -/
def unramifiedVoltageNormMatrix [Fintype G] :
    Matrix (UnramifiedFor 𝒢 ψ) (UnramifiedFor 𝒢 ψ) (MonoidAlgebra R G) :=
  (voltageNormMatrix R 𝒢).submatrix Subtype.val Subtype.val
theorem unramifiedVoltageNormMatrix_def [Fintype G] : unramifiedVoltageNormMatrix R X 𝒢 ψ =
    (voltageNormMatrix R 𝒢).submatrix Subtype.val Subtype.val := by
  unfold unramifiedVoltageNormMatrix; rfl
@[simp] theorem unramifiedVoltageNormMatrix_apply [Fintype G] (u₁ u₂ : UnramifiedFor 𝒢 ψ) :
    unramifiedVoltageNormMatrix R X 𝒢 ψ u₁ u₂ = voltageNormMatrix R 𝒢 u₁.1 u₂.1 := by
  rw [unramifiedVoltageNormMatrix_def]; rfl
/-- Principal submatrix `𝐃̃` of `degMatrix` restricted to `UnramifiedFor 𝒢 ψ`. -/
def unramifiedVoltageDegMatrix : Matrix (UnramifiedFor 𝒢 ψ) (UnramifiedFor 𝒢 ψ) R :=
  (degMatrix X R).submatrix Subtype.val Subtype.val
theorem unramifiedVoltageDegMatrix_def : unramifiedVoltageDegMatrix R X 𝒢 ψ =
    (degMatrix X R).submatrix Subtype.val Subtype.val := by unfold unramifiedVoltageDegMatrix; rfl
@[simp] theorem unramifiedVoltageDegMatrix_apply (u₁ u₂ : UnramifiedFor 𝒢 ψ) :
    unramifiedVoltageDegMatrix R X 𝒢 ψ u₁ u₂ = degMatrix X R u₁.1 u₂.1 := by
  rw [unramifiedVoltageDegMatrix_def]; rfl
end UnramifiedSubmatrices
/-- Character evaluation of a subgroup norm: `ψ(N_H) = |H|` if `H ≤ ker ψ` and `0` otherwise. -/
theorem charAlgHom_subgroupNorm {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (ψ : DualChars K G) (H : Subgroup G) [Decidable (H ≤ ψ.ker)] :
    charAlgHom ψ (subgroupNorm K H) = if H ≤ ψ.ker then (Nat.card H : K) else 0 := by
  have hnorm : subgroupNorm K H = (Nat.card H : K) • subgroupIdem K H := by
    rw [subgroupIdem_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      one_smul]
  rw [hnorm, map_smul, smul_eq_mul, charAlgHom_subgroupIdem]; split_ifs <;> simp
@[simp] theorem unramifiedVoltageNormMatrix_map_charAlgHom (X : SerreGraph) [DecidableEq X.V]
    {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (ψ : DualChars K G) : (unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ) =
      Matrix.diagonal fun u : UnramifiedFor 𝒢 ψ ↦ (Nat.card (𝒢 u.1) : K) := by
  classical
  exact Matrix.ext fun u₁ u₂ ↦ by
    obtain rfl | hu := eq_or_ne u₁ u₂ <;> simp [*, mt Subtype.ext, charAlgHom_subgroupNorm, u₁.2]
/-- Determinant `det(ψ(𝐂̃)) = ∏_{G_v ≤ ker ψ} |G_v|` of the unramified norm submatrix. -/
theorem det_unramifiedVoltageNormMatrix_map_charAlgHom (X : SerreGraph) [DecidableEq X.V]
    {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (ψ : DualChars K G) [Fintype (UnramifiedFor 𝒢 ψ)] :
    ((unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ)).det =
      ∏ u : UnramifiedFor 𝒢 ψ, (Nat.card (𝒢 u.1) : K) := by
  rw [unramifiedVoltageNormMatrix_map_charAlgHom, Matrix.det_diagonal]
/-- Explicit formula `ℓ_{w_i}(w_j) = ((𝐀_α 𝐂)_{v_i, v_j}) · e_{G_i}` on `Y = X(G, 𝒢, α)`. -/
theorem ellMap_voltageBaseVertex (K : Type*) [Field K] [CharZero K] (X : SerreGraph) [Finite X.V]
    [DecidableEq X.V] [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) (hα : IsVoltageAssignment X α) [DecidableEq (voltageGraph X 𝒢 α hα).V]
    (v_i v_j : X.V) : ellMap K G (voltageGraph X 𝒢 α hα) (voltageBaseVertex X 𝒢 α hα v_i)
      (permBasisVec K G (voltageBaseVertex X 𝒢 α hα v_j)) =
      (voltageAdjMatrix K X α v_i v_j * subgroupNorm K (𝒢 v_j)) * subgroupIdem K (𝒢 v_i) := by
  classical
  let _ := Fintype.ofFinite X.V; let eQ := voltageOrbitEquiv X 𝒢 α hα
  let Y := voltageGraph X 𝒢 α hα; let rep := voltageOrbitRep X 𝒢 α hα
  let _ : Fintype (quotientGraph G Y).V := Fintype.ofEquiv X.V eQ.symm
  let _ : Fintype (MulAction.orbitRel.Quotient G Y.V) := ‹Fintype (quotientGraph G Y).V›
  have hrep := quotient_mk_voltageOrbitRep X 𝒢 α hα
  let q_i : (quotientGraph G Y).V := eQ.symm v_i
  let q_i' : MulAction.orbitRel.Quotient G Y.V := q_i
  have hrep_i : rep q_i = voltageBaseVertex X 𝒢 α hα v_i := voltageOrbitRep_symm X 𝒢 α hα v_i
  have hstab_i : orbitStabilizer G q_i' = 𝒢 v_i := by
    have h' : Quotient.mk (MulAction.orbitRel G Y.V) (rep q_i) = q_i' := hrep q_i
    rw [← h', orbitStabilizer_mk, hrep_i, stabilizer_voltageBaseVertex]
  let eTilde := equivChain0EquivTilde K G Y rep hrep
  let proj : EquivChain0 K G Y →ₗ[MonoidAlgebra K G] MonoidAlgebra K G :=
    { toFun := fun z ↦ ((eTilde z q_i' : _) : MonoidAlgebra K G)
      map_add' := fun x y ↦ congrArg Subtype.val (congrFun (map_add eTilde x y) q_i')
      map_smul' := fun r x ↦ congrArg Subtype.val (congrFun (map_smul eTilde r x) q_i') }
  have hproj (f : (quotientGraph G Y).V → MonoidAlgebra K G) :
      proj (∑ q, f q • permBasisVec K G (rep q)) = f q_i * subgroupIdem K (𝒢 v_i) := by
    rw [map_sum, sum_eq_single q_i]
    · rw [map_smul, smul_eq_mul]; exact congrArg (f q_i * ·)
        ((coe_equivChain0EquivTilde_permBasisVec_self K G Y rep hrep q_i').trans (by rw [hstab_i]))
    · intro q _ hne; rw [map_smul, smul_eq_mul]
      exact (congrArg (f q * ·) (coe_equivChain0EquivTilde_permBasisVec_of_ne K G Y rep hrep
        (Ne.symm hne : q_i' ≠ (q : MulAction.orbitRel.Quotient G Y.V)))).trans (mul_zero _)
    · intro h; exact absurd (mem_univ _) h
  have hexp : equivAdjOp K G Y (permBasisVec K G (voltageBaseVertex X 𝒢 α hα v_j)) =
      ∑ q : (quotientGraph G Y).V, (voltageAdjMatrix K X α (eQ q) v_j * subgroupNorm K (𝒢 v_j)) •
        permBasisVec K G (rep q) := by
    rw [exp_adj_op K X 𝒢 α hα v_j, ← Equiv.sum_comp eQ]
    exact sum_congr rfl fun q _ ↦ by rw [voltageAdjMatrix_apply, sum_mul]; rfl
  have hdec := congrArg proj (dec_adj K G Y rep hrep
    (permBasisVec K G (voltageBaseVertex X 𝒢 α hα v_j)))
  have hidem := ellMap_mul_subgroupIdem K G Y (rep q_i)
    (permBasisVec K G (voltageBaseVertex X 𝒢 α hα v_j))
  rw [hrep_i, stabilizer_voltageBaseVertex] at hidem
  rw [hexp, hproj, hproj, hrep_i, hidem, show eQ q_i = v_i from eQ.apply_symm_apply v_i] at hdec
  exact hdec.symm
private lemma det_upper_triangular_split {X : SerreGraph} [Fintype X.V] [DecidableEq X.V]
    {K G : Type*} [Field K] [CommGroup G] (𝒢 : X.V → Subgroup G) (ψ : DualChars K G)
    [DecidablePred fun v : X.V ↦ 𝒢 v ≤ ψ.ker] [Fintype (UnramifiedFor 𝒢 ψ)]
    (M : Matrix X.V X.V K[X])
    (h12 : ∀ (u : UnramifiedFor 𝒢 ψ) (r : {v : X.V // ¬ 𝒢 v ≤ ψ.ker}), M u.1 r.1 = 0) :
    M.det = (M.submatrix Subtype.val Subtype.val :
        Matrix (UnramifiedFor 𝒢 ψ) (UnramifiedFor 𝒢 ψ) K[X]).det *
      (M.submatrix Subtype.val Subtype.val :
        Matrix {v : X.V // ¬ 𝒢 v ≤ ψ.ker} {v : X.V // ¬ 𝒢 v ≤ ψ.ker} K[X]).det := by
  let eS := Equiv.sumCompl (fun v : X.V ↦ 𝒢 v ≤ ψ.ker)
  have hB : M.submatrix eS eS = Matrix.fromBlocks (M.submatrix Subtype.val Subtype.val) 0
      (M.submatrix (eS ∘ Sum.inr) (eS ∘ Sum.inl)) (M.submatrix Subtype.val Subtype.val) := by
    apply Matrix.ext; rintro (u | r) (u' | r') <;> [rfl; exact h12 u r'; rfl; rfl]
  rw [← Matrix.det_submatrix_equiv_self eS, hB, Matrix.det_fromBlocks_zero₁₂]
private noncomputable def xiCharMatrix (K : Type*) [Field K] (X : SerreGraph) [Fintype X.V]
    [DecidableEq X.V] [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) (ψ : DualChars K G) : Matrix X.V X.V K[X] :=
  1 - ((voltageAdjMatrix K X α).map (charAlgHom ψ) *
      (voltageNormMatrix K 𝒢).map (charAlgHom ψ)).map (fun c ↦ C c * Polynomial.X) +
    (degMatrix X K * (voltageNormMatrix K 𝒢).map (charAlgHom ψ) - 1).map
      (fun c ↦ C c * Polynomial.X ^ 2)
private lemma xiCharMatrix_apply {X : SerreGraph} [Fintype X.V] [DecidableEq X.V] [Fintype X.E]
    {K G : Type*} [Field K] [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) (ψ : DualChars K G) (v_i v_j : X.V) : xiCharMatrix K X 𝒢 α ψ v_i v_j =
      (if v_i = v_j then 1 else 0) - C (charAlgHom ψ (voltageAdjMatrix K X α v_i v_j) *
        charAlgHom ψ (subgroupNorm K (𝒢 v_j))) * Polynomial.X +
      C ((if v_i = v_j then (valency X v_i : K) * charAlgHom ψ (subgroupNorm K (𝒢 v_i)) else 0) -
        if v_i = v_j then 1 else 0) * Polynomial.X ^ 2 := by
  have hN : (voltageNormMatrix K 𝒢).map (charAlgHom ψ) = Matrix.diagonal fun v : X.V ↦
      charAlgHom ψ (subgroupNorm K (𝒢 v)) := Matrix.ext fun i j ↦ by
        obtain rfl | h := eq_or_ne i j <;> simp [*]
  simp only [xiCharMatrix, hN, degMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply]
  obtain rfl | hij := eq_or_ne v_i v_j <;> simp [*]
private lemma unramifiedBlock_eq_submatrix {X : SerreGraph} [Fintype X.V] [DecidableEq X.V]
    [Fintype X.E] {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (𝒢 : X.V → Subgroup G) (α : X.E → G) (ψ : DualChars K G) [Fintype (UnramifiedFor 𝒢 ψ)] :
    (1 - ((unramifiedVoltageAdjMatrix K X 𝒢 ψ α).map (charAlgHom ψ) *
        (unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ)).map (fun c ↦ C c * Polynomial.X) +
      (((unramifiedVoltageDegMatrix K X 𝒢 ψ).map (algebraMap K (MonoidAlgebra K G))).map
        (charAlgHom ψ) * (unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ) - 1).map
        (fun c ↦ C c * Polynomial.X ^ 2) :
        Matrix (UnramifiedFor 𝒢 ψ) (UnramifiedFor 𝒢 ψ) K[X]) =
      (xiCharMatrix K X 𝒢 α ψ).submatrix Subtype.val Subtype.val := by
  classical
  have hDeg : ((unramifiedVoltageDegMatrix K X 𝒢 ψ).map (algebraMap K (MonoidAlgebra K G))).map
      (charAlgHom ψ) = Matrix.diagonal fun u : UnramifiedFor 𝒢 ψ ↦ (valency X u.1 : K) :=
    Matrix.ext fun a b ↦ by obtain rfl | h := eq_or_ne a b <;> simp [*, mt Subtype.ext]
  apply Matrix.ext; intro u₁ u₂; rw [Matrix.submatrix_apply, xiCharMatrix_apply, hDeg]
  simp only [unramifiedVoltageNormMatrix_map_charAlgHom, Matrix.mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
    unramifiedVoltageAdjMatrix_apply, charAlgHom_subgroupNorm, u₂.2, ↓reduceIte, u₁.2]
  obtain rfl | hu := eq_or_ne u₁ u₂ <;> simp [*, mt Subtype.ext]
section UnramifiedDetAndEval
variable (K : Type*) [Field K] [CharZero K] (X : SerreGraph) [Finite X.V] [DecidableEq X.V]
  [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
  (hα : IsVoltageAssignment X α) (ψ : DualChars K G) [Fintype (UnramifiedFor 𝒢 ψ)]
/-- Principal-submatrix determinant formula for `h(u, ψ)` on `Y = X(G, 𝒢, α)`. -/
theorem link_zak_unramified : artinHChar K G (voltageGraph X 𝒢 α hα) ψ =
    (1 - ((unramifiedVoltageAdjMatrix K X 𝒢 ψ α).map (charAlgHom ψ) *
      (unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ)).map (fun c ↦ C c * Polynomial.X) +
    (((unramifiedVoltageDegMatrix K X 𝒢 ψ).map (algebraMap K (MonoidAlgebra K G))).map
      (charAlgHom ψ) * (unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ) - 1).map
        (fun c ↦ C c * Polynomial.X ^ 2)).det := by
  classical
  let _ := Fintype.ofFinite X.V; let eQ := voltageOrbitEquiv X 𝒢 α hα
  let Y := voltageGraph X 𝒢 α hα; let rep := voltageOrbitRep X 𝒢 α hα
  let _ : Fintype (quotientGraph G Y).V := Fintype.ofEquiv X.V eQ.symm
  let _ : DecidableEq Y.V := Classical.decEq _
  have hrep := quotient_mk_voltageOrbitRep X 𝒢 α hα
  let φ : MonoidAlgebra K G →+* K := (charAlgHom ψ).toRingHom
  rw [artinHChar_eq_map, equi_exp K G Y rep hrep, ← coe_mapRingHom,
    RingHom.map_det (mapRingHom φ), ← Matrix.det_submatrix_equiv_self eQ.symm]
  set M : Matrix X.V X.V K[X] := (RingHom.mapMatrix (mapRingHom φ)
    (1 - (equivAdjMatrix K G Y rep).map (fun r ↦ C r * Polynomial.X) +
      (equivQMatrix K G Y rep).map (fun r ↦ C r * Polynomial.X ^ 2))).submatrix eQ.symm eQ.symm
  have hM_entry (v_i v_j : X.V) : M v_i v_j = (if v_i = v_j then 1 else 0) -
      C (charAlgHom ψ (voltageAdjMatrix K X α v_i v_j) * charAlgHom ψ (subgroupNorm K (𝒢 v_j)) *
        charAlgHom ψ (subgroupIdem K (𝒢 v_i))) * Polynomial.X +
      if v_i = v_j then C ((((Nat.card (𝒢 v_i) * valency X v_i : ℕ) : K) - 1) *
        charAlgHom ψ (subgroupIdem K (𝒢 v_i))) * Polynomial.X ^ 2 else 0 := by
    have hrep_v (v : X.V) : rep (eQ.symm v) = voltageBaseVertex X 𝒢 α hα v :=
      voltageOrbitRep_symm X 𝒢 α hα v
    have hstab_v (v : X.V) : orbitStabilizer G (eQ.symm v : MulAction.orbitRel.Quotient G Y.V) =
        𝒢 v := by rw [← hrep (eQ.symm v), orbitStabilizer_mk, voltageOrbitRep_symm,
          stabilizer_voltageBaseVertex]
    have hval_v (v : X.V) : valency Y (voltageBaseVertex X 𝒢 α hα v) =
        Nat.card (𝒢 v) * valency X v := by simpa using
          (voltageBranchedCover X 𝒢 α hα).valency_eq_ramIdx_mul (voltageBaseVertex X 𝒢 α hα v)
    have hadj : equivAdjMatrix K G Y rep (eQ.symm v_i) (eQ.symm v_j) =
        (voltageAdjMatrix K X α v_i v_j * subgroupNorm K (𝒢 v_j)) * subgroupIdem K (𝒢 v_i) := by
      rw [equivAdjMatrix_apply, hrep_v, hrep_v, ellMap_voltageBaseVertex]
    simp only [M, RingHom.mapMatrix_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.map_apply, Polynomial.coe_mapRingHom, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, hadj]
    change Polynomial.map φ ((1 : Matrix _ _ _) (eQ.symm v_i) (eQ.symm v_j)) -
      C (charAlgHom ψ ((voltageAdjMatrix K X α v_i v_j * subgroupNorm K (𝒢 v_j)) *
        subgroupIdem K (𝒢 v_i))) * Polynomial.X + C (charAlgHom ψ
        (equivQMatrix K G Y rep (eQ.symm v_i) (eQ.symm v_j))) * Polynomial.X ^ 2 = _
    obtain rfl | hij := eq_or_ne v_i v_j
    · rw [Matrix.one_apply_eq, Polynomial.map_one, equivQMatrix_apply_eq, hrep_v, hstab_v, hval_v]
      simp [mul_assoc]
    · have hne := eQ.symm.injective.ne hij; simp [hij, hne, mul_assoc]
  have h0 (v : X.V) (hv : ¬ 𝒢 v ≤ ψ.ker) :
      charAlgHom ψ (subgroupNorm K (𝒢 v)) = 0 ∧ charAlgHom ψ (subgroupIdem K (𝒢 v)) = 0 :=
    ⟨by rw [charAlgHom_subgroupNorm, ite_eq_right_iff.mpr fun h ↦ absurd h hv],
      by rw [charAlgHom_subgroupIdem, ite_eq_right_iff.mpr fun h ↦ absurd h hv]⟩
  rw [det_upper_triangular_split 𝒢 ψ M fun u r ↦ by
    rw [hM_entry, (h0 r.1 r.2).1]; simp [show u.1 ≠ r.1 from fun h ↦ r.2 (h ▸ u.2)]]
  have h22 : (M.submatrix Subtype.val Subtype.val :
      Matrix {v : X.V // ¬ 𝒢 v ≤ ψ.ker} {v : X.V // ¬ 𝒢 v ≤ ψ.ker} K[X]) = 1 := by
    apply Matrix.ext; intro r₁ r₂; change M r₁.1 r₂.1 = (1 : Matrix _ _ K[X]) r₁ r₂
    rw [hM_entry, (h0 r₁.1 r₁.2).2]; obtain rfl | hr := eq_or_ne r₁ r₂ <;> simp [*, mt Subtype.ext]
  rw [h22, Matrix.det_one, mul_one, unramifiedBlock_eq_submatrix]; congr 1
  apply Matrix.ext; intro u₁ u₂; change M u₁.1 u₂.1 = xiCharMatrix K X 𝒢 α ψ u₁.1 u₂.1
  rw [hM_entry, xiCharMatrix_apply, charAlgHom_subgroupIdem,
    ite_eq_left_iff.mpr fun h ↦ absurd u₁.2 h, mul_one]
  obtain rfl | hu := eq_or_ne u₁ u₂
  · rw [charAlgHom_subgroupNorm, ite_eq_left_iff.mpr fun h ↦ absurd u₁.2 h]
    simp [Nat.cast_mul, mul_comm]
  · simp [mt Subtype.ext hu]
/-- Special-value factorization `h(1, ψ) = det(𝐃̃ - ψ(𝐀̃_α)) · det(ψ(𝐂̃))` on `Y = X(G, 𝒢, α)`. -/
theorem eval_one_artinHChar_voltage : Polynomial.eval 1
    (artinHChar K G (voltageGraph X 𝒢 α hα) ψ) = (unramifiedVoltageDegMatrix K X 𝒢 ψ -
      (unramifiedVoltageAdjMatrix K X 𝒢 ψ α).map (charAlgHom ψ)).det *
      ((unramifiedVoltageNormMatrix K X 𝒢 ψ).map (charAlgHom ψ)).det := by
  rw [link_zak_unramified K X 𝒢 α hα ψ, ← coe_evalRingHom, RingHom.map_det (evalRingHom (1 : K)),
    ← Matrix.det_mul]; congr 1; apply Matrix.ext; intro u₁ u₂
  rw [show ((unramifiedVoltageDegMatrix K X 𝒢 ψ).map (algebraMap K (MonoidAlgebra K G))).map
      (charAlgHom ψ) = unramifiedVoltageDegMatrix K X 𝒢 ψ from Matrix.ext fun a b ↦ by simp]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    coe_evalRingHom, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, one_pow, mul_one,
    Matrix.sub_mul]
  rw [show Polynomial.eval (1 : K) ((1 : Matrix (UnramifiedFor 𝒢 ψ) _ K[X]) u₁ u₂) =
    (1 : Matrix (UnramifiedFor 𝒢 ψ) _ K) u₁ u₂ by obtain rfl | h := eq_or_ne u₁ u₂ <;> simp [*]]
  obtain rfl | h := eq_or_ne u₁ u₂ <;> simp [*]; ring
end UnramifiedDetAndEval
section LinkZakAndReciprocal
variable (K : Type*) [Field K] [CharZero K] (X : SerreGraph) [Fintype X.V] [DecidableEq X.V]
  [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G) (α : X.E → G)
  (hα : IsVoltageAssignment X α) (ψ : DualChars K G)
/-- Comparison identity `(1 - u²)^{r_0(ψ)} · h(u, ψ) = z(u, ψ)` on `Y = X(G, 𝒢, α)`. -/
theorem link_zak : (1 - (Polynomial.X : K[X]) ^ 2) ^
      ramifiedOrbitCount (K := K) (G := G) (T := (voltageGraph X 𝒢 α hα).V) ψ *
    artinHChar K G (voltageGraph X 𝒢 α hα) ψ = voltageZPoly K X 𝒢 α ψ := by
  classical
  rw [← voltageRamifiedCount_eq_ramifiedOrbitCount K X 𝒢 α hα ψ,
    link_zak_unramified K X 𝒢 α hα ψ, unramifiedBlock_eq_submatrix, voltageZPoly_eq_det]
  change _ * _ = (xiCharMatrix K X 𝒢 α ψ).det
  have h0 (v : X.V) (hv : ¬ 𝒢 v ≤ ψ.ker) : charAlgHom ψ (subgroupNorm K (𝒢 v)) = 0 := by
    rw [charAlgHom_subgroupNorm, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  rw [det_upper_triangular_split 𝒢 ψ (xiCharMatrix K X 𝒢 α ψ) fun u r ↦ by
    rw [xiCharMatrix_apply, h0 r.1 r.2]; simp [show u.1 ≠ r.1 from fun h ↦ r.2 (h ▸ u.2)]]
  have h22 : ((xiCharMatrix K X 𝒢 α ψ).submatrix Subtype.val Subtype.val :
      Matrix {v : X.V // ¬ 𝒢 v ≤ ψ.ker} {v : X.V // ¬ 𝒢 v ≤ ψ.ker} K[X]) =
      Matrix.diagonal fun _ ↦ 1 - (Polynomial.X : K[X]) ^ 2 := by
    apply Matrix.ext; intro r₁ r₂; change xiCharMatrix K X 𝒢 α ψ r₁.1 r₂.1 = _
    obtain rfl | hr := eq_or_ne r₁ r₂
    · rw [xiCharMatrix_apply, h0 r₁.1 r₁.2]; simp; ring
    · rw [xiCharMatrix_apply, h0 r₂.1 r₂.2]; simp [hr, mt Subtype.ext hr]
  rw [h22, Matrix.det_diagonal, prod_const, card_univ, Fintype.card_subtype,
    ← voltageRamifiedCount_def]; exact mul_comm _ _
/-- Zakharov reciprocal formula `L(u, ψ)⁻¹ = (1 - u²)^{-χ(X)} · z(u, ψ)` in `K⟦u⟧`. -/
theorem iharaLCharUnit_inv_voltage : ((iharaLCharUnit K G (voltageGraph X 𝒢 α hα) ψ)⁻¹ :
    (K⟦X⟧)ˣ).val = (((oneSubXSqSeriesUnit K) ^ (-eulerChar X) : (K⟦X⟧)ˣ) : K⟦X⟧) *
      (voltageZPoly K X 𝒢 α ψ : K⟦X⟧) := by
  set r₀ := ramifiedOrbitCount (K := K) (G := G) (T := (voltageGraph X 𝒢 α hα).V) ψ
  rw [iharaLCharUnit_inv_eq, art_c_char_free K G (voltageGraph X 𝒢 α hα) ψ,
    eulerChar_quotientGraph_voltageGraph X 𝒢 α hα,
    show (r₀ : ℤ) - eulerChar X = -eulerChar X + (r₀ : ℤ) by ring, zpow_add, Units.val_mul,
    show (((oneSubXSqSeriesUnit K) ^ (r₀ : ℤ) : (K⟦X⟧)ˣ) : K⟦X⟧) =
      (((1 - (Polynomial.X : K[X]) ^ 2) ^ r₀ : K[X]) : K⟦X⟧) by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, val_oneSubXSqSeriesUnit, Polynomial.coe_pow,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X],
    mul_assoc, ← Polynomial.coe_mul, link_zak K X 𝒢 α hα ψ]
end LinkZakAndReciprocal
/-- Transpose identity `(𝐈 - 𝐀_α 𝐂 u + (𝐃 𝐂 - 𝐈) u²)ᵀ = 𝐈 - 𝐂 𝐀_αᵀ u + (𝐂 𝐃 - 𝐈) u²`. -/
theorem transpose_voltageXiMatrix (R : Type*) [CommRing R] (X : SerreGraph) [Fintype X.V]
    [DecidableEq X.V] [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) : (voltageXiMatrix R X 𝒢 α).transpose =
      1 - (voltageNormMatrix R 𝒢 * (voltageAdjMatrix R X α).transpose).map
        (fun r ↦ C r * Polynomial.X) +
      (voltageNormMatrix R 𝒢 * (degMatrix X R).map (algebraMap R (MonoidAlgebra R G)) - 1).map
        (fun r ↦ C r * Polynomial.X ^ 2) := by
  rw [voltageXiMatrix_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    ← Matrix.transpose_map, ← Matrix.transpose_map, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_one, transpose_voltageNormMatrix,
    show ((degMatrix X R).map (algebraMap R (MonoidAlgebra R G))).transpose =
      (degMatrix X R).map (algebraMap R (MonoidAlgebra R G)) by
      rw [← Matrix.transpose_map, degMatrix_def, Matrix.diagonal_transpose]]
/-- Zakharov transpose determinant formula `z(u, ψ) = det(I - ψ(𝐂) ψ(𝐀_αᵀ) u + (ψ(𝐂) 𝐃 - I) u²)`. -/
theorem voltageZPoly_eq_det_transpose (K : Type*) [Field K] (X : SerreGraph) [Fintype X.V]
    [DecidableEq X.V] [Fintype X.E] {G : Type*} [CommGroup G] [Fintype G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) (ψ : DualChars K G) : voltageZPoly K X 𝒢 α ψ =
      (1 - ((voltageNormMatrix K 𝒢).map (charAlgHom ψ) *
        (voltageAdjMatrix K X α).transpose.map (charAlgHom ψ)).map (fun c ↦ C c * Polynomial.X) +
      ((voltageNormMatrix K 𝒢).map (charAlgHom ψ) * degMatrix X K - 1).map
        (fun c ↦ C c * Polynomial.X ^ 2)).det := by
  rw [voltageZPoly_eq_det, ← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_one, ← Matrix.transpose_map, ← Matrix.transpose_map, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
    show ((voltageNormMatrix K 𝒢).map (charAlgHom ψ)).transpose = _ by
      rw [← Matrix.transpose_map, transpose_voltageNormMatrix],
    show (degMatrix X K).transpose = degMatrix X K by rw [degMatrix_def, Matrix.diagonal_transpose],
    Matrix.transpose_map]
/-! ### §6.2 Example 6.7 (`ex11` Revisited) -/
/-- Explicit `2 × 2` voltage adjacency matrix `𝐀_α` of the `ℤ/4ℤ` cover over `R`. -/
theorem ex11_voltageAdjMatrix (R : Type*) [CommRing R] :
    voltageAdjMatrix R ex11BaseGraph ex11Voltage = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then MonoidAlgebra.single (Multiplicative.ofAdd 3) (1 : R) +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : R)
      else if i = 1 ∧ j = 0 then MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : R) +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : R) else 0 := by
  have hf (i j : Fin 2) : (univ.filter fun s : Fin 4 ↦
      ex11BaseGraph.src s = j ∧ ex11BaseGraph.tgt s = i) =
      if i = 0 ∧ j = 1 then {2, 3} else if i = 1 ∧ j = 0 then {0, 1} else ∅ := by
    fin_cases i <;> fin_cases j <;> decide
  apply Matrix.ext; intro i j; simp only [voltageAdjMatrix_apply, Matrix.of_apply, hf]
  fin_cases i <;> fin_cases j <;> simp [sum_pair (by decide : (2 : Fin 4) ≠ 3),
    sum_pair (by decide : (0 : Fin 4) ≠ 1), show ex11Voltage 0 = Multiplicative.ofAdd 1 by decide,
    show ex11Voltage 1 = Multiplicative.ofAdd 2 by decide,
    show ex11Voltage 2 = Multiplicative.ofAdd 3 by decide,
    show ex11Voltage 3 = Multiplicative.ofAdd 2 by decide]
/-- Explicit `2 × 2` diagonal norm matrix `𝐂 = diag(1, 0̄ + 2̄)` of the `ℤ/4ℤ` cover over `R`. -/
theorem ex11_voltageNormMatrix (R : Type*) [CommRing R] :
    voltageNormMatrix R (X := ex11BaseGraph) ex11Subgroups = Matrix.diagonal fun i : Fin 2 ↦
      if i = 0 then 1 else MonoidAlgebra.single (Multiplicative.ofAdd 0 : ex11Group) (1 : R) +
        MonoidAlgebra.single (Multiplicative.ofAdd 2 : ex11Group) (1 : R) := by
  let _ := instDecidableMemEx11Subgroups; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp only [voltageNormMatrix_apply_eq, voltageNormMatrix_apply_ne,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
    Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero, subgroupNorm_eq_sum_filter]
  · rw [show (univ.filter (· ∈ ex11Subgroups 0)) = {1} by decide, sum_singleton,
      MonoidAlgebra.one_def]
  · rw [show (univ.filter (· ∈ ex11Subgroups 1)) =
        {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2} by decide,
      sum_pair (by decide : (Multiplicative.ofAdd 0 : ex11Group) ≠ Multiplicative.ofAdd 2)]
/-- Explicit `2 × 2` degree matrix `𝐃 = diag(2, 2)` of `ex11BaseGraph`. -/
theorem ex11_degMatrix (R : Type*) [CommRing R] :
    degMatrix ex11BaseGraph R = Matrix.diagonal fun _ : Fin 2 ↦ (2 : R) := by
  have hout (v : Fin 2) : outgoingDarts ex11BaseGraph v = if v = 0 then {0, 1} else {2, 3} := by
    fin_cases v <;> (ext s; rw [mem_outgoingDarts]; revert s; decide)
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [hout]
/-- Explicit integral polynomial `ξ_Y(u) = 1 - 2(1̄ + 3̄) u² + (1 + 2·2̄) u⁴ ∈ ℤ[G][u]`. -/
theorem ex11_voltageXiPoly : voltageXiPoly ex11BaseGraph ex11Subgroups ex11Voltage =
    1 - C (2 • (MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℤ) +
        MonoidAlgebra.single (Multiplicative.ofAdd 3) (1 : ℤ))) * Polynomial.X ^ 2 +
      C (1 + 2 • MonoidAlgebra.single (Multiplicative.ofAdd 2) (1 : ℤ)) * Polynomial.X ^ 4 := by
  rw [voltageXiPoly_def, voltageXiMatrix_def, ex11_voltageAdjMatrix, ex11_voltageNormMatrix,
    ex11_degMatrix, Matrix.det_fin_two]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_map, map_zero, Matrix.diagonal_mul_diagonal,
    Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Fin.isValue, (by decide : ((0 : Fin 2) = 1) = False),
    (by decide : ((1 : Fin 2) = 0) = False), and_self, and_false, false_and, ↓reduceIte,
    zero_mul, sub_zero, zero_sub, add_zero, mul_one]
  let s (k : ZMod 4) : MonoidAlgebra ℤ ex11Group := MonoidAlgebra.single (Multiplicative.ofAdd k) 1
  have h1 : (1 : MonoidAlgebra ℤ ex11Group) = s 0 := rfl
  have h2 : algebraMap ℤ (MonoidAlgebra ℤ ex11Group) 2 = 2 • s 0 := by
    rw [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, Int.cast_ofNat, two_mul, h1, two_smul]
  have h01 : (s 3 + s 2) * (s 0 + s 2) = s 0 + s 1 + s 2 + s 3 := by
    simp only [s, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add,
      (by decide : (3 : ZMod 4) + 0 = 3), (by decide : (3 : ZMod 4) + 2 = 1),
      (by decide : (2 : ZMod 4) + 0 = 2), (by decide : (2 : ZMod 4) + 2 = 0)]; abel
  have hoff : (s 0 + s 1 + s 2 + s 3) * (s 1 + s 2) = 2 • (s 0 + s 1 + s 2 + s 3) := by
    rw [mul_comm, (ex11_subgroupNorm_top ℤ).symm, add_mul, single_mul_subgroupNorm _
      (Subgroup.mem_top _), single_mul_subgroupNorm _ (Subgroup.mem_top _), two_smul]
  rw [h2, h01, show 2 • s 0 - 1 = (1 : MonoidAlgebra ℤ ex11Group) by rw [h1, two_smul]; abel,
    show 2 • s 0 * (s 0 + s 2) - 1 = 1 + 2 • s 2 by
      rw [smul_mul_assoc, ← h1, one_mul, smul_add,
        two_smul ℕ (1 : MonoidAlgebra ℤ ex11Group)]; abel,
    show (-(C (s 0 + s 1 + s 2 + s 3) * Polynomial.X)) * (-(C (s 1 + s 2) * Polynomial.X)) =
      C (2 • (s 0 + s 1 + s 2 + s 3)) * Polynomial.X ^ 2 by
      rw [neg_mul_neg, mul_mul_mul_comm, ← C_mul, hoff, sq], map_one, one_mul,
    sub_eq_add_neg (1 : (MonoidAlgebra ℤ ex11Group)[X]), ← neg_mul, ← map_neg,
    show -(2 • (s 1 + s 3)) = (1 : MonoidAlgebra ℤ ex11Group) + (1 + 2 • s 2) -
      2 • (s 0 + s 1 + s 2 + s 3) by rw [h1, two_smul ℕ (s 0 + s 1 + s 2 + s 3),
        two_smul ℕ (s 2), two_smul ℕ (s 1 + s 3)]; abel]
  simp only [two_smul, map_sub, map_add, map_one]; ring
/-- Constructor for characters of `G = ℤ/4ℤ` from any `u ∈ ℂˣ` with `u⁴ = 1`, sending `k̄ ↦ u^k`. -/
def ex67MkChar (u : ℂˣ) (hu : u ^ 4 = 1) : DualChars ℂ ex11Group where
  toFun g := u ^ g.toAdd.val
  map_one' := by change u ^ (0 : ZMod 4).val = 1; simp
  map_mul' g₁ g₂ := by
    change u ^ (g₁.toAdd + g₂.toAdd).val = u ^ g₁.toAdd.val * u ^ g₂.toAdd.val
    rw [ZMod.val_add, ← pow_add]; conv_rhs => rw [(Nat.div_add_mod
      (g₁.toAdd.val + g₂.toAdd.val) 4).symm, pow_add, pow_mul, hu, one_pow, one_mul]
@[simp] theorem ex67MkChar_apply (u : ℂˣ) (hu : u ^ 4 = 1) (k : ZMod 4) :
    ((ex67MkChar u hu (Multiplicative.ofAdd k) : ℂˣ) : ℂ) = (u : ℂ) ^ k.val := by
  unfold ex67MkChar; simp
/-- Trivial character `ψ₀` of `ℤ/4ℤ` (`ψ₀(1̄) = 1`). -/
def ex67Char0 : DualChars ℂ ex11Group := ex67MkChar 1 (one_pow 4)
/-- Unique order-`2` character `ψ₁` of `ℤ/4ℤ` (`ψ₁(1̄) = -1`). -/
def ex67Char1 : DualChars ℂ ex11Group := ex67MkChar (-1) (Units.ext (by norm_num))
/-- Order-`4` character `ψ₂` of `ℤ/4ℤ` sending `1̄ ↦ i`. -/
def ex67Char2 : DualChars ℂ ex11Group := ex67MkChar (Units.mk0 Complex.I Complex.I_ne_zero)
  (Units.ext (by simp [Units.val_pow_eq_pow_val]))
/-- Order-`4` character `ψ₃` of `ℤ/4ℤ` sending `1̄ ↦ -i`. -/
def ex67Char3 : DualChars ℂ ex11Group :=
  ex67MkChar (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.ext (by
    simp [Units.val_pow_eq_pow_val, (by ring : (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2)]))
/-- Ramified vertex counts `r₀(ψ₀) = 0`, `r₀(ψ₁) = 0`, `r₀(ψ₂) = 1`, `r₀(ψ₃) = 1`. -/
theorem ex67_ramifiedCount : voltageRamifiedCount (X := ex11BaseGraph) ex11Subgroups ex67Char0 = 0
    ∧ voltageRamifiedCount (X := ex11BaseGraph) ex11Subgroups ex67Char1 = 0 ∧
      voltageRamifiedCount (X := ex11BaseGraph) ex11Subgroups ex67Char2 = 1 ∧
      voltageRamifiedCount (X := ex11BaseGraph) ex11Subgroups ex67Char3 = 1 := by
  classical
  have hsub (ψ : DualChars ℂ ex11Group) (v : Fin 2) :
      ex11Subgroups v ≤ ψ.ker ↔ v = 0 ∨ ((ψ (Multiplicative.ofAdd 2) : ℂˣ) : ℂ) = 1 := by
    fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue, true_or, iff_true]; intro g hg
      rw [(mem_ex11Subgroups_iff 0 g).mp hg |>.resolve_right (by simp) |>.2]; exact ψ.ker.one_mem
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_or]
      refine ⟨fun h ↦ congrArg Units.val (MonoidHom.mem_ker.mp
        (h ((mem_ex11Subgroups_iff 1 _).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)))), fun h g hg ↦ ?_⟩
      rcases ((mem_ex11Subgroups_iff 1 g).mp hg).resolve_left (by simp) |>.2 with rfl | rfl
      · exact ψ.ker.one_mem
      · exact MonoidHom.mem_ker.mpr (Units.ext h)
  have hcount (u : ℂˣ) (hu : u ^ 4 = 1) : voltageRamifiedCount (X := ex11BaseGraph)
      ex11Subgroups (ex67MkChar u hu) = if (u : ℂ) ^ 2 = 1 then 0 else 1 := by
    have hev : ((ex67MkChar u hu (Multiplicative.ofAdd 2) : ℂˣ) : ℂ) = (u : ℂ) ^ 2 := by
      rw [ex67MkChar_apply]; rfl
    split_ifs with h2
    · rw [voltageRamifiedCount_def]; simp [hsub, hev, h2]
    · rw [voltageRamifiedCount_def, show (univ.filter fun v : Fin 2 ↦
        ¬ ex11Subgroups v ≤ (ex67MkChar u hu).ker) = {1} by
        ext v; fin_cases v <;> simp [hsub, hev, h2]]; rfl
  exact ⟨by rw [ex67Char0, hcount]; norm_num, by rw [ex67Char1, hcount]; norm_num,
    by rw [ex67Char2, hcount]; norm_num, by rw [ex67Char3, hcount]; norm_num⟩
private lemma voltageZPoly_ex11_mkChar (u : ℂˣ) (hu : u ^ 4 = 1) :
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage (ex67MkChar u hu) =
      1 - C (2 * ((u : ℂ) + (u : ℂ) ^ 3)) * Polynomial.X ^ 2 +
      C (1 + 2 * (u : ℂ) ^ 2) * Polynomial.X ^ 4 := by
  rw [voltageZPoly_def, ← map_int_voltageXiPoly ℂ, ex11_voltageXiPoly, polyMapAlgHom_apply]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, two_smul, map_add, map_mul, map_pow, map_ofNat,
    MonoidAlgebra.mapRingHom_single, map_one, charAlgHom_single, one_mul, ex67MkChar_apply]
  rw [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, pow_one]; ring
/-- Explicit character polynomials `z(u, ψ_k)` for all four characters `ψ₀..ψ₃` of `ℤ/4ℤ`. -/
theorem ex67_voltageZPoly : voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char0 =
      1 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4 ∧
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char1 =
      1 + 4 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 4 ∧
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char2 = 1 - Polynomial.X ^ 4 ∧
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char3 = 1 - Polynomial.X ^ 4 ∧
    (1 - (Polynomial.X : ℂ[X]) ^ 4) = (1 - Polynomial.X ^ 2) * (1 + Polynomial.X ^ 2) := by
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by rw [pow_three, neg_mul_neg, Complex.I_mul_I]; ring
  refine ⟨by rw [ex67Char0, voltageZPoly_ex11_mkChar]; norm_num [map_ofNat],
    by rw [ex67Char1, voltageZPoly_ex11_mkChar]; norm_num [map_ofNat],
    by rw [ex67Char2, voltageZPoly_ex11_mkChar, Units.val_mk0, Complex.I_sq, Complex.I_pow_three]
       norm_num; ring, by rw [ex67Char3, voltageZPoly_ex11_mkChar, Units.val_neg, Units.val_mk0,
         neg_sq, Complex.I_sq, hI3]; norm_num; ring, by ring⟩
/-- Verification of `z(u, ψ_j) = (1 - u²)^{r₀(ψ_j)} h(u, ψ_j)` on `ex11Graph` for `ψ₀..ψ₃`. -/
theorem ex67_voltageZPoly_eq_artinHChar :
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char0 =
      artinHChar ℂ ex11Group ex11Graph ex67Char0 ∧
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char1 =
      artinHChar ℂ ex11Group ex11Graph ex67Char1 ∧
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char2 =
      (1 - Polynomial.X ^ 2) * artinHChar ℂ ex11Group ex11Graph ex67Char2 ∧
    voltageZPoly ℂ ex11BaseGraph ex11Subgroups ex11Voltage ex67Char3 =
      (1 - Polynomial.X ^ 2) * artinHChar ℂ ex11Group ex11Graph ex67Char3 := by
  rcases ex67_ramifiedCount with ⟨hr0, hr1, hr2, hr3⟩; have hlz (ψ : DualChars ℂ ex11Group) :=
    (link_zak ℂ ex11BaseGraph ex11Subgroups ex11Voltage isVoltageAssignment_ex11Voltage ψ).symm
  simp only [← voltageRamifiedCount_eq_ramifiedOrbitCount ℂ ex11BaseGraph ex11Subgroups
    ex11Voltage isVoltageAssignment_ex11Voltage] at hlz
  exact ⟨by simpa [hr0] using hlz ex67Char0, by simpa [hr1] using hlz ex67Char1,
    by simpa [hr2] using hlz ex67Char2, by simpa [hr3] using hlz ex67Char3⟩
end
end Papers.arxiv_2508_07373
