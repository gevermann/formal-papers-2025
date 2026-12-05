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

public import Papers.arxiv_2508_07373.VoltageZakharov
public import Papers.arxiv_2508_07373.ZpVoltageTower

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Vanishing Order at $u = 1$, Tower Euler Characteristics, and Layer Evaluations

Formalizes Proposition 6.1 and the tower-level algebraic and
$p$-adic preliminaries of §6.3 and §6.4 of
Gambheera and Vallières (`arXiv:2508.07373v1`) under standard Lean axioms on
`TauCeti.SerreGraph`:

1. **Proposition 6.1**: explicit formula
   $h(u, \psi_0) = \det(I - A C u + (D C - I) u^2)$ for $\psi_0 = 1$, vanishing
   $h(1, \psi_0) = 0$, and $\mathrm{ord}_{u=1}(h(u, \psi_0)) \ge 1$.
2. **Euler Characteristic Formula and Proposition 6.8**: negativity propagation
   $\chi(X_{n_2}) < 0 \implies \chi(X_n) < 0$, the exact formula
   $\chi(X_n) = p^n (\chi(X) - |V^{\mathrm{ram}}|) + \sum_{v \in V^{\mathrm{ram}}} p^{k_v}$, and
   asymptotic $p$-adic valuation $\mathrm{ord}_p(\chi(X_n))$.
3. **Character Layer Filtration $\widehat{\Gamma}_n^{(j)}$**: order-$p^j$ character sets,
   bijection with primitive $p^j$-th roots of unity, cardinality $\varphi(p^j)$, disjoint union
   decomposition of $\widehat{\Gamma}_n$, and kernel containment $\Gamma_{n,v} \le \ker \psi \iff
   j \le k_v$.
4. **Algebraic Layer Evaluations for Propositions 6.9–6.11 and Equation `(6.13)`**: explicit
   polynomial parameterization $h'_{X_n}(1, \psi_0) = Q_0(p^n)$, ramified layer formulas
   $h_{X_n}(1, \psi) = c_\zeta \prod_{k_v \ge j} p^{n - k_v}$ and $\lambda_j$, combinatorial
   summation identity `(6.13)`, and unramified evaluation
   $h_{X_n}(1, \psi) = g(\psi(\bar{1}) - 1)$ for $n_1 < j \le n$.

## Main declarations

- `order_of_van_poly`, `order_of_van_poly_orbitStabilizer`,
  `eval_one_artinHChar_trivial_eq_zero`, `order_of_van`: Proposition 6.1.
- `eulerChar_levelGraph_neg_of_le`, `eulerChar_levelGraph_eq`, `ec_i_unramified`,
  `ec_i_ramified`, `ec_i`: tower Euler characteristic and Proposition 6.8.
- `levelCharsOfOrder`, `mem_levelCharsOfOrder_iff_isPrimitiveRoot`, `card_levelCharsOfOrder`,
  `biUnion_levelCharsOfOrder`, `levelSubgroup_le_ker_iff`: character filtration
  $\widehat{\Gamma}_n^{(j)}$ and kernel criterion.
- `tc_i_poly_exists`, `ram_i_eval_single`, `ram_i_prod_eq_monomial`, `lambda_analytic_sum`,
  `unr_i_eval_eq`: layer evaluations for Propositions 6.9–6.11 and Equation `(6.13)`.

## Source correspondence

- §6.1, Proposition 6.1:
  `order_of_van_poly`, `eval_one_artinHChar_trivial_eq_zero`, `order_of_van`.
- §6.3, Euler characteristic formula & Proposition 6.8:
  `eulerChar_levelGraph_neg_of_le`, `eulerChar_levelGraph_eq`, `ec_i_unramified`,
  `ec_i_ramified`, `ec_i`.
- §6.3–§6.4 character filtration $\widehat{\Gamma}_n^{(j)}$ (lines 1967–1970, 2082–2088):
  `levelCharsOfOrder`, `mem_levelCharsOfOrder_iff_isPrimitiveRoot`, `card_levelCharsOfOrder`,
  `biUnion_levelCharsOfOrder`, `levelSubgroup_le_ker_iff`.
- §6.3–§6.4 Propositions 6.9–6.11 &
  Equation `(6.13)`:
  `tc_i_poly_exists`, `ram_i_eval_single`, `ram_i_prod_eq_monomial`, `lambda_analytic_sum`,
  `unr_i_eval_eq`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix Polynomial PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset Polynomial TauCeti TauCeti.SerreGraph

/-! ### §1. Proposition 6.1: Order of Vanishing of $h(u, \psi_0)$ at $u = 1$ -/

section OrderOfVanishing

private lemma charAlgHom_trivial_single {K G : Type*} [Field K] [CommGroup G]
    (g : G) (c : K) : charAlgHom (1 : DualChars K G) (MonoidAlgebra.single g c) = c := by simp

private lemma charAlgHom_trivial_subgroupIdem {K G : Type*} [Field K] [CharZero K]
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    charAlgHom (1 : DualChars K G) (subgroupIdem K H) = 1 := by
  classical
  rw [charAlgHom_subgroupIdem]; simp

private lemma adjCount_quotientGraph_eq_sum {G : Type*} [CommGroup G] [Fintype G]
    (Y : SerreGraph) [Finite Y.V] [DecidableEq Y.V] [Fintype Y.E]
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    (rep : (quotientGraph G Y).V → Y.V)
    (hrep : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (rep v) = v)
    [Fintype (quotientGraph G Y).E] [DecidableEq (quotientGraph G Y).V]
    (v_i v_j : (quotientGraph G Y).V) :
    ∑ σ : G, adjCount Y (rep v_i) (σ • rep v_j) =
      adjCount (quotientGraph G Y) v_i v_j *
        Nat.card (MulAction.stabilizer G (rep v_i)) *
        Nat.card (MulAction.stabilizer G (rep v_j)) := by
  classical
  let _ := Fintype.ofFinite Y.V
  let f := quotientBranchedCover G Y
  have hf_mapV : ∀ w : Y.V, f.mapV w = Quotient.mk (MulAction.orbitRel G Y.V) w :=
    quotientBranchedCover_mapV G Y
  have hsum_orb : ∑ σ : G, adjCount Y (rep v_i) (σ • rep v_j) =
      Nat.card (MulAction.stabilizer G (rep v_i)) *
        ∑ w ∈ Finset.univ.filter (fun w : Y.V ↦ f.mapV w = v_i), adjCount Y w (rep v_j) := by
    simp_rw [adjCount_smul]
    rw [Fintype.sum_equiv (Equiv.inv G)
      (fun σ ↦ adjCount Y (σ⁻¹ • rep v_i) (rep v_j))
      (fun σ ↦ adjCount Y (σ • rep v_i) (rep v_j)) (fun _ ↦ rfl),
      ← Finset.sum_fiberwise_of_maps_to (g := fun σ : G ↦ σ • rep v_i)
        (t := Finset.univ.filter fun w : Y.V ↦ f.mapV w = v_i)
        fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hf_mapV]
          exact (Quotient.sound (s := MulAction.orbitRel G Y.V) ⟨σ, rfl⟩).trans (hrep v_i)⟩,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨g₀, hg₀⟩ := Quotient.exact (by
      rw [← hf_mapV, (Finset.mem_filter.mp hw).2, hrep v_i] :
      Quotient.mk (MulAction.orbitRel G Y.V) w = Quotient.mk (MulAction.orbitRel G Y.V) (rep v_i))
    change g₀ • rep v_i = w at hg₀
    have hfib : (Finset.univ.filter fun σ : G ↦ σ • rep v_i = w).card =
        Nat.card (MulAction.stabilizer G (rep v_i)) := by
      let _ := Fintype.ofFinite (MulAction.stabilizer G (rep v_i))
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; symm
      refine Finset.card_bij (fun (h : MulAction.stabilizer G (rep v_i)) _ ↦ g₀ * (h : G))
        (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.2, hg₀]⟩)
        (fun _ _ _ _ heq ↦ Subtype.ext (mul_left_cancel heq))
        fun σ hσ ↦ ⟨⟨g₀⁻¹ * σ, by
          rw [MulAction.mem_stabilizer_iff, mul_smul, (Finset.mem_filter.mp hσ).2, ← hg₀,
            inv_smul_smul]⟩, Finset.mem_univ _, mul_inv_cancel_left g₀ σ⟩
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
      hfib, smul_eq_mul]
  have hsum_dart : ∑ w ∈ Finset.univ.filter (fun w : Y.V ↦ f.mapV w = v_i),
        adjCount Y w (rep v_j) =
      adjCount (quotientGraph G Y) v_i v_j * Nat.card (MulAction.stabilizer G (rep v_j)) := by
    have hpart : ∑ w ∈ Finset.univ.filter (fun w : Y.V ↦ f.mapV w = v_i),
          adjCount Y w (rep v_j) =
        (Finset.univ.filter fun e : Y.E ↦
          Y.src e = rep v_j ∧ f.mapV (Y.tgt e) = v_i).card := by
      simp_rw [adjCount_def]
      rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
        hne ((Finset.mem_filter.mp he₁).2.2.symm.trans (Finset.mem_filter.mp he₂).2.2)]
      congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw, hs, ht⟩ ↦ ⟨hs, ht ▸ hw⟩, fun ⟨hs, ht⟩ ↦ ⟨Y.tgt e, ht, hs, rfl⟩⟩
    have hmap_tgt (e : Y.E) : (quotientGraph G Y).tgt (f.mapE e) = f.mapV (Y.tgt e) := by
      rw [← SerreGraph.src_rev, ← f.map_rev, f.map_src, Y.src_rev]
    rw [hpart, adjCount_def, Finset.card_eq_sum_card_fiberwise (f := f.mapE)
      (s := Finset.univ.filter fun e : Y.E ↦ Y.src e = rep v_j ∧ f.mapV (Y.tgt e) = v_i)
      (t := Finset.univ.filter fun s : (quotientGraph G Y).E ↦
        (quotientGraph G Y).src s = v_j ∧ (quotientGraph G Y).tgt s = v_i)
      fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨by rw [f.map_src, (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1, hf_mapV, hrep v_j],
         by rw [hmap_tgt, (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.2]⟩⟩]
    have hcard_s : ∀ s ∈ Finset.univ.filter (fun s : (quotientGraph G Y).E ↦
          (quotientGraph G Y).src s = v_j ∧ (quotientGraph G Y).tgt s = v_i),
        (Finset.univ.filter fun e : Y.E ↦ Y.src e = rep v_j ∧ f.mapE e = s).card =
          Nat.card (MulAction.stabilizer G (rep v_j)) := fun s hs ↦ by
      have hcov := f.card_dart_fiber (rep v_j) s
        (by rw [hf_mapV, hrep v_j, (Finset.mem_filter.mp hs).2.1])
      rw [quotientBranchedCover_ramIdx, Nat.card_eq_fintype_card] at hcov
      exact (Fintype.card_of_subtype _ fun e ↦ by simp [f]).symm.trans hcov
    have hsub_s : ∀ s ∈ Finset.univ.filter (fun s : (quotientGraph G Y).E ↦
          (quotientGraph G Y).src s = v_j ∧ (quotientGraph G Y).tgt s = v_i),
        ((Finset.univ.filter fun e : Y.E ↦
          Y.src e = rep v_j ∧ f.mapV (Y.tgt e) = v_i).filter fun e ↦ f.mapE e = s).card =
          (Finset.univ.filter fun e : Y.E ↦ Y.src e = rep v_j ∧ f.mapE e = s).card :=
      fun s hs ↦ by
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨he, hmk⟩ ↦ ⟨he.1, hmk⟩, fun ⟨hs1, hmk⟩ ↦
          ⟨⟨hs1, by rw [← hmap_tgt e, hmk, (Finset.mem_filter.mp hs).2.2]⟩, hmk⟩⟩
    rw [Finset.sum_congr rfl hsub_s, Finset.sum_congr rfl hcard_s, Finset.sum_const, smul_eq_mul]
  rw [hsum_orb, hsum_dart]; ring

/-- Proposition 6.1, explicit formula for $\psi_0 = 1$ with respect to
orbit representatives `w : X.V → Y.V`: $h(u, 1) = \det(I - A C u + (D C - I) u^2)$. -/
theorem order_of_van_poly {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [Finite Y.V] [Fintype Y.E]
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Fintype (quotientGraph G Y).V] [DecidableEq (quotientGraph G Y).V]
    [Fintype (quotientGraph G Y).E]
    (w : (quotientGraph G Y).V → Y.V)
    (hw : ∀ v, Quotient.mk (MulAction.orbitRel G Y.V) (w v) = v) :
    let X := quotientGraph G Y
    let Cmat : Matrix X.V X.V K :=
      Matrix.diagonal fun v ↦ (Nat.card (MulAction.stabilizer G (w v)) : K)
    artinHChar K G Y (1 : DualChars K G) =
      (1 - (adjMatrix X K * Cmat).map (fun c ↦ Polynomial.C c * Polynomial.X) +
        (degMatrix X K * Cmat - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)).det := by
  classical
  let _ := Fintype.ofFinite Y.V; let _ : DecidableEq Y.V := Classical.decEq Y.V
  dsimp only
  let Cmat : Matrix (quotientGraph G Y).V (quotientGraph G Y).V K :=
    Matrix.diagonal fun v ↦ (Nat.card (MulAction.stabilizer G (w v)) : K)
  have hA : (equivAdjMatrix K G Y w).map (charAlgHom (1 : DualChars K G)) =
      adjMatrix (quotientGraph G Y) K * Cmat := by
    ext v_i v_j
    rw [Matrix.map_apply, equivAdjMatrix_apply, ellMap_permBasisVec, map_smul, map_sum,
      smul_eq_mul, Matrix.mul_diagonal, adjMatrix_apply_eq_adjCount]
    simp only [map_smul, charAlgHom_trivial_single, smul_eq_mul, mul_one, ← Nat.cast_sum]
    rw [adjCount_quotientGraph_eq_sum Y w hw v_i v_j]
    have hpos : (Nat.card (MulAction.stabilizer G (w v_i)) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    push_cast; field_simp [hpos]
  have hQ : (equivQMatrix K G Y w).map (charAlgHom (1 : DualChars K G)) =
      degMatrix (quotientGraph G Y) K * Cmat - 1 := by
    ext v_i v_j; rw [Matrix.map_apply, Matrix.sub_apply]
    by_cases hij : v_i = v_j
    · subst hij
      have hv := (quotientBranchedCover G Y).valency_eq_ramIdx_mul (w v_i)
      rw [quotientBranchedCover_ramIdx, quotientBranchedCover_mapV, hw v_i] at hv
      rw [equivQMatrix_apply_eq, map_mul, map_sub, map_natCast, map_one,
        charAlgHom_trivial_subgroupIdem, mul_one, Matrix.mul_diagonal, degMatrix_apply_eq,
        Matrix.one_apply_eq, hv, Nat.cast_mul, mul_comm]
    · rw [equivQMatrix_apply_ne _ _ _ _ hij, map_zero, Matrix.mul_diagonal,
        degMatrix_apply_ne _ _ hij, zero_mul, Matrix.one_apply_ne hij, sub_zero]
  rw [artinHChar_eq_map, equi_exp K G Y w hw, ← Polynomial.coe_mapRingHom,
    RingHom.map_det (Polynomial.mapRingHom (charAlgHom (1 : DualChars K G)).toRingHom)]
  congr 1; apply Matrix.ext; intro v_i v_j
  have hA_ij : charAlgHom (1 : DualChars K G) (equivAdjMatrix K G Y w v_i v_j) =
      (adjMatrix (quotientGraph G Y) K * Cmat) v_i v_j := by
    simpa [Matrix.map_apply] using congrFun (congrFun hA v_i) v_j
  have hQ_ij : charAlgHom (1 : DualChars K G) (equivQMatrix K G Y w v_i v_j) =
      (degMatrix (quotientGraph G Y) K * Cmat - 1) v_i v_j := by
    simpa [Matrix.map_apply] using congrFun (congrFun hQ v_i) v_j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow]
  change Polynomial.map (charAlgHom (1 : DualChars K G)).toRingHom
      ((1 : Matrix (quotientGraph G Y).V _ _) v_i v_j) -
    Polynomial.C (charAlgHom (1 : DualChars K G) (equivAdjMatrix K G Y w v_i v_j)) *
      Polynomial.X +
    Polynomial.C (charAlgHom (1 : DualChars K G) (equivQMatrix K G Y w v_i v_j)) *
      Polynomial.X ^ 2 = _
  rw [hA_ij, hQ_ij]
  by_cases hij : v_i = v_j
  · subst hij; simp [Cmat]
  · simp [hij, Cmat]

/-- Representative-free form of Proposition 6.1 using
`orbitStabilizer G v`. -/
theorem order_of_van_poly_orbitStabilizer {K G : Type*} [Field K] [CharZero K] [CommGroup G]
    [Fintype G] (Y : SerreGraph) [Finite Y.V] [Fintype Y.E]
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y]
    [Fintype (quotientGraph G Y).V] [DecidableEq (quotientGraph G Y).V]
    [Fintype (quotientGraph G Y).E] :
    let X := quotientGraph G Y
    let Cmat : Matrix X.V X.V K :=
      Matrix.diagonal fun v ↦ (Nat.card (orbitStabilizer G v) : K)
    artinHChar K G Y (1 : DualChars K G) =
      (1 - (adjMatrix X K * Cmat).map (fun c ↦ Polynomial.C c * Polynomial.X) +
        (degMatrix X K * Cmat - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)).det := by
  classical
  have hdiag : (fun v : (quotientGraph G Y).V ↦
        (Nat.card (MulAction.stabilizer G (Quotient.out v)) : K)) =
      fun v ↦ (Nat.card (orbitStabilizer G v) : K) := funext fun v ↦ by
    have hmk := orbitStabilizer_mk G (Quotient.out v)
    rw [Quotient.out_eq v] at hmk; rw [hmk]
  have hpoly := order_of_van_poly (K := K) (G := G) Y Quotient.out Quotient.out_eq
  dsimp only at hpoly ⊢; rwa [hdiag] at hpoly

/-- For a nonempty finite Serre graph `Y` with an abelian group action without inversion and free
on directed edges, $h(1, 1) = 0$. -/
theorem eval_one_artinHChar_trivial_eq_zero {K G : Type*} [Field K] [CharZero K] [CommGroup G]
    [Fintype G] (Y : SerreGraph) [Finite Y.V] [Fintype Y.E] [Nonempty Y.V]
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y] :
    (artinHChar K G Y (1 : DualChars K G)).eval 1 = 0 := by
  classical
  have _ : Finite (quotientGraph G Y).V := Quotient.finite _
  have _ : Finite (quotientGraph G Y).E := Quotient.finite _
  let _ := Fintype.ofFinite (quotientGraph G Y).V; let _ := Fintype.ofFinite (quotientGraph G Y).E
  let _ : Nonempty (quotientGraph G Y).V :=
    ⟨Quotient.mk (MulAction.orbitRel G Y.V) (Classical.arbitrary Y.V)⟩
  let Cmat : Matrix (quotientGraph G Y).V (quotientGraph G Y).V K :=
    Matrix.diagonal fun v ↦ (Nat.card (orbitStabilizer G v) : K)
  rw [order_of_van_poly_orbitStabilizer (K := K) Y, ← Polynomial.coe_evalRingHom,
    RingHom.map_det (Polynomial.evalRingHom (1 : K))]
  have hmat : (Polynomial.evalRingHom (1 : K)).mapMatrix
      (1 - (adjMatrix (quotientGraph G Y) K * Cmat).map (fun c ↦ Polynomial.C c * Polynomial.X) +
        (degMatrix (quotientGraph G Y) K * Cmat - 1).map
          (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)) =
      laplacianMatrix (quotientGraph G Y) K * Cmat := by
    ext v₁ v₂
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Polynomial.coe_evalRingHom, Matrix.map_apply, Matrix.map_apply, laplacianMatrix_def,
      Matrix.sub_mul]
    by_cases hv : v₁ = v₂
    · subst hv; simp
    · simp [hv]; ring
  rw [hmat, Matrix.det_mul, det_laplacianMatrix_eq_zero (quotientGraph G Y) K, zero_mul]

/-- Proposition 6.1: for a finite connected Serre graph `Y` with an
abelian group action without inversion and free on directed edges,
$\mathrm{ord}_{u=1}(h(u, \psi_0)) \ge 1$. -/
theorem order_of_van {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    (Y : SerreGraph) [Finite Y.V] [Fintype Y.E]
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [ActsWithoutInversion G Y] [ActsFreelyOnDarts G Y] (hY : Y.Connected) :
    1 ≤ Polynomial.rootMultiplicity 1 (artinHChar K G Y (1 : DualChars K G)) := by
  have _ : Nonempty Y.V := (Y.connected_iff.mp hY).1
  have hne : artinHChar K G Y (1 : DualChars K G) ≠ 0 := fun h0 ↦ by
    have hc := coeff_zero_artinHPoly K G Y (CharRep K (1 : DualChars K G))
    rw [← artinHChar_def, h0, Polynomial.coeff_zero] at hc; exact one_ne_zero hc.symm
  exact (Polynomial.rootMultiplicity_pos hne).mpr
    (Polynomial.IsRoot.def.mpr (eval_one_artinHChar_trivial_eq_zero Y))

end OrderOfVanishing

/-! ### §2. Tower Euler Characteristics and Proposition 6.8 -/

section TowerEulerChar

scoped instance instNeZeroPowPrime (p n : ℕ) [hp : Fact p.Prime] : NeZero (p ^ n) :=
  ⟨pow_ne_zero n hp.out.ne_zero⟩

scoped instance instFiniteLevelGroup (p n : ℕ) [Fact p.Prime] : Finite (levelGroup p n) :=
  Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd

/-- `Fintype` instance on the level group `Γ_n = Multiplicative (ZMod (p ^ n))`. -/
scoped instance instFintypeLevelGroup (p n : ℕ) [Fact p.Prime] : Fintype (levelGroup p n) :=
  Fintype.ofEquiv (ZMod (p ^ n)) Multiplicative.ofAdd

private lemma card_levelGroup (p n : ℕ) :
    Nat.card (levelGroup p n) = p ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private def mkLevelV {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)
    (n : ℕ) (v : X.V) (c : levelGroup p n ⧸ T.levelSubgroup n v) : (T.levelGraph n).V :=
  VoltageVertex.mk v c

private lemma sum_levelGraphV_fiber {M : Type*} [AddCommMonoid M] {p : ℕ} [Fact p.Prime]
    {X : SerreGraph} [DecidableEq X.V] (T : ZpVoltageTower p X) (n : ℕ) (v : X.V)
    [Fintype (T.levelGraph n).V] [Fintype (levelGroup p n ⧸ T.levelSubgroup n v)]
    (f : (T.levelGraph n).V → M) :
    (∑ w ∈ Finset.univ.filter fun w : (T.levelGraph n).V ↦ (T.levelBaseCover n).mapV w = v, f w) =
      ∑ c : levelGroup p n ⧸ T.levelSubgroup n v, f (mkLevelV T n v c) := by
  symm
  refine Finset.sum_bij (fun c _ ↦ mkLevelV T n v c)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ZpVoltageTower.levelBaseCover_mapV T n _⟩)
    (fun _ _ _ _ h ↦ eq_of_heq (VoltageVertex.mk.inj h).2)
    (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
  have hmap := (Finset.mem_filter.mp hw).2
  rw [ZpVoltageTower.levelBaseCover_mapV] at hmap
  rcases w with ⟨v', c⟩
  dsimp only at hmap
  subst hmap
  exact ⟨c, Finset.mem_univ _, rfl⟩

private lemma degree_levelBaseCover {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected) (n : ℕ) :
    (T.levelBaseCover n).degree = p ^ n := by
  classical
  let _ : DecidableEq X.V := Classical.decEq X.V
  let _ : Fintype X.V := Fintype.ofFinite X.V
  let _ := T.instFiniteLevelGraphV n; let _ := T.instFintypeLevelGraphV n
  let _ := T.instFiniteLevelGraphE n
  obtain ⟨v₀⟩ := (X.connected_iff.mp hX).1
  let _ : Fintype (levelGroup p n ⧸ T.levelSubgroup n v₀) := Fintype.ofFinite _
  rw [← (T.levelBaseCover n).sum_fiber_ramIdx_eq_degree hX v₀,
    show (Set.toFinite {w : (T.levelGraph n).V | (T.levelBaseCover n).mapV w = v₀}).toFinset =
      Finset.univ.filter (fun w : (T.levelGraph n).V ↦ (T.levelBaseCover n).mapV w = v₀) from
      by ext w; simp,
    sum_levelGraphV_fiber T n v₀]
  simp only [ZpVoltageTower.levelBaseCover_ramIdx]
  change ∑ _ : levelGroup p n ⧸ T.levelSubgroup n v₀, Nat.card (T.levelSubgroup n v₀) = p ^ n
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    ← Subgroup.index_eq_card, Subgroup.index_mul_card, card_levelGroup]

/-- Standing negativity propagation in §6.3: if $X_{n_2}$ is connected with $\chi(X_{n_2}) < 0$
and $n_2 \le n$, then $\chi(X_n) < 0$. -/
theorem eulerChar_levelGraph_neg_of_le {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected) {n₂ n : ℕ} (h : n₂ ≤ n)
    (hConn₂ : (T.levelGraph n₂).Connected) (hneg : eulerChar (T.levelGraph n₂) < 0) :
    eulerChar (T.levelGraph n) < 0 := by
  classical
  let _ := T.instFiniteLevelGraphV n; let _ := T.instFiniteLevelGraphE n
  let _ := T.instFiniteLevelGraphV n₂; let _ := T.instFiniteLevelGraphE n₂
  let _ := Fintype.ofFinite (T.levelGraph n).V
  obtain ⟨v₀⟩ := (X.connected_iff.mp hX).1
  have _ : Nonempty (T.levelGraph n).V := ⟨⟨v₀, 1⟩⟩
  have hrh := riemann_hurwitz (T.levelTransitionCover h) hConn₂
  have hdeg : (0 : ℤ) < ((T.levelTransitionCover h).degree : ℤ) :=
    Int.natCast_pos.mpr ((T.levelTransitionCover h).degree_pos_of_nonempty hConn₂)
  have hram : 0 ≤ ∑ w : (T.levelGraph n).V, (((T.levelTransitionCover h).ramIdx w : ℤ) - 1) :=
    Finset.sum_nonneg fun w _ ↦ by have := (T.levelTransitionCover h).ramIdx_pos w; omega
  have hmul := mul_neg_of_pos_of_neg hdeg hneg
  linarith

/-- Explicit Euler characteristic formula (lines 1933–1937): for $n \ge n_1$,
$\chi(X_n) = p^n (\chi(X) - |V^{\mathrm{ram}}|) + \sum_{v \in V^{\mathrm{ram}}} p^{k_v}$. -/
theorem eulerChar_levelGraph_eq {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected) {n : ℕ}
    (hn : T.maxRamExp ≤ n) :
    eulerChar (T.levelGraph n) =
      (p ^ n : ℤ) * (eulerChar X - (T.ramifiedFinset.card : ℤ)) +
        ∑ v ∈ T.ramifiedFinset.attach,
          (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) := by
  classical
  let _ : DecidableEq X.V := Classical.decEq X.V
  let _ := T.instFiniteLevelGraphV n; let _ := T.instFiniteLevelGraphE n
  let _ := T.instFintypeLevelGraphV n
  have hrh := riemann_hurwitz (T.levelBaseCover n) hX
  rw [degree_levelBaseCover T hX n] at hrh
  have hv_term (v : X.V) :
      (∑ w ∈ Finset.univ.filter (fun w : (T.levelGraph n).V ↦ (T.levelBaseCover n).mapV w = v),
        (((T.levelBaseCover n).ramIdx w : ℤ) - 1)) =
        if hv : T.𝒢 v = ⊥ then 0
        else (p ^ T.ramExp v hv : ℤ) * ((p ^ (n - T.ramExp v hv) : ℤ) - 1) := by
    let _ : Fintype (levelGroup p n ⧸ T.levelSubgroup n v) := Fintype.ofFinite _
    rw [sum_levelGraphV_fiber T n v]
    simp only [ZpVoltageTower.levelBaseCover_ramIdx]
    split_ifs with hv
    · change ∑ _ : levelGroup p n ⧸ T.levelSubgroup n v,
        ((Nat.card (T.levelSubgroup n v) : ℤ) - 1) = 0
      rw [T.card_levelSubgroup_of_eq_bot n hv]; simp
    · have hk : T.ramExp v hv ≤ n := (T.ramExp_le_maxRamExp v hv).trans hn
      change ∑ _ : levelGroup p n ⧸ T.levelSubgroup n v,
        ((Nat.card (T.levelSubgroup n v) : ℤ) - 1) = _
      rw [T.card_levelSubgroup_of_ne_bot hv hk, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, T.card_quotient_levelSubgroup_of_ne_bot hv hk, nsmul_eq_mul]
      push_cast; rfl
  have hsum_v : (∑ w : (T.levelGraph n).V, (((T.levelBaseCover n).ramIdx w : ℤ) - 1)) =
      (T.ramifiedFinset.card : ℤ) * (p ^ n : ℤ) -
        ∑ v ∈ T.ramifiedFinset.attach,
          (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := (T.levelBaseCover n).mapV)
      (f := fun w ↦ (((T.levelBaseCover n).ramIdx w : ℤ) - 1))
      (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    simp_rw [hv_term]
    rw [← T.unramifiedFinset_union_ramifiedFinset,
      Finset.sum_union T.disjoint_unramifiedFinset_ramifiedFinset,
      Finset.sum_eq_zero fun v hv ↦ by simp [(T.mem_unramifiedFinset v).mp hv],
      zero_add, ← Finset.sum_attach T.ramifiedFinset]
    have hram_eq : ∑ v ∈ T.ramifiedFinset.attach,
        (if hv : T.𝒢 v.1 = ⊥ then (0 : ℤ)
          else (p ^ T.ramExp v.1 hv : ℤ) * ((p ^ (n - T.ramExp v.1 hv) : ℤ) - 1)) =
        ∑ v ∈ T.ramifiedFinset.attach,
          ((p ^ n : ℤ) - (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ)) :=
      Finset.sum_congr rfl fun v _ ↦ by
        have hv := (T.mem_ramifiedFinset v.1).mp v.2
        rw [dite_eq_right fun h ↦ absurd h hv, mul_sub, mul_one, ← pow_add,
          Nat.add_sub_cancel' ((T.ramExp_le_maxRamExp v.1 hv).trans hn)]
    rw [hram_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  rw [hrh, hsum_v]; push_cast; ring

/-- Proposition 6.8, unramified case ($V^{\mathrm{ram}} = \varnothing$ and
$\chi(X) \ne 0$): $\mathrm{ord}_p(\chi(X_n)) = n + \mathrm{ord}_p(\chi(X))$ for all $n \ge 0$. -/
theorem ec_i_unramified {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hunr : T.ramifiedFinset = ∅) (hchi : eulerChar X ≠ 0) (n : ℕ) :
    padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) =
      (n : WithTop ℝ) + padicOrd p (eulerChar X : ℂ_[p]) ∧
    padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) =
      ↑(((n : ℤ) + (padicValInt p (eulerChar X) : ℤ) : ℤ) : ℝ) := by
  have hmax : T.maxRamExp = 0 := by
    rw [T.maxRamExp_def]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ by
      exfalso; exact Finset.notMem_empty v.1 (hunr ▸ v.2))
  have hchi_eq := eulerChar_levelGraph_eq T hX (n := n) (hmax ▸ Nat.zero_le n)
  have hsum_zero : ∑ v ∈ T.ramifiedFinset.attach,
      (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by exfalso; exact Finset.notMem_empty v.1 (hunr ▸ v.2)
  rw [hsum_zero, hunr, Finset.card_empty, Nat.cast_zero, sub_zero, add_zero] at hchi_eq
  have heq : (eulerChar (T.levelGraph n) : ℂ_[p]) = (p : ℂ_[p]) ^ n * (eulerChar X : ℂ_[p]) := by
    rw [hchi_eq]; push_cast; rfl
  have h1 : padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) =
      (n : WithTop ℝ) + padicOrd p (eulerChar X : ℂ_[p]) := by
    rw [heq, padicOrd_mul, padicOrd_pow, padicOrd_p, nsmul_one]
  have hval : padicOrd p (eulerChar X : ℂ_[p]) =
      ↑((padicValInt p (eulerChar X) : ℤ) : ℝ) := by
    rw [padicOrd_intCast_of_ne_zero p hchi]; push_cast; rfl
  refine ⟨h1, ?_⟩
  rw [h1, hval, ← WithTop.coe_natCast, ← WithTop.coe_add]
  congr 1; push_cast; ring

/-- Proposition 6.8, ramified case ($V^{\mathrm{ram}} \ne \varnothing$):
$\mathrm{ord}_p(\chi(X_n)) = c$ is eventually constant ($c \in \mathbb{Z}$) for $n$ large. -/
theorem ec_i_ramified {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Finite X.E] (T : ZpVoltageTower p X) (hX : X.Connected)
    (hram : T.ramifiedFinset.Nonempty) :
    ∃ c : ℤ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) = ↑(c : ℝ) := by
  let S_nat : ℕ :=
    ∑ v ∈ T.ramifiedFinset.attach, p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
  have hS_pos : 0 < S_nat :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨⟨hram.choose, hram.choose_spec⟩, Finset.mem_attach _ _, pow_pos hp.out.pos _⟩
  let c : ℤ := (padicValNat p S_nat : ℤ)
  have hS_ord : padicOrd p (S_nat : ℂ_[p]) = ↑(c : ℝ) := by
    rw [padicOrd_natCast_of_ne_zero p hS_pos.ne']; rfl
  refine ⟨c, max T.maxRamExp (padicValNat p S_nat + 1), fun n hn ↦ ?_⟩
  have hlt : padicValNat p S_nat < n := Nat.lt_of_succ_le ((le_max_right _ _).trans hn)
  have heq : (eulerChar (T.levelGraph n) : ℂ_[p]) = (S_nat : ℂ_[p]) +
      (p : ℂ_[p]) ^ n * ((eulerChar X - (T.ramifiedFinset.card : ℤ) : ℤ) : ℂ_[p]) := by
    rw [eulerChar_levelGraph_eq T hX ((le_max_left _ _).trans hn), Int.cast_add, add_comm]
    congr 1 <;> [dsimp [S_nat]; skip] <;> push_cast <;> rfl
  have hlt_ord : padicOrd p (S_nat : ℂ_[p]) < padicOrd p
      ((p : ℂ_[p]) ^ n * ((eulerChar X - (T.ramifiedFinset.card : ℤ) : ℤ) : ℂ_[p])) := by
    rw [padicOrd_mul, padicOrd_pow, padicOrd_p, nsmul_one, hS_ord]
    by_cases hc0 : (eulerChar X - (T.ramifiedFinset.card : ℤ) : ℤ) = 0
    · rw [hc0, Int.cast_zero, padicOrd_zero, WithTop.add_top]; exact WithTop.coe_lt_top _
    · rw [padicOrd_intCast_of_ne_zero p hc0, ← WithTop.coe_natCast, ← WithTop.coe_add,
        WithTop.coe_lt_coe]
      have : (0 : ℝ) ≤ (padicValInt p (eulerChar X - (T.ramifiedFinset.card : ℤ)) : ℝ) :=
        Nat.cast_nonneg _
      have hcn : (c : ℝ) < (n : ℝ) := by
        change ((padicValNat p S_nat : ℤ) : ℝ) < (n : ℝ); exact_mod_cast hlt
      linarith
  rw [heq, padicOrd_add_of_lt p hlt_ord, hS_ord]

/-- Proposition 6.8: valuation formula for $\mathrm{ord}_p(\chi(X_n))$ in both
unramified and ramified towers. -/
theorem ec_i {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Fintype X.V] [Finite X.E]
    (T : ZpVoltageTower p X) (hX : X.Connected)
    (hnonz : T.ramifiedFinset = ∅ → eulerChar X ≠ 0) :
    ∃ c : ℤ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      padicOrd p (eulerChar (T.levelGraph n) : ℂ_[p]) =
        if T.ramifiedFinset.Nonempty then ↑(c : ℝ)
        else (n : WithTop ℝ) + padicOrd p (eulerChar X : ℂ_[p]) := by
  by_cases hram : T.ramifiedFinset.Nonempty
  · obtain ⟨c, N₀, hc⟩ := ec_i_ramified T hX hram
    exact ⟨c, N₀, fun n hn ↦ by simp only [hram, ↓reduceIte]; exact hc n hn⟩
  · have hemp : T.ramifiedFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hram
    refine ⟨0, 0, fun n _ ↦ ?_⟩
    simp only [hram, ↓reduceIte]
    exact (ec_i_unramified T hX hemp (hnonz hemp) n).1

end TowerEulerChar

/-! ### §3. Character Layer Filtration $\widehat{\Gamma}_n^{(j)}$ -/

section CharacterFiltration

/-- `Fintype` instance on the character group `DualChars K (levelGroup p n)`. -/
scoped instance instFintypeDualCharsLevelGroup (K : Type*) [Field K] (p n : ℕ)
    [Fact p.Prime] : Fintype (DualChars K (levelGroup p n)) := by
  classical
  exact inferInstance

/-- The $j$-th character layer $\widehat{\Gamma}_n^{(j)} = \{\psi \in \widehat{\Gamma}_n :
\mathrm{ord}(\psi) = p^j\}$. -/
def levelCharsOfOrder (K : Type*) [Field K] (p n j : ℕ) [Fact p.Prime] :
    Finset (DualChars K (levelGroup p n)) := by
  classical
  exact Finset.univ.filter fun ψ ↦ orderOf ψ = p ^ j

theorem mem_levelCharsOfOrder_iff {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (n j : ℕ)
    (ψ : DualChars K (levelGroup p n)) :
    ψ ∈ levelCharsOfOrder K p n j ↔ orderOf ψ = p ^ j := by
  classical
  unfold levelCharsOfOrder; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma levelGroup_eq_gen_pow {p n : ℕ} [Fact p.Prime] (x : levelGroup p n) :
    x = (Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ x.toAdd.val :=
  Multiplicative.toAdd.injective (by simp)

private lemma levelGen_pow_order {p n : ℕ} :
    (Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ p ^ n = 1 := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]

private lemma orderOf_char_eq_orderOf_gen {K : Type*} [Field K] {p n : ℕ} [Fact p.Prime]
    (ψ : DualChars K (levelGroup p n)) :
    orderOf ψ = orderOf (ψ (Multiplicative.ofAdd 1) : K) := by
  have hdvd : ∀ k : ℕ, orderOf ψ ∣ k ↔ orderOf (ψ (Multiplicative.ofAdd 1) : K) ∣ k := fun k ↦ by
    rw [orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    refine ⟨fun hk ↦ by simpa using congrArg Units.val (DFunLike.congr_fun hk _), fun hk ↦ ?_⟩
    refine MonoidHom.ext fun x ↦ Units.ext ?_
    change ((ψ ^ k) x : K) = ((1 : DualChars K (levelGroup p n)) x : K)
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, levelGroup_eq_gen_pow x, map_pow]
    push_cast
    rw [← pow_mul, mul_comm _ k, pow_mul, hk, one_pow]
  exact Nat.dvd_antisymm ((hdvd _).mpr dvd_rfl) ((hdvd _).mp dvd_rfl)

/-- Membership $\psi \in \widehat{\Gamma}_n^{(j)}$ holds if and only if $\psi(\bar{1}) \in K$ is
a primitive $p^j$-th root of unity. -/
theorem mem_levelCharsOfOrder_iff_isPrimitiveRoot {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (n j : ℕ) (ψ : DualChars K (levelGroup p n)) :
    ψ ∈ levelCharsOfOrder K p n j ↔
      IsPrimitiveRoot (ψ (Multiplicative.ofAdd 1) : K) (p ^ j) := by
  rw [mem_levelCharsOfOrder_iff, orderOf_char_eq_orderOf_gen]
  exact ⟨fun h ↦ h ▸ IsPrimitiveRoot.orderOf _, fun h ↦ h.eq_orderOf.symm⟩

/-- Evaluation of $\psi \in \widehat{\Gamma}_n$ at `x : levelGroup p n` via $\psi(\bar{1})$. -/
theorem levelChar_apply_eq_pow {K : Type*} [Field K] {p n : ℕ} [Fact p.Prime]
    (ψ : DualChars K (levelGroup p n)) (x : levelGroup p n) :
    (ψ x : K) = (ψ (Multiplicative.ofAdd 1) : K) ^ x.toAdd.val := by
  conv_lhs => rw [levelGroup_eq_gen_pow x, map_pow]
  push_cast; rfl

/-- Character $\psi_{n, \zeta} \in \widehat{\Gamma}_n$ attached to a $p^n$-th root $\zeta \in K$,
sending $\bar{1} \mapsto \zeta$. -/
def mkLevelChar {K : Type*} [Field K] (p n : ℕ) [hp : Fact p.Prime] {ζ : K}
    (hζ : ζ ^ p ^ n = 1) : DualChars K (levelGroup p n) :=
  let u : Kˣ := Units.mk0 ζ fun h0 ↦ by
    have hpow : (0 : K) ^ p ^ n = 1 := h0 ▸ hζ
    rw [zero_pow (pow_ne_zero n hp.out.ne_zero)] at hpow; exact zero_ne_one hpow
  { toFun := fun x ↦ u ^ x.toAdd.val
    map_one' := by simp
    map_mul' := fun x y ↦ by
      have hu : u ^ p ^ n = 1 := Units.ext (by simpa [u] using hζ)
      change u ^ (x.toAdd + y.toAdd).val = u ^ x.toAdd.val * u ^ y.toAdd.val
      rw [ZMod.val_add, ← pow_add]
      conv_rhs =>
        rw [← Nat.div_add_mod (x.toAdd.val + y.toAdd.val) (p ^ n), pow_add, pow_mul, hu,
          one_pow, one_mul] }

@[simp] theorem mkLevelChar_apply_one {K : Type*} [Field K] (p n : ℕ) [hp : Fact p.Prime]
    {ζ : K} (hζ : ζ ^ p ^ n = 1) :
    ((mkLevelChar p n hζ (Multiplicative.ofAdd 1) : Kˣ) : K) = ζ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : ζ = 1 := by simpa using hζ
    subst h1; simp [mkLevelChar]
  · have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.out.one_lt hn⟩
    simp [mkLevelChar, ZMod.val_one]

/-- Any primitive $p^j$-th root of unity with $j \le n$ satisfies $\zeta^{p^n} = 1$. -/
theorem pow_level_of_isPrimitiveRoot {K : Type*} [Field K] {p n j : ℕ}
    (hjn : j ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ j)) : ζ ^ p ^ n = 1 := by
  rw [show p ^ n = p ^ j * p ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn],
    pow_mul, hζ.pow_eq_one, one_pow]

theorem mkLevelChar_mem_levelCharsOfOrder {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    {n j : ℕ} (hjn : j ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ j)) :
    mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζ) ∈ levelCharsOfOrder K p n j := by
  rw [mem_levelCharsOfOrder_iff_isPrimitiveRoot, mkLevelChar_apply_one]; exact hζ

private lemma levelChar_gen_pow {K : Type*} [Field K] {p n : ℕ}
    (ψ : DualChars K (levelGroup p n)) : (ψ (Multiplicative.ofAdd 1) : K) ^ p ^ n = 1 := by
  have h2 := congrArg (fun u : Kˣ ↦ (u : K)) (map_pow ψ (Multiplicative.ofAdd 1) (p ^ n))
  simpa [levelGen_pow_order (p := p) (n := n)] using h2.symm

/-- Cardinality $|\widehat{\Gamma}_n^{(j)}| = \varphi(p^j)$ for $j \le n$ over an algebraically
closed field $K$ of characteristic $0$. -/
theorem card_levelCharsOfOrder {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} [hp : Fact p.Prime] {n j : ℕ} (hjn : j ≤ n) :
    (levelCharsOfOrder K p n j).card = Nat.totient (p ^ j) := by
  classical
  have : NeZero ((p ^ j : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero j hp.out.ne_zero)⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p ^ j)
  rw [← hζ₀.card_primitiveRoots]
  refine Finset.card_bij (fun ψ _ ↦ (ψ (Multiplicative.ofAdd 1) : K))
    (fun ψ hψ ↦ (mem_primitiveRoots (pow_pos hp.out.pos j)).mpr
      ((mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ))
    (fun ψ₁ _ ψ₂ _ heq ↦ MonoidHom.ext fun x ↦ Units.ext <| by
      change (ψ₁ x : K) = (ψ₂ x : K)
      rw [levelChar_apply_eq_pow ψ₁ x, levelChar_apply_eq_pow ψ₂ x, heq])
    fun ζ hζ ↦ ?_
  have hζp : IsPrimitiveRoot ζ (p ^ j) := (mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ
  exact ⟨mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp),
    mkLevelChar_mem_levelCharsOfOrder p hjn hζp, mkLevelChar_apply_one p n _⟩

/-- For any $\psi \in \widehat{\Gamma}_n$, there is $j \le n$ with
$\psi \in \widehat{\Gamma}_n^{(j)}$. -/
theorem existsUnique_levelCharsOfOrder {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] (n : ℕ)
    (ψ : DualChars K (levelGroup p n)) :
    ∃ j ∈ Finset.range (n + 1), ψ ∈ levelCharsOfOrder K p n j := by
  have hdvd : orderOf (ψ (Multiplicative.ofAdd 1) : K) ∣ p ^ n :=
    orderOf_dvd_iff_pow_eq_one.mpr (levelChar_gen_pow ψ)
  obtain ⟨j, hj, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
    (mem_levelCharsOfOrder_iff n j ψ).mpr (orderOf_char_eq_orderOf_gen ψ ▸ hord)⟩

/-- Disjoint union decomposition $\widehat{\Gamma}_n = \bigsqcup_{j=0}^n \widehat{\Gamma}_n^{(j)}$.
-/
theorem biUnion_levelCharsOfOrder {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (n : ℕ)
    [DecidableEq (DualChars K (levelGroup p n))] :
    (Finset.range (n + 1)).biUnion (fun j ↦ levelCharsOfOrder K p n j) = Finset.univ := by
  ext ψ; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact existsUnique_levelCharsOfOrder n ψ

theorem pairwiseDisjoint_levelCharsOfOrder {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (fun j ↦ levelCharsOfOrder K p n j) := by
  intro j₁ _ j₂ _ hne
  refine Finset.disjoint_left.mpr fun ψ h1 h2 ↦ hne ?_
  rw [mem_levelCharsOfOrder_iff] at h1 h2
  exact Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2)

/-- At layer $j = 0$, $\widehat{\Gamma}_n^{(0)} = \{1\}$ consists solely of the trivial character.
-/
theorem levelCharsOfOrder_zero {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] (n : ℕ) :
    levelCharsOfOrder K p n 0 = {1} := by
  ext ψ; rw [mem_levelCharsOfOrder_iff, pow_zero, orderOf_eq_one_iff, Finset.mem_singleton]

/-- Kernel characterization (lines 2085–2087): for $\psi \in \widehat{\Gamma}_n^{(j)}$ with
$j \le n$ and a ramified vertex $v \in V^{\mathrm{ram}}$,
$\Gamma_{n, v} \le \ker \psi \iff j \le k_v$. -/
theorem levelSubgroup_le_ker_iff {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    {X : SerreGraph} (T : ZpVoltageTower p X) {n j : ℕ} (hjn : j ≤ n)
    {ψ : DualChars K (levelGroup p n)} (hψ : ψ ∈ levelCharsOfOrder K p n j)
    {v : X.V} (hv : T.𝒢 v ≠ ⊥) :
    T.levelSubgroup n v ≤ ψ.ker ↔ j ≤ T.ramExp v hv := by
  have hprim : IsPrimitiveRoot (ψ (Multiplicative.ofAdd 1) : K) (p ^ j) :=
    (mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ
  have hkv_mem : Multiplicative.ofAdd ((p ^ T.ramExp v hv : ℕ) : ZMod (p ^ n)) ∈
      T.levelSubgroup n v := by
    rw [T.mem_levelSubgroup_iff_of_ne_bot n hv]; exact ⟨1, by simp⟩
  constructor
  · intro hle
    have hker := MonoidHom.mem_ker.mp (hle hkv_mem)
    have hval : (ψ (Multiplicative.ofAdd (1 : ZMod (p ^ n))) : K) ^ (p ^ T.ramExp v hv) = 1 := by
      have hpow : Multiplicative.ofAdd ((p ^ T.ramExp v hv : ℕ) : ZMod (p ^ n)) =
          (Multiplicative.ofAdd (1 : ZMod (p ^ n))) ^ (p ^ T.ramExp v hv) := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      rw [hpow, map_pow] at hker; simpa using congrArg Units.val hker
    rw [hprim.pow_eq_one_iff_dvd] at hval
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hval
  · intro hjk x hx
    rw [T.mem_levelSubgroup_iff_of_ne_bot n hv] at hx
    obtain ⟨c, hc⟩ := hx
    have hdv : p ^ j ∣ x.toAdd.val := by
      have hcval : x.toAdd = ((p ^ T.ramExp v hv * c.val : ℕ) : ZMod (p ^ n)) := by
        push_cast; rw [ZMod.natCast_zmod_val, hc]
      rw [hcval, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (pow_dvd_pow p hjn)).mpr
        ((pow_dvd_pow p hjk).trans (dvd_mul_right _ _))
    rw [MonoidHom.mem_ker]; apply Units.ext; push_cast
    rw [levelChar_apply_eq_pow ψ x, (hprim.pow_eq_one_iff_dvd _).mpr hdv]

/-- Complement of kernel containment for $\psi \in \widehat{\Gamma}_n^{(j)}$. -/
theorem not_levelSubgroup_le_ker_iff {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    {X : SerreGraph} (T : ZpVoltageTower p X) {n j : ℕ} (hjn : j ≤ n)
    {ψ : DualChars K (levelGroup p n)} (hψ : ψ ∈ levelCharsOfOrder K p n j)
    {v : X.V} (hv : T.𝒢 v ≠ ⊥) :
    ¬ T.levelSubgroup n v ≤ ψ.ker ↔ T.ramExp v hv < j := by
  rw [levelSubgroup_le_ker_iff T hjn hψ hv, not_le]

end CharacterFiltration

/-! ### §4. Algebraic Layer Evaluations for Propositions 6.9–6.11 and Equation `(6.13)` -/

section LayerEvaluations

private lemma unramified_levelSubgroup_iff_ramExp_ge {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X) {n j : ℕ}
    (hjn : j ≤ n) {ψ : DualChars K (levelGroup p n)}
    (hψ : ψ ∈ levelCharsOfOrder K p n j) (v : X.V) :
    T.levelSubgroup n v ≤ ψ.ker ↔
      (T.𝒢 v = ⊥ ∨ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv) := by
  by_cases hv : T.𝒢 v = ⊥
  · simp [hv]
  · rw [levelSubgroup_le_ker_iff T hjn hψ hv]
    exact ⟨fun h ↦ Or.inr ⟨hv, h⟩, fun h ↦ h.elim (fun h0 ↦ absurd h0 hv) fun ⟨_, hk'⟩ ↦ hk'⟩

private lemma card_ramifiedAttach_filter {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Fintype X.V]
    (T : ZpVoltageTower p X) (P : ∀ v : X.V, T.𝒢 v ≠ ⊥ → Prop) [DecidablePred (fun v : T.RamV ↦
      P v.1 ((T.mem_ramifiedFinset v.1).mp v.2))]
    [DecidablePred (fun v : X.V ↦ ∃ hv : T.𝒢 v ≠ ⊥, P v hv)] :
    (T.ramifiedFinset.attach.filter
        (fun v ↦ P v.1 ((T.mem_ramifiedFinset v.1).mp v.2))).card =
      (T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, P v hv)).card := by
  refine Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ by
      rw [Finset.mem_filter] at hv ⊢; exact ⟨v.2, (T.mem_ramifiedFinset v.1).mp v.2, hv.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    fun v hv ↦ by
      rw [Finset.mem_filter] at hv
      exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv.2.2⟩, rfl⟩

private lemma det_unramified_submatrix_congr {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [DecidableEq X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {n j : ℕ} (hjn : j ≤ n) (ψ : DualChars ℂ_[p] (levelGroup p n))
    (hpj : (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) ^ p ^ j = 1)
    {U : Type*} [Fintype U] [DecidableEq U]
    [Fintype (UnramifiedFor (T.levelSubgroup n) ψ)]
    (eU : U ≃ UnramifiedFor (T.levelSubgroup n) ψ) (f : U → X.V) (hf : ∀ u, (eU u).1 = f u) :
    (unramifiedVoltageDegMatrix ℂ_[p] X (T.levelSubgroup n) ψ -
      (unramifiedVoltageAdjMatrix ℂ_[p] X (T.levelSubgroup n) ψ (T.levelVoltage n)).map
        (charAlgHom ψ)).det =
      (Matrix.diagonal (fun u : U ↦ (valency X (f u) : ℂ_[p])) - Matrix.of fun u₁ u₂ : U ↦
        ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = f u₂ ∧ X.tgt s = f u₁),
          (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) ^ (PadicInt.toZModPow j (T.α s)).val).det := by
  classical
  rw [← Matrix.det_submatrix_equiv_self eU]; congr 1; ext u₁ u₂
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.map_apply,
    unramifiedVoltageDegMatrix_apply, unramifiedVoltageAdjMatrix_apply, voltageAdjMatrix_apply,
    map_sum, charAlgHom_single, one_mul, Matrix.of_apply, hf]
  congr 1
  · by_cases hu : u₁ = u₂
    · subst hu; simp
    · simp [degMatrix_apply_ne _ _ (fun h ↦ hu (eU.injective (Subtype.ext (by rwa [hf, hf])))),
        Matrix.diagonal_apply_ne _ hu]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ZpVoltageTower.levelVoltage_def, levelChar_apply_eq_pow, toAdd_ofAdd]
    have hmod : (PadicInt.toZModPow n (T.α s)).val % p ^ j =
        (PadicInt.toZModPow j (T.α s)).val := by
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hjn) (ZMod (p ^ j)))
        (ZMod.natCast_zmod_val (PadicInt.toZModPow n (T.α s)))
      rw [map_natCast, ZMod.castHom_apply, PadicInt.cast_toZModPow j n hjn] at h1
      rw [← h1, ZMod.val_natCast]
    rw [← Nat.div_add_mod (PadicInt.toZModPow n (T.α s)).val (p ^ j), pow_add, pow_mul,
      hpj, one_pow, one_mul, hmod]

private lemma artinHChar_levelGraph_one_det {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [DecidableEq X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {n : ℕ} (hn : T.maxRamExp ≤ n) :
    let Cmat : Matrix X.V X.V ℂ_[p] := Matrix.diagonal fun v ↦ by
      classical
      exact if hv : T.𝒢 v = ⊥ then 1 else (p : ℂ_[p]) ^ (n - T.ramExp v hv)
    artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) (1 : DualChars ℂ_[p] (levelGroup p n)) =
      (1 - (adjMatrix X ℂ_[p] * Cmat).map (fun c ↦ Polynomial.C c * Polynomial.X) +
        (degMatrix X ℂ_[p] * Cmat - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)).det := by
  classical
  let eQ := voltageOrbitEquiv X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)
  let rep := voltageOrbitRep X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)
  have hrep := quotient_mk_voltageOrbitRep X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)
  let Y := voltageGraph X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)
  let _ : Fintype (quotientGraph (levelGroup p n) Y).V := Fintype.ofEquiv X.V eQ.symm
  let _ : Finite (quotientGraph (levelGroup p n) Y).E := Quotient.finite _
  let _ := Fintype.ofFinite (quotientGraph (levelGroup p n) Y).E
  have hpoly := order_of_van_poly (K := ℂ_[p]) Y rep hrep
  dsimp only at hpoly ⊢
  change artinHChar ℂ_[p] (levelGroup p n) Y 1 = _
  rw [hpoly, ← Matrix.det_submatrix_equiv_self eQ.symm]; congr 1
  let eE : (quotientGraph (levelGroup p n) Y).E ≃ X.E :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun d : VoltageDart X (levelGroup p n) ↦ d.edge)
        fun _ _ ⟨_, hh⟩ ↦ (VoltageDart.mk.inj hh).1.symm
      invFun := fun s ↦ Quotient.mk (MulAction.orbitRel (levelGroup p n) Y.E)
        (VoltageDart.mk s 1)
      left_inv := fun x ↦ Quotient.inductionOn' x fun d ↦ by
        rcases d with ⟨s, σ⟩
        exact Quotient.sound ⟨σ⁻¹, VoltageDart.ext rfl (inv_mul_cancel σ)⟩
      right_inv := fun _ ↦ rfl }
  have heE_src (x : (quotientGraph (levelGroup p n) Y).E) :
      X.src (eE x) = eQ ((quotientGraph (levelGroup p n) Y).src x) :=
    Quotient.inductionOn' x fun d ↦ by
      rcases d with ⟨s, σ⟩
      exact (voltageOrbitEquiv_mk X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n)
        (VoltageVertex.mk (X.src s) (QuotientGroup.mk σ))).symm
  have heE_rev (x : (quotientGraph (levelGroup p n) Y).E) :
      X.rev (eE x) = eE ((quotientGraph (levelGroup p n) Y).rev x) :=
    Quotient.inductionOn' x fun _ ↦ rfl
  have heE_tgt (x : (quotientGraph (levelGroup p n) Y).E) :
      X.tgt (eE x) = eQ ((quotientGraph (levelGroup p n) Y).tgt x) := by
    rw [← X.src_rev, heE_rev, heE_src, SerreGraph.src_rev]
  have hAdj_sub : (adjMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p]).submatrix eQ.symm eQ.symm =
      adjMatrix X ℂ_[p] := by
    ext v₁ v₂; rw [Matrix.submatrix_apply, adjMatrix_apply, adjMatrix_apply]; congr 1
    refine Finset.card_bij (fun s _ ↦ eE s) ?_ (fun _ _ _ _ h ↦ eE.injective h) ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [heE_src, hs.2.1, eQ.apply_symm_apply],
        by rw [heE_tgt, hs.2.2, eQ.apply_symm_apply]⟩
    · intro s hs; refine ⟨eE.symm s, ?_, eE.apply_symm_apply s⟩
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _,
        eQ.injective (by rw [← heE_src, eE.apply_symm_apply, eQ.apply_symm_apply, hs.2.1]),
        eQ.injective (by rw [← heE_tgt, eE.apply_symm_apply, eQ.apply_symm_apply, hs.2.2])⟩
  have hDeg_sub : (degMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p]).submatrix eQ.symm eQ.symm =
      degMatrix X ℂ_[p] := by
    ext v₁ v₂; rw [Matrix.submatrix_apply]
    by_cases hv : v₁ = v₂
    · subst hv; simp only [degMatrix_apply_eq]; congr 1
      refine Nat.cast_inj.mpr (by
        rw [valency_def, valency_def]
        exact Nat.card_congr
          { toFun := fun s ↦ ⟨eE s.1, by rw [heE_src, s.2, eQ.apply_symm_apply]⟩
            invFun := fun s ↦ ⟨eE.symm s.1, eQ.injective (by
              rw [← heE_src, eE.apply_symm_apply, eQ.apply_symm_apply, s.2])⟩
            left_inv := fun s ↦ Subtype.ext (eE.symm_apply_apply s.1)
            right_inv := fun s ↦ Subtype.ext (eE.apply_symm_apply s.1) })
    · rw [degMatrix_apply_ne _ _ hv, degMatrix_apply_ne _ _ (eQ.symm.injective.ne hv)]
  have hC_sub : (Matrix.diagonal fun v ↦
        (Nat.card (MulAction.stabilizer (levelGroup p n) (rep v)) : ℂ_[p])).submatrix
      eQ.symm eQ.symm = Matrix.diagonal fun v : X.V ↦
        if hv : T.𝒢 v = ⊥ then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ (n - T.ramExp v hv) := by
    ext v₁ v₂; rw [Matrix.submatrix_apply]
    by_cases hv : v₁ = v₂
    · subst hv
      dsimp only [rep, eQ]
      simp only [Matrix.diagonal_apply_eq, voltageOrbitRep_symm, stabilizer_voltageBaseVertex]
      split_ifs with h0
      · rw [T.card_levelSubgroup_of_eq_bot n h0, Nat.cast_one]
      · rw [T.card_levelSubgroup_of_ne_bot h0 ((T.ramExp_le_maxRamExp v₁ h0).trans hn),
          Nat.cast_pow]
    · simp [Matrix.diagonal_apply_ne _ hv, Matrix.diagonal_apply_ne _ (eQ.symm.injective.ne hv)]
  ext v₁ v₂
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply]
  have hAC : (adjMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p] * Matrix.diagonal fun v ↦
        (Nat.card (MulAction.stabilizer (levelGroup p n) (rep v)) : ℂ_[p]))
        (eQ.symm v₁) (eQ.symm v₂) =
      (adjMatrix X ℂ_[p] * Matrix.diagonal fun v ↦
        if hv : T.𝒢 v = ⊥ then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ (n - T.ramExp v hv)) v₁ v₂ := by
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    have h1 := congrFun (congrFun hAdj_sub v₁) v₂
    have h2 := congrFun (congrFun hC_sub v₂) v₂
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq] at h1 h2; rw [h1, h2]
  have hDC : (degMatrix (quotientGraph (levelGroup p n) Y) ℂ_[p] * Matrix.diagonal fun v ↦
        (Nat.card (MulAction.stabilizer (levelGroup p n) (rep v)) : ℂ_[p]))
        (eQ.symm v₁) (eQ.symm v₂) =
      (degMatrix X ℂ_[p] * Matrix.diagonal fun v ↦
        if hv : T.𝒢 v = ⊥ then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ (n - T.ramExp v hv)) v₁ v₂ := by
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    have h1 := congrFun (congrFun hDeg_sub v₁) v₂
    have h2 := congrFun (congrFun hC_sub v₂) v₂
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq] at h1 h2; rw [h1, h2]
  have h1_poly :
      (1 : Matrix (quotientGraph (levelGroup p n) Y).V _ (Polynomial ℂ_[p]))
        (eQ.symm v₁) (eQ.symm v₂) =
      (1 : Matrix X.V X.V (Polynomial ℂ_[p])) v₁ v₂ := by
    by_cases hv : v₁ = v₂
    · subst hv; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne (eQ.symm.injective.ne hv), Matrix.one_apply_ne hv]
  have h1_C :
      (1 : Matrix (quotientGraph (levelGroup p n) Y).V _ ℂ_[p]) (eQ.symm v₁) (eQ.symm v₂) =
      (1 : Matrix X.V X.V ℂ_[p]) v₁ v₂ := by
    by_cases hv : v₁ = v₂
    · subst hv; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne (eQ.symm.injective.ne hv), Matrix.one_apply_ne hv]
  rw [hAC, hDC, h1_poly, h1_C]

/-- For Proposition 6.9: there exists a polynomial `Q₀ ∈ ℂ_[p][T]` independent of
`n` such that $h'_{X_n}(1, \psi_0) = Q_0(p^n)$ for all $n \ge n_1$. -/
theorem tc_i_poly_exists {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X) :
    ∃ Q₀ : Polynomial ℂ_[p], ∀ n : ℕ, T.maxRamExp ≤ n →
      (Polynomial.derivative (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)))).eval 1 = Q₀.eval ((p : ℂ_[p]) ^ n) := by
  classical
  let _ : DecidableEq X.V := Classical.decEq X.V
  let R := Polynomial ℂ_[p]
  let cfun : X.V → R := fun v ↦
    if hv : T.𝒢 v = ⊥ then 1 else Polynomial.C ((p : ℂ_[p])⁻¹ ^ T.ramExp v hv) * Polynomial.X
  let Cpoly : Matrix X.V X.V R := Matrix.diagonal cfun
  let cfunn (n : ℕ) : X.V → ℂ_[p] := fun v ↦
    if hv : T.𝒢 v = ⊥ then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ (n - T.ramExp v hv)
  let A_R : Matrix X.V X.V R := (adjMatrix X ℂ_[p]).map Polynomial.C
  let D_R : Matrix X.V X.V R := (degMatrix X ℂ_[p]).map Polynomial.C
  let M_R : Matrix X.V X.V (Polynomial R) :=
    1 - (A_R * Cpoly).map (fun c ↦ Polynomial.C c * Polynomial.X) +
      (D_R * Cpoly - 1).map (fun c ↦ Polynomial.C c * Polynomial.X ^ 2)
  let P_R : Polynomial R := M_R.det
  refine ⟨(Polynomial.derivative P_R).eval 1, fun n hn ↦ ?_⟩
  let ev : R →+* ℂ_[p] := Polynomial.evalRingHom ((p : ℂ_[p]) ^ n)
  have hev_C : ∀ v : X.V, ev (cfun v) = cfunn n v := fun v ↦ by
    dsimp only [cfun, cfunn]
    split_ifs with hv
    · simp [ev]
    · have hk : T.ramExp v hv ≤ n := (T.ramExp_le_maxRamExp v hv).trans hn
      have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      change (Polynomial.evalRingHom ((p : ℂ_[p]) ^ n))
        (Polynomial.C ((p : ℂ_[p])⁻¹ ^ T.ramExp v hv) * Polynomial.X) = _
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        inv_pow, ← Nat.add_sub_cancel' hk, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hp_ne), one_mul, Nat.add_sub_cancel_left]
  have hmap_P : P_R.map ev =
      artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
        (1 : DualChars ℂ_[p] (levelGroup p n)) := by
    rw [artinHChar_levelGraph_one_det T hn, ← Polynomial.coe_mapRingHom,
      show P_R = M_R.det from rfl, RingHom.map_det (Polynomial.mapRingHom ev)]
    symm; congr 1; ext v₁ v₂
    have hevA : ev ((A_R * Cpoly) v₁ v₂) =
        (adjMatrix X ℂ_[p] * Matrix.diagonal (cfunn n)) v₁ v₂ := by
      dsimp only [Cpoly]
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul,
        show A_R v₁ v₂ = Polynomial.C (adjMatrix X ℂ_[p] v₁ v₂) from rfl,
        show ev (Polynomial.C (adjMatrix X ℂ_[p] v₁ v₂)) = adjMatrix X ℂ_[p] v₁ v₂
          from Polynomial.eval_C, hev_C v₂]
    have hevD : ev ((D_R * Cpoly) v₁ v₂) =
        (degMatrix X ℂ_[p] * Matrix.diagonal (cfunn n)) v₁ v₂ := by
      dsimp only [Cpoly]
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul,
        show D_R v₁ v₂ = Polynomial.C (degMatrix X ℂ_[p] v₁ v₂) from rfl,
        show ev (Polynomial.C (degMatrix X ℂ_[p] v₁ v₂)) = degMatrix X ℂ_[p] v₁ v₂
          from Polynomial.eval_C, hev_C v₂]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_R, Matrix.add_apply, Matrix.sub_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, map_sub]
    rw [hevA, hevD]
    by_cases hv : v₁ = v₂
    · subst hv; simp [ev, cfunn]
    · simp [hv, ev, cfunn]
  rw [← hmap_P, Polynomial.derivative_map, Polynomial.eval_map]
  have hhom := Polynomial.hom_eval₂ (Polynomial.derivative P_R) (RingHom.id R) ev 1
  simp only [Polynomial.eval₂_id, RingHom.comp_id, map_one] at hhom
  exact hhom.symm

/-- Single-character evaluation for $j \le n_1$ and $n \ge n_1$ in the proof of
Proposition 6.10: for $\psi_{n, \zeta} \in \widehat{\Gamma}_n^{(j)}$,
$h_{X_n}(1, \psi_{n, \zeta}) = c_\zeta \cdot p^{\sum_{v \in V^{\mathrm{ram}}, k_v \ge j} (n - k_v)}$
with $c_\zeta$ independent of $n$. -/
theorem ram_i_eval_single {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {j : ℕ} (hj1 : j ≤ T.maxRamExp)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ j)) :
    ∃ c : ℂ_[p], ∀ n : ℕ, ∀ hn : T.maxRamExp ≤ n,
      let ψ := mkLevelChar p n (pow_level_of_isPrimitiveRoot (hj1.trans hn) hζ)
      (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1 =
        c * (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
          (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
          (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) := by
  classical
  let _ : DecidableEq X.V := Classical.decEq X.V
  let U := {v : X.V // T.𝒢 v = ⊥ ∨ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv}
  let D_U : Matrix U U ℂ_[p] := Matrix.diagonal fun u ↦ (valency X u.1 : ℂ_[p])
  let A_U : Matrix U U ℂ_[p] := Matrix.of fun u₁ u₂ ↦
    ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u₂.1 ∧ X.tgt s = u₁.1),
      ζ ^ (PadicInt.toZModPow j (T.α s)).val
  refine ⟨(D_U - A_U).det, fun n hn ↦ ?_⟩; dsimp only
  have hjn : j ≤ n := hj1.trans hn
  let ψ := mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζ)
  have hψ : ψ ∈ levelCharsOfOrder ℂ_[p] p n j := mkLevelChar_mem_levelCharsOfOrder p hjn hζ
  let eU : U ≃ UnramifiedFor (T.levelSubgroup n) ψ :=
    { toFun := fun u ↦ ⟨u.1, (unramified_levelSubgroup_iff_ramExp_ge T hjn hψ u.1).mpr u.2⟩
      invFun := fun u ↦ ⟨u.1, (unramified_levelSubgroup_iff_ramExp_ge T hjn hψ u.1).mp u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype (UnramifiedFor (T.levelSubgroup n) ψ) := Fintype.ofEquiv U eU
  have hev := eval_one_artinHChar_voltage ℂ_[p] X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n) ψ
  have hpj : (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) ^ p ^ j = 1 := by
    rw [show (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) = ζ from mkLevelChar_apply_one p n _,
      hζ.pow_eq_one]
  have hdet1 := det_unramified_submatrix_congr T hjn ψ hpj eU Subtype.val fun _ ↦ rfl
  simp_rw [show (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) = ζ from mkLevelChar_apply_one p n _] at hdet1
  have hdet2 : ((unramifiedVoltageNormMatrix ℂ_[p] X (T.levelSubgroup n) ψ).map
        (charAlgHom ψ)).det =
      (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
        (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
        (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) := by
    rw [det_unramifiedVoltageNormMatrix_map_charAlgHom,
      ← Fintype.prod_equiv eU (fun u ↦ (Nat.card (T.levelSubgroup n u.1) : ℂ_[p]))
        (fun u ↦ (Nat.card (T.levelSubgroup n u.1) : ℂ_[p])) (fun _ ↦ rfl),
      ← Fintype.prod_subtype_mul_prod_subtype (fun u : U ↦ T.𝒢 u.1 = ⊥)
        (fun u : U ↦ (Nat.card (T.levelSubgroup n u.1) : ℂ_[p]))]
    have h1_prod : (∏ u : {u : U // T.𝒢 u.1 = ⊥},
        (Nat.card (T.levelSubgroup n u.1.1) : ℂ_[p])) = 1 :=
      Finset.prod_eq_one fun u _ ↦ by rw [T.card_levelSubgroup_of_eq_bot n u.2, Nat.cast_one]
    rw [h1_prod, one_mul, ← Finset.prod_pow_eq_pow_sum]
    symm
    refine Finset.prod_bij
      (fun v hv ↦ (⟨⟨v.1, Or.inr ⟨(T.mem_ramifiedFinset v.1).mp v.2, (Finset.mem_filter.mp hv).2⟩⟩,
        (T.mem_ramifiedFinset v.1).mp v.2⟩ : {u : U // ¬ T.𝒢 u.1 = ⊥}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {u : U // ¬ T.𝒢 u.1 = ⊥} ↦ x.1.1) h))
      (fun u _ ↦ ⟨⟨u.1.1, (T.mem_ramifiedFinset u.1.1).mpr u.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
          u.1.2.elim (fun h0 ↦ absurd h0 u.2) fun ⟨_, hj'⟩ ↦ hj'⟩,
        Subtype.ext (Subtype.ext rfl)⟩)
      fun v _ ↦ by
        have hv : T.𝒢 v.1 ≠ ⊥ := (T.mem_ramifiedFinset v.1).mp v.2
        rw [T.card_levelSubgroup_of_ne_bot hv ((T.ramExp_le_maxRamExp v.1 hv).trans hn),
          Nat.cast_pow]
  change (artinHChar ℂ_[p] (levelGroup p n)
    (voltageGraph X (T.levelSubgroup n) (T.levelVoltage n) _) ψ).eval 1 = _
  rw [hev, hdet1, hdet2]

/-- Product-over-layer evaluation for $j \le n_1$ (Proposition 6.10):
$\prod_{\psi \in \widehat{\Gamma}_n^{(j)}} h_{X_n}(1, \psi) = C_j \cdot (p^n)^{\lambda_j}$
with $\lambda_j = \varphi(p^j) \cdot |\{v \in V^{\mathrm{ram}} : k_v \ge j\}|$ and $C_j$
independent of $n$. -/
theorem ram_i_prod_eq_monomial {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {j : ℕ} (hj1 : j ≤ T.maxRamExp) :
    ∃ C_j : ℂ_[p], ∀ n : ℕ, T.maxRamExp ≤ n →
      (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
        C_j * ((p : ℂ_[p]) ^ n) ^
          (Nat.totient (p ^ j) *
            (let _ := Classical.decPred fun v : X.V ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv
             T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card) := by
  classical
  have hprim_ex : ∀ ζ : ℂ_[p], ∀ hζ : ζ ∈ primitiveRoots (p ^ j) ℂ_[p],
      ∃ c : ℂ_[p], ∀ n : ℕ, ∀ hn : T.maxRamExp ≤ n,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n)
          (mkLevelChar p n (pow_level_of_isPrimitiveRoot (hj1.trans hn)
            ((mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ)))).eval 1 =
          c * (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
            (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
            (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) :=
    fun _ hζ ↦ ram_i_eval_single T hj1 ((mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ)
  choose c hc using hprim_ex
  let K_exp : ℕ := ∑ v ∈ T.ramifiedFinset.attach.filter
    (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
    T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)
  let C_j : ℂ_[p] := (∏ ζ ∈ (primitiveRoots (p ^ j) ℂ_[p]).attach, c ζ.1 ζ.2) *
    ((p : ℂ_[p])⁻¹ ^ K_exp) ^ Nat.totient (p ^ j)
  refine ⟨C_j, fun n hn ↦ ?_⟩
  have hjn : j ≤ n := hj1.trans hn
  have hprod_bij : (∏ ψ ∈ levelCharsOfOrder ℂ_[p] p n j,
        (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1) =
      ∏ ζ ∈ (primitiveRoots (p ^ j) ℂ_[p]).attach,
        (c ζ.1 ζ.2 * (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
          (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
          (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)))) := by
    refine Finset.prod_bij (fun ψ hψ ↦ ⟨(ψ (Multiplicative.ofAdd 1) : ℂ_[p]),
      (mem_primitiveRoots (pow_pos hp.out.pos j)).mpr
        ((mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun ψ₁ _ ψ₂ _ heq ↦ MonoidHom.ext fun x ↦ Units.ext <| by
        have hval := congrArg Subtype.val heq
        dsimp only at hval
        change (ψ₁ x : ℂ_[p]) = (ψ₂ x : ℂ_[p])
        rw [levelChar_apply_eq_pow ψ₁ x, levelChar_apply_eq_pow ψ₂ x, hval])
      (fun ⟨ζ, hζ⟩ _ ↦ by
        have hζp : IsPrimitiveRoot ζ (p ^ j) := (mem_primitiveRoots (pow_pos hp.out.pos j)).mp hζ
        exact ⟨mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp),
          mkLevelChar_mem_levelCharsOfOrder p hjn hζp,
          Subtype.ext (mkLevelChar_apply_one p n (pow_level_of_isPrimitiveRoot hjn hζp))⟩)
      fun ψ hψ ↦ by
        have hζp : IsPrimitiveRoot (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) (p ^ j) :=
          (mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ
        have hψ_eq : mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp) = ψ :=
          MonoidHom.ext fun x ↦ Units.ext <| by
            change ((mkLevelChar p n (pow_level_of_isPrimitiveRoot hjn hζp)) x : ℂ_[p]) =
              (ψ x : ℂ_[p])
            rw [levelChar_apply_eq_pow (mkLevelChar p n _) x, mkLevelChar_apply_one,
              levelChar_apply_eq_pow ψ x]
        simpa [hψ_eq] using hc _ ((mem_primitiveRoots (pow_pos hp.out.pos j)).mpr hζp) n hn
  have hsum_exp : (∑ v ∈ T.ramifiedFinset.attach.filter
        (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
        (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) + K_exp =
      n * (T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card := by
    dsimp only [K_exp]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ ↦
      Nat.sub_add_cancel ((T.ramExp_le_maxRamExp v.1 _).trans hn), Finset.sum_const, smul_eq_mul,
      mul_comm, card_ramifiedAttach_filter T (fun v hv ↦ j ≤ T.ramExp v hv)]
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow_split : (p : ℂ_[p]) ^ (∑ v ∈ T.ramifiedFinset.attach.filter
        (fun v ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)),
        (n - T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))) =
      (p : ℂ_[p])⁻¹ ^ K_exp * ((p : ℂ_[p]) ^ n) ^
        (T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card := by
    rw [← pow_mul, ← hsum_exp, pow_add, inv_pow, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero _ hp_ne), mul_one]
  have hcard_prim : (primitiveRoots (p ^ j) ℂ_[p]).card = Nat.totient (p ^ j) := by
    have : NeZero ((p ^ j : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero j hp.out.ne_zero)⟩
    obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ j)
    exact hζ₀.card_primitiveRoots
  rw [hprod_bij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach, hcard_prim,
    hpow_split]
  dsimp only [C_j]
  have hr : ∀ a b c : ℂ_[p], ∀ e₁ e₂ : ℕ, (a * (b * c ^ e₂) ^ e₁) = (a * b ^ e₁) * c ^ (e₁ * e₂) :=
    fun a b c e₁ e₂ ↦ by rw [mul_pow, ← pow_mul]; ring
  rw [hr]; congr 4; ext v; simp

/-- Equation `(6.13)`:
$\sum_{j=1}^{n_1} \varphi(p^j) |\{v \in V^{\mathrm{ram}} : k_v \ge j\}| =
\sum_{j=0}^{n_1} p^j |\{v \in V^{\mathrm{ram}} : k_v = j\}| - |V^{\mathrm{ram}}|$. -/
theorem lambda_analytic_sum {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] (T : ZpVoltageTower p X) :
    (∑ j ∈ Finset.Icc 1 T.maxRamExp,
      (Nat.totient (p ^ j) : ℤ) *
        ((let _ := Classical.decPred fun v : X.V ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv
          T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card : ℤ)) =
      (∑ j ∈ Finset.range (T.maxRamExp + 1),
        (p ^ j : ℤ) *
          ((let _ := Classical.decPred fun v : X.V ↦ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j
            T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j)).card : ℤ)) -
        (T.ramifiedFinset.card : ℤ) := by
  classical
  have hsum_v : (∑ j ∈ Finset.Icc 1 T.maxRamExp,
      (Nat.totient (p ^ j) : ℤ) *
        ((T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card : ℤ)) =
      ∑ v ∈ T.ramifiedFinset.attach,
        ((p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) - 1) := by
    have hrewrite : (∑ j ∈ Finset.Icc 1 T.maxRamExp,
        (Nat.totient (p ^ j) : ℤ) *
          ((T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, j ≤ T.ramExp v hv)).card : ℤ)) =
        ∑ j ∈ Finset.Icc 1 T.maxRamExp,
          ∑ v ∈ T.ramifiedFinset.attach,
            if j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) then
              (Nat.totient (p ^ j) : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_ramifiedAttach_filter T (fun v hv ↦ j ≤ T.ramExp v hv)]
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hk := T.ramExp_le_maxRamExp _ ((T.mem_ramifiedFinset v.1).mp v.2)
    have hsplit : (Finset.Icc 1 T.maxRamExp).filter
        (fun j ↦ j ≤ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)) =
        Finset.Icc 1 (T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hsplit]
    have hdiv := Nat.sum_totient (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))
    rw [Nat.divisors_prime_pow hp.out, Finset.sum_map] at hdiv
    simp only [Function.Embedding.coeFn_mk] at hdiv
    rw [Finset.sum_range_succ', pow_zero, Nat.totient_one] at hdiv
    have hIcc : Finset.Icc 1 (T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)) =
        (Finset.range (T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
    have hdiv_z := congrArg (Nat.cast : ℕ → ℤ) hdiv
    push_cast at hdiv_z; linarith
  have hrhs : (∑ j ∈ Finset.range (T.maxRamExp + 1),
      (p ^ j : ℤ) *
        ((T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j)).card : ℤ)) -
      (T.ramifiedFinset.card : ℤ) =
      ∑ v ∈ T.ramifiedFinset.attach,
        ((p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) - 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun v : T.ramifiedFinset ↦ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))
      (f := fun v : T.ramifiedFinset ↦
        (p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) - 1)
      (s := T.ramifiedFinset.attach) (t := Finset.range (T.maxRamExp + 1))
      fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (T.ramExp_le_maxRamExp _ _))
    rw [← hfib]
    have heq1 : (∑ j ∈ Finset.range (T.maxRamExp + 1),
        ∑ v ∈ T.ramifiedFinset.attach with
          T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) = j,
          ((p ^ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) : ℤ) - 1)) =
        ∑ j ∈ Finset.range (T.maxRamExp + 1),
          ((p ^ j : ℤ) - 1) *
            ((T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j)).card : ℤ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
          Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_ramifiedAttach_filter T (fun v hv ↦ T.ramExp v hv = j)]
    rw [heq1]; simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib]; congr 1
    have hcard_nat : (∑ j ∈ Finset.range (T.maxRamExp + 1),
        (T.ramifiedFinset.filter (fun v ↦ ∃ hv : T.𝒢 v ≠ ⊥, T.ramExp v hv = j)).card) =
        T.ramifiedFinset.card := by
      rw [← Finset.card_attach, Finset.card_eq_sum_card_fiberwise
        (f := fun v : T.ramifiedFinset ↦ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2))
        (s := T.ramifiedFinset.attach) (t := Finset.range (T.maxRamExp + 1))
        fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (T.ramExp_le_maxRamExp _ _))]
      exact Finset.sum_congr rfl fun j _ ↦
        (card_ramifiedAttach_filter T (fun v hv ↦ T.ramExp v hv = j)).symm
    have hcard_z := congrArg (Nat.cast : ℕ → ℤ) hcard_nat.symm
    push_cast at hcard_z; exact hcard_z
  convert hsum_v.trans hrhs.symm

/-- Proposition 6.11, algebraic evaluation identity: for $n_1 < j \le n$ and
any $\psi \in \widehat{\Gamma}_n^{(j)}$, $h_{X_n}(1, \psi) = g(\psi(\bar{1}) - 1)$. -/
theorem unr_i_eval_eq {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Fintype X.V] [DecidableEq X.V] [Fintype X.E] (T : ZpVoltageTower p X)
    {n j : ℕ} (hj1 : T.maxRamExp < j) (hjn : j ≤ n)
    {ψ : DualChars ℂ_[p] (levelGroup p n)} (hψ : ψ ∈ levelCharsOfOrder ℂ_[p] p n j) :
    (artinHChar ℂ_[p] (levelGroup p n) (T.levelGraph n) ψ).eval 1 =
      evalAtRootSubOne p T.unramifiedPowerSeries (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) := by
  classical
  have hunr_iff (v : X.V) : T.levelSubgroup n v ≤ ψ.ker ↔ v ∈ T.unramifiedFinset := by
    rw [unramified_levelSubgroup_iff_ramExp_ge T hjn hψ v, T.mem_unramifiedFinset]
    exact ⟨fun h ↦ h.elim id fun ⟨hv, hjle⟩ ↦
      absurd (hjle.trans_lt ((T.ramExp_le_maxRamExp v hv).trans_lt hj1)) (lt_irrefl j), Or.inl⟩
  let eU : T.UnrV ≃ UnramifiedFor (T.levelSubgroup n) ψ :=
    { toFun := fun u ↦ ⟨u.1, (hunr_iff u.1).mpr u.2⟩
      invFun := fun u ↦ ⟨u.1, (hunr_iff u.1).mp u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype (UnramifiedFor (T.levelSubgroup n) ψ) := Fintype.ofEquiv T.UnrV eU
  have hev := eval_one_artinHChar_voltage ℂ_[p] X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n) ψ
  have hprim : IsPrimitiveRoot (ψ (Multiplicative.ofAdd 1) : ℂ_[p]) (p ^ j) :=
    (mem_levelCharsOfOrder_iff_isPrimitiveRoot n j ψ).mp hψ
  have hnorm1 : ((unramifiedVoltageNormMatrix ℂ_[p] X (T.levelSubgroup n) ψ).map
      (charAlgHom ψ)).det = 1 := by
    rw [det_unramifiedVoltageNormMatrix_map_charAlgHom]
    exact Finset.prod_eq_one fun u _ ↦ by
      rw [T.card_levelSubgroup_of_eq_bot n
        ((T.mem_unramifiedFinset u.1).mp ((hunr_iff u.1).mp u.2)), Nat.cast_one]
  change (artinHChar ℂ_[p] (levelGroup p n)
    (voltageGraph X (T.levelSubgroup n) (T.levelVoltage n) _) ψ).eval 1 = _
  rw [hev, T.evalAtRootSubOne_unramifiedPowerSeries (pow_level_of_isPrimitiveRoot hjn hprim),
    hnorm1, mul_one]
  exact det_unramified_submatrix_congr T le_rfl ψ (levelChar_gen_pow ψ) eU Subtype.val fun _ ↦ rfl

end LayerEvaluations

end
end Papers.arxiv_2508_07373
