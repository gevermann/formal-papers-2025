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

public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2508_07373.ZpVoltageTower
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate

import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Picard Groups of Serre Graphs and Projective-Limit Iwasawa Modules

Formalizes the Picard-group, pushforward, $p$-primary torsion, and projective-limit Iwasawa-module
foundations of §6.4 of Gambheera and Vallières (`arXiv:2508.07373v1`) on
`TauCeti.SerreGraph` and `TauCeti.Iwasawa` (`Pic`, `Pic0`, `card_pic0_eq_spanningTreeCount`,
`pushforwardChain0`, `pushforwardPic`, `pushforwardPic0`, `AddCommGroup.primaryComponent`,
`primaryComponentLinearMap`, `pPrimaryPic0EquivPic0Zp`, `Pic0Lambda` from Definition 6.14).

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373 ZpVoltageTower
noncomputable section
open Finset TauCeti TauCeti.SerreGraph

/-! ### §1. Picard Groups of Finite Serre Graphs and Kirchhoff Cardinality -/

/-- Coefficient-sum degree map $\mathrm{deg}_R : C_0(Y; R) \to R$. -/
def degMapR (R : Type*) [CommRing R] (Y : SerreGraph) : Chain0 R Y →ₗ[R] R :=
  Finsupp.linearCombination R fun _ ↦ (1 : R)

/-- Integer degree map $\mathrm{deg} : C_0(Y; \mathbb{Z}) \to \mathbb{Z}$. -/
abbrev degMap (Y : SerreGraph) : Chain0 ℤ Y →ₗ[ℤ] ℤ := degMapR ℤ Y

@[simp] theorem degMapR_single (R : Type*) [CommRing R] (Y : SerreGraph) (w : Y.V) (a : R) :
    degMapR R Y (Finsupp.single w a) = a := by simp [degMapR]

/-- On a vertex-finite Serre graph, `degMapR R Y c` equals $\sum_{w \in V_Y} c_w$. -/
theorem degMapR_eq_sum (R : Type*) [CommRing R] (Y : SerreGraph) [Fintype Y.V] (c : Chain0 R Y) :
    degMapR R Y c = ∑ w : Y.V, c w := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single c]
  rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ degMapR_single R Y w (c w)

/-- Every basis Laplacian vector $\mathcal{L}(w)$ has degree zero. -/
theorem degMapR_laplacianOp_single (R : Type*) [CommRing R] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] (w : Y.V) :
    degMapR R Y (laplacianOp R Y (Finsupp.single w 1)) = 0 := by
  rw [laplacianOp_apply, map_sub, valencyOp_single, map_smul, degMapR_single, smul_eq_mul,
    mul_one, adjOp_single, map_sum]
  simp only [degMapR_single, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Set.toFinite {e : Y.E | Y.src e = w}).toFinset.card = valency Y w := by
    classical
    have _ : Finite {e : Y.E | Y.src e = w} := ‹∀ w, Finite {e : Y.E // Y.src e = w}› w
    let _ := Fintype.ofFinite ↑{e : Y.E | Y.src e = w}
    rw [valency_def, Set.Finite.card_toFinset]
    exact (Nat.card_eq_fintype_card (α := {e : Y.E // Y.src e = w})).symm
  rw [hcard, sub_self]

/-- Principal divisors over `R` have degree zero: $\mathrm{Pr}_R(Y) \le \ker(\mathrm{deg}_R)$. -/
theorem principalDivisors_le_ker_degMapR (R : Type*) [CommRing R] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] :
    PrincipalDivisors R Y ≤ LinearMap.ker (degMapR R Y) := by
  rw [principalDivisors_def, LinearMap.range_le_ker_iff]
  exact Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (by simp [degMapR_laplacianOp_single])

/-- Principal divisors in $C_0(Y; \mathbb{Z})$ have degree zero. -/
theorem degMap_laplacianOp_eq_zero (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] (c : Chain0 ℤ Y) :
    degMap Y (laplacianOp ℤ Y c) = 0 :=
  LinearMap.mem_ker.mp (principalDivisors_le_ker_degMapR ℤ Y
    (by rw [principalDivisors_def]; exact ⟨c, rfl⟩))

/-- Submodule $\mathrm{Div}^0(Y) = \ker(\mathrm{deg})$ of degree-zero divisors on `Y`. -/
def Div0 (Y : SerreGraph) : Submodule ℤ (Chain0 ℤ Y) := LinearMap.ker (degMap Y)

/-- Picard module $\mathrm{Pic}_R(Y) = C_0(Y; R) / \mathrm{Pr}_R(Y)$ with coefficients in `R`. -/
abbrev PicR (R : Type*) [CommRing R] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Type _ := Chain0 R Y ⧸ PrincipalDivisors R Y

/-- The Picard group $\mathrm{Pic}(Y) = C_0(Y; \mathbb{Z}) / \mathrm{Pr}(Y)$ of `Y`. -/
abbrev Pic (Y : SerreGraph) [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Type _ := PicR ℤ Y

/-- Induced degree homomorphism $\mathrm{deg}_R : \mathrm{Pic}_R(Y) \to R$. -/
def degPicR (R : Type*) [CommRing R] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : PicR R Y →ₗ[R] R :=
  Submodule.liftQ (PrincipalDivisors R Y) (degMapR R Y) (principalDivisors_le_ker_degMapR R Y)

/-- Induced integer degree map $\mathrm{deg} : \mathrm{Pic}(Y) \to \mathbb{Z}$. -/
abbrev degPic (Y : SerreGraph) [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Pic Y →ₗ[ℤ] ℤ :=
  degPicR ℤ Y

@[simp] theorem degPicR_mk (R : Type*) [CommRing R] (Y : SerreGraph)
    [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] (c : Chain0 R Y) :
    degPicR R Y (Submodule.Quotient.mk c) = degMapR R Y c := Submodule.liftQ_apply _ _ c

/-- The degree-zero Picard group $\mathrm{Pic}^0(Y) = \ker(\mathrm{deg})$. -/
abbrev Pic0 (Y : SerreGraph) [∀ w : Y.V, Finite {e : Y.E // Y.src e = w}] : Type _ :=
  ↥(LinearMap.ker (degPic Y))

private lemma laplacianOp_eq_mulVec (R : Type*) [CommRing R] (Y : SerreGraph)
    [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] (c : Chain0 R Y) (v : Y.V) :
    laplacianOp R Y c v = (laplacianMatrix Y R *ᵥ fun w ↦ c w) v := by
  have hm := LinearMap.toMatrix_mulVec_repr (Finsupp.basisSingleOne (ι := Y.V) (R := R))
    Finsupp.basisSingleOne (laplacianOp R Y) c
  rw [toMatrix_laplacianOp] at hm
  simpa [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply] using (congrFun hm v).symm

private lemma sum_subtype_ne_eq_erase {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (a : α) (f : α → M) : ∑ u : {v : α // v ≠ a}, f u.1 = ∑ w ∈ Finset.univ.erase a, f w :=
  Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying $\ker(\mathrm{deg}_R : \mathrm{Pic}_R(Y) \to R)$ with the
reduced-Laplacian cokernel $R^{V_Y \setminus \{v_0\}} / \mathrm{im}(L_{\mathrm{red}})$. -/
def pic0REquivReducedCoker (R : Type*) [CommRing R] (Y : SerreGraph)
    [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] (v₀ : Y.V) :
    ↥(LinearMap.ker (degPicR R Y)) ≃ₗ[R]
      (({v : Y.V // v ≠ v₀} → R) ⧸
        LinearMap.range
          (((laplacianMatrix Y R).submatrix
            (Subtype.val : {v : Y.V // v ≠ v₀} → Y.V)
            (Subtype.val : {v : Y.V // v ≠ v₀} → Y.V)).mulVecLin)) := by
  let S := {v : Y.V // v ≠ v₀}
  let Lred : Matrix S S R := (laplacianMatrix Y R).submatrix Subtype.val Subtype.val
  let N := LinearMap.range Lred.mulVecLin
  let resMap : Chain0 R Y →ₗ[R] (S → R) :=
    { toFun := fun c u ↦ c u.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpr : PrincipalDivisors R Y ≤ N.comap resMap := by
    rw [principalDivisors_def]; rintro _ ⟨c, rfl⟩; rw [Submodule.mem_comap]
    let uAll : Chain0 R Y := ∑ w : Y.V, Finsupp.single w (1 : R)
    let c' : Chain0 R Y := c - (c v₀) • uAll
    have hc'_lap : laplacianOp R Y c' = laplacianOp R Y c := by
      rw [map_sub, map_smul, laplacianOp_sum_single_eq_zero, smul_zero, sub_zero]
    have hc'_v₀ : c' v₀ = 0 := by
      have hu : uAll v₀ = 1 := by rw [← Finsupp.lapply_apply (R := R) v₀ uAll, map_sum]; simp
      simp [c', hu]
    refine ⟨fun u : S ↦ c' u.1, funext fun u ↦ ?_⟩
    change (Lred *ᵥ fun u' : S ↦ c' u'.1) u = laplacianOp R Y c u.1
    rw [← hc'_lap, laplacianOp_eq_mulVec]
    simp only [Matrix.mulVec, dotProduct, Lred, Matrix.submatrix_apply]
    symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hc'_v₀, mul_zero, zero_add]
    exact (sum_subtype_ne_eq_erase v₀ fun w ↦ laplacianMatrix Y R u.1 w * c' w).symm
  let toCoker : ↥(LinearMap.ker (degPicR R Y)) →ₗ[R] ((S → R) ⧸ N) :=
    (Submodule.mapQ (PrincipalDivisors R Y) N resMap hpr).comp (LinearMap.ker (degPicR R Y)).subtype
  let liftVec : (S → R) →ₗ[R] Chain0 R Y :=
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun w ↦
        if hw : w = v₀ then -∑ u : S, f u else f ⟨w, hw⟩
      map_add' := fun f g ↦ Finsupp.ext fun w ↦ by
        simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        split_ifs with hw
        · simp only [Pi.add_apply]; rw [Finset.sum_add_distrib, neg_add]
        · rfl
      map_smul' := fun r f ↦ Finsupp.ext fun w ↦ by
        simp only [Finsupp.smul_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs with hw <;> [rw [← Finset.mul_sum, mul_neg]; rfl] }
  have hlift_deg : ∀ f : S → R, degMapR R Y (liftVec f) = 0 := fun f ↦ by
    rw [degMapR_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have hv₀ : liftVec f v₀ = -∑ u : S, f u := by simp [liftVec]
    have hrest : ∑ w ∈ Finset.univ.erase v₀, liftVec f w = ∑ u : S, f u := by
      rw [← sum_subtype_ne_eq_erase v₀ (fun w ↦ liftVec f w)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        change (if hw : u.1 = v₀ then -∑ u' : S, f u' else f ⟨u.1, hw⟩) = f u
        exact dite_eq_right fun h ↦ absurd h u.2
    rw [hv₀, hrest, neg_add_cancel]
  let liftKerRaw : (S → R) →ₗ[R] ↥(LinearMap.ker (degPicR R Y)) :=
    { toFun := fun f ↦ ⟨Submodule.Quotient.mk (liftVec f), by
        rw [LinearMap.mem_ker, degPicR_mk, hlift_deg]⟩
      map_add' := fun f g ↦ Subtype.ext (by
        change Submodule.Quotient.mk (liftVec (f + g)) = Submodule.Quotient.mk _ + _
        rw [map_add, Submodule.Quotient.mk_add])
      map_smul' := fun r f ↦ Subtype.ext (by
        change Submodule.Quotient.mk (liftVec (r • f)) = r • Submodule.Quotient.mk _
        rw [map_smul, Submodule.Quotient.mk_smul]) }
  have hlift_ker : N ≤ LinearMap.ker liftKerRaw := by
    rintro _ ⟨g, rfl⟩; rw [LinearMap.mem_ker]; apply Subtype.ext
    change Submodule.Quotient.mk (liftVec (Lred.mulVecLin g)) = (0 : PicR R Y)
    rw [Submodule.Quotient.mk_eq_zero, principalDivisors_def]
    let cg : Chain0 R Y :=
      Finsupp.equivFunOnFinite.symm fun w ↦ if hw : w = v₀ then 0 else g ⟨w, hw⟩
    refine ⟨cg, ?_⟩
    have hcg_deg : degMapR R Y (laplacianOp R Y cg) = 0 :=
      LinearMap.mem_ker.mp (principalDivisors_le_ker_degMapR R Y
        (by rw [principalDivisors_def]; exact ⟨cg, rfl⟩))
    have hmatch : ∀ u : S, laplacianOp R Y cg u.1 = liftVec (Lred.mulVecLin g) u.1 := fun u ↦ by
      rw [laplacianOp_eq_mulVec]
      change (laplacianMatrix Y R *ᵥ fun w ↦ cg w) u.1 =
        if hw : u.1 = v₀ then -∑ u' : S, (Lred *ᵥ g) u' else (Lred *ᵥ g) ⟨u.1, hw⟩
      rw [dite_eq_right fun h ↦ absurd h u.2]
      simp only [Matrix.mulVec, dotProduct, Lred, Matrix.submatrix_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), show cg v₀ = 0 by simp [cg],
        mul_zero, zero_add, ← sum_subtype_ne_eq_erase v₀]
      exact Finset.sum_congr rfl fun u' _ ↦ by
        change laplacianMatrix Y R u.1 u'.1 * (if hw : u'.1 = v₀ then 0 else g ⟨u'.1, hw⟩) = _
        rw [dite_eq_right fun h ↦ absurd h u'.2]
    ext w; by_cases hw : w = v₀
    · have h1 := degMapR_eq_sum R Y (laplacianOp R Y cg)
      have h2 := degMapR_eq_sum R Y (liftVec (Lred.mulVecLin g))
      rw [hcg_deg, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at h1
      rw [hlift_deg, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at h2
      rw [Finset.sum_congr rfl fun u hu ↦ hmatch ⟨u, (Finset.mem_erase.mp hu).1⟩] at h1
      rw [hw]; exact add_right_cancel (h1.symm.trans h2)
    · exact hmatch ⟨w, hw⟩
  refine LinearEquiv.ofLinearMap toCoker (Submodule.liftQ N liftKerRaw hlift_ker) ?_ ?_
  · refine LinearMap.ext fun q ↦ ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective N q
    change Submodule.Quotient.mk (resMap (liftVec f)) = Submodule.Quotient.mk f
    congr 1; ext u; change (if hw : u.1 = v₀ then -∑ u' : S, f u' else f ⟨u.1, hw⟩) = f u
    exact dite_eq_right fun h ↦ absurd h u.2
  · refine LinearMap.ext fun ⟨q, hq⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors R Y) q
    have hc_deg : degMapR R Y c = 0 := by simpa using LinearMap.mem_ker.mp hq
    apply Subtype.ext; change Submodule.Quotient.mk (liftVec (resMap c)) = Submodule.Quotient.mk c
    congr 1; ext w; change (if hw : w = v₀ then -∑ u : S, c u.1 else c w) = c w
    split_ifs with hw
    · rw [degMapR_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hc_deg
      rw [hw, sum_subtype_ne_eq_erase v₀ (fun u ↦ c u)]
      exact (eq_neg_of_add_eq_zero_left hc_deg).symm
    · rfl

@[simp] theorem pic0REquivReducedCoker_mk (R : Type*) [CommRing R] (Y : SerreGraph)
    [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] (v₀ : Y.V) (c : Chain0 R Y)
    (hc : Submodule.Quotient.mk c ∈ LinearMap.ker (degPicR R Y)) :
    pic0REquivReducedCoker R Y v₀ ⟨Submodule.Quotient.mk c, hc⟩ =
      Submodule.Quotient.mk (fun u : {v : Y.V // v ≠ v₀} ↦ c u.1) := by rfl

/-- Determinant of the reduced integer Laplacian matrix at `v₀` equals `spanningTreeCount Y`. -/
theorem det_reducedLaplacian_eq_spanningTreeCount (Y : SerreGraph)
    [Fintype Y.V] [Fintype Y.E] [DecidableEq Y.V] (v₀ : Y.V) :
    ((laplacianMatrix Y ℤ).submatrix
      (Subtype.val : {v : Y.V // v ≠ v₀} → Y.V)
      (Subtype.val : {v : Y.V // v ≠ v₀} → Y.V)).det =
      (spanningTreeCount Y : ℤ) := by
  let S := {v : Y.V // v ≠ v₀}
  let M : Matrix Y.V Y.V ℤ := (laplacianMatrix Y ℤ).updateRow v₀ (Pi.single v₀ 1)
  have hMdet : M.det = (spanningTreeCount Y : ℤ) := by
    rw [(Matrix.adjugate_apply (laplacianMatrix Y ℤ) v₀ v₀).symm,
      adjugate_laplacianMatrix_eq_spanningTreeCount]
  let eSum : Unit ⊕ S ≃ Y.V :=
    { toFun := Sum.elim (fun _ ↦ v₀) Subtype.val
      invFun := fun w ↦ if hw : w = v₀ then Sum.inl () else Sum.inr ⟨w, hw⟩
      left_inv := fun | Sum.inl _ => by simp | Sum.inr ⟨w, hw⟩ => by simp [hw]
      right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
  have hre : (M.submatrix eSum eSum).det = M.det := Matrix.det_submatrix_equiv_self eSum M
  let Lred : Matrix S S ℤ := (laplacianMatrix Y ℤ).submatrix Subtype.val Subtype.val
  have hblk : M.submatrix eSum eSum =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0
        (Matrix.of fun (u : S) (_ : Unit) ↦ laplacianMatrix Y ℤ u.1 v₀) Lred := by
    ext (i | u) (j | w)
    · simp [eSum, M]
    · simp [eSum, M, Pi.single_eq_of_ne w.2]
    · simp [eSum, M, Matrix.updateRow_ne u.2]
    · simp [eSum, M, Lred, Matrix.updateRow_ne u.2]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hre
  exact hre.trans hMdet

/-- Kirchhoff's formula: `Nat.card (Pic0 Y) = spanningTreeCount Y`. -/
theorem card_pic0_eq_spanningTreeCount (Y : SerreGraph) [Finite Y.V] [Finite Y.E]
    (hY : Y.Connected) : Nat.card (Pic0 Y) = spanningTreeCount Y := by
  classical
  let _ := Fintype.ofFinite Y.V; let _ := Fintype.ofFinite Y.E
  obtain ⟨v₀⟩ := (Y.connected_iff.mp hY).1; obtain ⟨T₀⟩ := Y.exists_spanningTree hY
  have hκ_pos : 0 < spanningTreeCount Y := by
    rw [spanningTreeCount_def]; exact @Nat.card_pos Y.SpanningTree ⟨T₀⟩ _
  let S := {v : Y.V // v ≠ v₀}
  let Lred : Matrix S S ℤ := (laplacianMatrix Y ℤ).submatrix Subtype.val Subtype.val
  have hdet : Lred.det = (spanningTreeCount Y : ℤ) := det_reducedLaplacian_eq_spanningTreeCount Y v₀
  let b : Module.Basis S ℤ (S → ℤ) := Pi.basisFun ℤ S
  have hmat : LinearMap.toMatrix b b Lred.mulVecLin = Lred := by
    ext i j; simp [b, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hind := LinearMap.index_range_eq_natAbs_det_toMatrix b b Lred.mulVecLin
  rw [hmat, hdet, Int.natAbs_natCast, AddSubgroup.index_eq_card] at hind
  exact (Nat.card_congr (pic0REquivReducedCoker ℤ Y v₀).toEquiv).trans hind

/-- For any finite connected Serre graph `Y`, `Pic0 Y` is finite. -/
theorem finite_pic0 (Y : SerreGraph) [Finite Y.V] [Finite Y.E] (hY : Y.Connected) :
    Finite (Pic0 Y) := by
  obtain ⟨T₀⟩ := Y.exists_spanningTree hY
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_pic0_eq_spanningTreeCount Y hY, spanningTreeCount_def]
  exact (@Nat.card_pos Y.SpanningTree ⟨T₀⟩ _).ne'

/-! ### §2. Branched-Cover Pushforward, $p$-Primary Torsion, and Level Identification -/

/-- Pushforward of `R`-valued $0$-chains along $f : Y \to X$. -/
def pushforwardChain0R (R : Type*) [CommRing R] {Y X : SerreGraph} (f : BranchedCover Y X) :
    Chain0 R Y →ₗ[R] Chain0 R X := Finsupp.lmapDomain R R f.mapV

/-- Integer divisor pushforward $f_* : C_0(Y; \mathbb{Z}) \to C_0(X; \mathbb{Z})$. -/
abbrev pushforwardChain0 {Y X : SerreGraph} (f : BranchedCover Y X) :
    Chain0 ℤ Y →ₗ[ℤ] Chain0 ℤ X := pushforwardChain0R ℤ f

@[simp] theorem pushforwardChain0R_single (R : Type*) [CommRing R] {Y X : SerreGraph}
    (f : BranchedCover Y X) (w : Y.V) (a : R) :
    pushforwardChain0R R f (Finsupp.single w a) = Finsupp.single (f.mapV w) a := by
  simp [pushforwardChain0R]

/-- Pointwise evaluation of `pushforwardChain0R` on a finite-vertex cover as a fiber sum. -/
theorem pushforwardChain0R_apply (R : Type*) [CommRing R] {Y X : SerreGraph} [Fintype Y.V]
    [DecidableEq X.V] (f : BranchedCover Y X) (c : Chain0 R Y) (v : X.V) :
    pushforwardChain0R R f c v =
      ∑ w ∈ Finset.univ.filter (fun w : Y.V ↦ f.mapV w = v), c w := by
  classical
  rw [← Finsupp.lapply_apply (R := R) v]
  conv_lhs => rw [← Finsupp.univ_sum_single c]
  rw [map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [pushforwardChain0R_single, Finsupp.lapply_apply, Finsupp.single_apply]

@[simp] theorem degMapR_pushforwardChain0R (R : Type*) [CommRing R] {Y X : SerreGraph}
    (f : BranchedCover Y X) (c : Chain0 R Y) :
    degMapR R X (pushforwardChain0R R f c) = degMapR R Y c := by
  induction c using Finsupp.induction_linear <;> simp [*]

/-- Pushforward of a basis Laplacian vector: $f_*(\mathcal{L}_Y(w)) = m_w \mathcal{L}_X(f(w))$. -/
theorem pushforwardChain0R_laplacianOp_single (R : Type*) [CommRing R] {Y X : SerreGraph}
    [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) (w : Y.V) :
    pushforwardChain0R R f (laplacianOp R Y (Finsupp.single w 1)) =
      (f.ramIdx w : R) • laplacianOp R X (Finsupp.single (f.mapV w) 1) := by
  classical
  let _ := Fintype.ofFinite Y.E; let _ := Fintype.ofFinite X.E
  rw [laplacianOp_apply, laplacianOp_apply, map_sub, smul_sub]; congr 1
  · rw [valencyOp_single, valencyOp_single, map_smul, pushforwardChain0R_single,
      f.valency_eq_ramIdx_mul w, Nat.cast_mul, mul_smul]
  · rw [adjOp_single_outgoingDarts, adjOp_single_outgoingDarts, map_sum, Finset.smul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to fun e he ↦
      (mem_outgoingDarts X (f.mapV w) _).mpr (by rw [f.map_src, (mem_outgoingDarts Y w e).mp he])]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have htgt : ∀ e ∈ (outgoingDarts Y w).filter (fun e ↦ f.mapE e = s),
        pushforwardChain0R R f (Finsupp.single (Y.tgt e) 1) = Finsupp.single (X.tgt s) 1 :=
      fun e he ↦ by
        rw [pushforwardChain0R_single, ← Y.src_rev, ← f.map_src, f.map_rev,
          (Finset.mem_filter.mp he).2, X.src_rev]
    rw [Finset.sum_congr rfl htgt, Finset.sum_const]
    have hcard : ((outgoingDarts Y w).filter (fun e ↦ f.mapE e = s)).card = f.ramIdx w := by
      rw [← f.card_dart_fiber w s ((mem_outgoingDarts X (f.mapV w) s).mp hs),
        Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype _ fun e ↦ by simp [mem_outgoingDarts]).symm
    rw [hcard, ← Nat.cast_smul_eq_nsmul R]

/-- Integer form of $f_*(\mathcal{L}_Y(w)) = m_w \cdot \mathcal{L}_X(f(w))$. -/
theorem pushforwardChain0_laplacianOp_single {Y X : SerreGraph} [Finite Y.E] [Finite X.E]
    (f : BranchedCover Y X) (w : Y.V) :
    pushforwardChain0 f (laplacianOp ℤ Y (Finsupp.single w 1)) =
      (f.ramIdx w : ℤ) • laplacianOp ℤ X (Finsupp.single (f.mapV w) 1) :=
  pushforwardChain0R_laplacianOp_single ℤ f w

/-- Principal divisors map into principal divisors under branched-cover pushforward. -/
theorem principalDivisors_le_comap_pushforwardChain0R (R : Type*) [CommRing R] {Y X : SerreGraph}
    [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) :
    PrincipalDivisors R Y ≤ (PrincipalDivisors R X).comap (pushforwardChain0R R f) := by
  rw [principalDivisors_def, principalDivisors_def, ← Submodule.map_le_iff_le_comap]
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => rw [map_add, map_add]; exact (LinearMap.range (laplacianOp R X)).add_mem h1 h2
  | single w a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
      pushforwardChain0R_laplacianOp_single]
    exact (LinearMap.range (laplacianOp R X)).smul_mem a
      ((LinearMap.range (laplacianOp R X)).smul_mem (f.ramIdx w : R)
        ⟨Finsupp.single (f.mapV w) 1, rfl⟩)

/-- Pushforward of `R`-valued Picard classes along $f : Y \to X$. -/
def pushforwardPicR (R : Type*) [CommRing R] {Y X : SerreGraph} [Finite Y.E] [Finite X.E]
    (f : BranchedCover Y X) : PicR R Y →ₗ[R] PicR R X :=
  Submodule.mapQ (PrincipalDivisors R Y) (PrincipalDivisors R X) (pushforwardChain0R R f)
    (principalDivisors_le_comap_pushforwardChain0R R f)

/-- Pushforward $f_* : \mathrm{Pic}(Y) \to \mathrm{Pic}(X)$ along $f : Y \to X$. -/
abbrev pushforwardPic {Y X : SerreGraph} [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) :
    Pic Y →ₗ[ℤ] Pic X := pushforwardPicR ℤ f

@[simp] theorem pushforwardPicR_mk (R : Type*) [CommRing R] {Y X : SerreGraph}
    [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) (c : Chain0 R Y) :
    pushforwardPicR R f (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (pushforwardChain0R R f c) := Submodule.mapQ_apply _ _ _ c

@[simp] theorem degPicR_pushforwardPicR (R : Type*) [CommRing R] {Y X : SerreGraph}
    [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) (q : PicR R Y) :
    degPicR R X (pushforwardPicR R f q) = degPicR R Y q := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors R Y) q; simp

/-- Degree-zero Picard pushforward over `R` along $f : Y \to X$. -/
def pushforwardPic0R (R : Type*) [CommRing R] {Y X : SerreGraph} [Finite Y.E] [Finite X.E]
    (f : BranchedCover Y X) :
    ↥(LinearMap.ker (degPicR R Y)) →ₗ[R] ↥(LinearMap.ker (degPicR R X)) where
  toFun x := ⟨pushforwardPicR R f x.1, by
    rw [LinearMap.mem_ker, degPicR_pushforwardPicR]; exact LinearMap.mem_ker.mp x.2⟩
  map_add' x y := Subtype.ext (map_add (pushforwardPicR R f) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (pushforwardPicR R f) r x.1)

@[simp] theorem coe_pushforwardPic0R (R : Type*) [CommRing R] {Y X : SerreGraph}
    [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) (x : ↥(LinearMap.ker (degPicR R Y))) :
    (pushforwardPic0R R f x : PicR R X) = pushforwardPicR R f x.1 := by rfl

/-- Degree-zero Picard pushforward $f_* : \mathrm{Pic}^0(Y) \to \mathrm{Pic}^0(X)$. -/
def pushforwardPic0 {Y X : SerreGraph} [Finite Y.E] [Finite X.E] (f : BranchedCover Y X) :
    Pic0 Y →+ Pic0 X := (pushforwardPic0R ℤ f).toAddMonoidHom

@[simp] theorem coe_pushforwardPic0 {Y X : SerreGraph} [Finite Y.E] [Finite X.E]
    (f : BranchedCover Y X) (x : Pic0 Y) :
    (pushforwardPic0 f x : Pic X) = pushforwardPic f x.1 := by rfl

section PadicModuleOnPrimaryComponent

private lemma nsmul_eq_of_modEq {A : Type*} [AddCommGroup A] {a : A} {N m₁ m₂ : ℕ}
    (ha : N • a = 0) (hm : m₁ ≡ m₂ [MOD N]) : m₁ • a = m₂ • a := by
  wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
  · exact (this hm.symm (Nat.le_of_not_le hle)).symm
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  rw [(Nat.sub_eq_iff_eq_add hle).mp hq, add_smul, mul_comm N q, mul_smul, ha, smul_zero, zero_add]

private lemma modEq_toZModPow {p : ℕ} [hp : Fact p.Prime] (r : ℤ_[p]) {l m : ℕ} (hlm : l ≤ m) :
    (PadicInt.toZModPow m r).val ≡ (PadicInt.toZModPow l r).val [MOD p ^ l] := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.out.ne_zero⟩
  have hval : ((PadicInt.toZModPow m r).val : ZMod (p ^ l)) = PadicInt.toZModPow l r := by
    rw [← PadicInt.cast_toZModPow l m hlm r, ZMod.cast_eq_val]
  change (PadicInt.toZModPow m r).val % p ^ l = (PadicInt.toZModPow l r).val % p ^ l
  rw [← ZMod.val_natCast, hval, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private lemma padicChooseSmul_eq_of_pow_nsmul_eq_zero (p : ℕ) [Fact p.Prime]
    {A : Type*} [AddCommGroup A] (r : ℤ_[p]) {x : AddCommGroup.primaryComponent A p} {k : ℕ}
    (hk : (p ^ k) • x = 0) :
    (PadicInt.toZModPow (AddCommGroup.mem_primaryComponent.mp x.2).choose r).val • x =
      (PadicInt.toZModPow k r).val • x :=
  (nsmul_eq_of_modEq (Subtype.ext (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec)
    (modEq_toZModPow r (Nat.le_add_right _ k)).symm).trans
    (nsmul_eq_of_modEq hk (modEq_toZModPow r (Nat.le_add_left k _)))

/-- Canonical $\mathbb{Z}_p$-module structure on the $p$-primary component
`AddCommGroup.primaryComponent A p`. -/
scoped instance instModulePadicIntPrimaryComponent (p : ℕ) [hp : Fact p.Prime] (A : Type*)
    [AddCommGroup A] : Module ℤ_[p] (AddCommGroup.primaryComponent A p) where
  smul r x :=
    (PadicInt.toZModPow (AddCommGroup.mem_primaryComponent.mp x.2).choose r).val • x
  one_smul x := by
    let k := (AddCommGroup.mem_primaryComponent.mp x.2).choose + 1
    have hk0 : (p ^ (AddCommGroup.mem_primaryComponent.mp x.2).choose) • x = 0 :=
      Subtype.ext (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec
    have hk : (p ^ k) • x = 0 := by rw [pow_succ, mul_comm, mul_smul, hk0, smul_zero]
    have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)⟩
    change (PadicInt.toZModPow _ (1 : ℤ_[p])).val • x = x
    rw [padicChooseSmul_eq_of_pow_nsmul_eq_zero p 1 hk, map_one, ZMod.val_one, one_smul]
  mul_smul r s x := by
    let k := (AddCommGroup.mem_primaryComponent.mp x.2).choose
    have hk : (p ^ k) • x = 0 :=
      Subtype.ext (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec
    have hsx : (p ^ k) • ((PadicInt.toZModPow k s).val • x) = 0 := by
      rw [← mul_smul, mul_comm (p ^ k), mul_smul, hk, smul_zero]
    change (PadicInt.toZModPow _ (r * s)).val • x = (PadicInt.toZModPow _ r).val •
      ((PadicInt.toZModPow _ s).val • x)
    rw [padicChooseSmul_eq_of_pow_nsmul_eq_zero p s hk,
      padicChooseSmul_eq_of_pow_nsmul_eq_zero p (r * s) hk,
      padicChooseSmul_eq_of_pow_nsmul_eq_zero p r hsx, ← mul_smul]
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    refine nsmul_eq_of_modEq hk ?_
    change (PadicInt.toZModPow k (r * s)).val % p ^ k = (_ * _) % p ^ k
    rw [map_mul, ZMod.val_mul, Nat.mod_mod]
  smul_zero r := by
    change (PadicInt.toZModPow _ r).val • (0 : AddCommGroup.primaryComponent A p) = 0
    rw [padicChooseSmul_eq_of_pow_nsmul_eq_zero p r (k := 0) (by simp), smul_zero]
  smul_add r x y := by
    let kx := (AddCommGroup.mem_primaryComponent.mp x.2).choose
    let ky := (AddCommGroup.mem_primaryComponent.mp y.2).choose
    have hkx0 : (p ^ kx) • x = 0 :=
      Subtype.ext (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec
    have hky0 : (p ^ ky) • y = 0 :=
      Subtype.ext (AddCommGroup.mem_primaryComponent.mp y.2).choose_spec
    have hkx : (p ^ (kx + ky)) • x = 0 := by
      rw [pow_add, mul_comm, mul_smul, hkx0, smul_zero]
    have hky : (p ^ (kx + ky)) • y = 0 := by
      rw [pow_add, mul_smul, hky0, smul_zero]
    change (PadicInt.toZModPow _ r).val • (x + y) =
      (PadicInt.toZModPow _ r).val • x + (PadicInt.toZModPow _ r).val • y
    rw [padicChooseSmul_eq_of_pow_nsmul_eq_zero p r (by rw [smul_add, hkx, hky, add_zero]),
      padicChooseSmul_eq_of_pow_nsmul_eq_zero p r hkx,
      padicChooseSmul_eq_of_pow_nsmul_eq_zero p r hky, smul_add]
  add_smul r s x := by
    let k := (AddCommGroup.mem_primaryComponent.mp x.2).choose
    have hk : (p ^ k) • x = 0 :=
      Subtype.ext (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec
    change (PadicInt.toZModPow _ (r + s)).val • x =
      (PadicInt.toZModPow _ r).val • x + (PadicInt.toZModPow _ s).val • x
    rw [padicChooseSmul_eq_of_pow_nsmul_eq_zero p (r + s) hk,
      padicChooseSmul_eq_of_pow_nsmul_eq_zero p r hk,
      padicChooseSmul_eq_of_pow_nsmul_eq_zero p s hk, ← add_smul]
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
    refine nsmul_eq_of_modEq hk ?_
    change (PadicInt.toZModPow k (r + s)).val % p ^ k = (_ + _) % p ^ k
    rw [map_add, ZMod.val_add, Nat.mod_mod]
  zero_smul x := by
    have hk : (p ^ (AddCommGroup.mem_primaryComponent.mp x.2).choose) • x = 0 :=
      Subtype.ext (AddCommGroup.mem_primaryComponent.mp x.2).choose_spec
    change (PadicInt.toZModPow _ (0 : ℤ_[p])).val • x = 0
    rw [padicChooseSmul_eq_of_pow_nsmul_eq_zero p 0 hk, map_zero, ZMod.val_zero, zero_smul]

/-- Explicit reduction for $\mathbb{Z}_p$-multiplication on `AddCommGroup.primaryComponent A p`
modulo $p^k$. -/
theorem padicInt_smul_primaryComponent_eq (p : ℕ) [Fact p.Prime] {A : Type*} [AddCommGroup A]
    (r : ℤ_[p]) {x : AddCommGroup.primaryComponent A p} {k : ℕ} (hk : (p ^ k) • x = 0) :
    r • x = (PadicInt.toZModPow k r).val • x :=
  padicChooseSmul_eq_of_pow_nsmul_eq_zero p r hk

/-- Every additive homomorphism $\varphi : A \to B$ restricts to a $\mathbb{Z}_p$-linear map on
`AddCommGroup.primaryComponent _ p`. -/
def primaryComponentLinearMap (p : ℕ) [Fact p.Prime] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (φ : A →+ B) :
    AddCommGroup.primaryComponent A p →ₗ[ℤ_[p]] AddCommGroup.primaryComponent B p where
  toFun x := ⟨φ x.1, by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
  map_add' x y := Subtype.ext (map_add φ x.1 y.1)
  map_smul' r x := by
    obtain ⟨k, hkx⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    have hk : (p ^ k) • x = 0 := Subtype.ext hkx
    rw [RingHom.id_apply, padicInt_smul_primaryComponent_eq p r hk]
    have hkφ : (p ^ k) • (⟨φ x.1, AddCommGroup.mem_primaryComponent.mpr
        ⟨k, by rw [← map_nsmul, hkx, map_zero]⟩⟩ :
        AddCommGroup.primaryComponent B p) = 0 :=
      Subtype.ext (by change (p ^ k) • φ x.1 = 0; rw [← map_nsmul, hkx, map_zero])
    rw [padicInt_smul_primaryComponent_eq p r hkφ]
    exact Subtype.ext (map_nsmul φ _ x.1)

@[simp] theorem coe_primaryComponentLinearMap (p : ℕ) [Fact p.Prime] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (x : AddCommGroup.primaryComponent A p) :
    (primaryComponentLinearMap p φ x : B) = φ x.1 := by rfl

end PadicModuleOnPrimaryComponent

section LevelPicardIdentification

private def intToPadicChain0 (p : ℕ) [Fact p.Prime] (Y : SerreGraph) :
    Chain0 ℤ Y →+ Chain0 ℤ_[p] Y := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℤ_[p])

@[simp] private lemma intToPadicChain0_single (p : ℕ) [Fact p.Prime] (Y : SerreGraph)
    (w : Y.V) (a : ℤ) :
    intToPadicChain0 p Y (Finsupp.single w a) = Finsupp.single w (a : ℤ_[p]) := by
  simp [intToPadicChain0]

@[simp] private lemma intToPadicChain0_apply (p : ℕ) [Fact p.Prime] (Y : SerreGraph)
    (c : Chain0 ℤ Y) (w : Y.V) : intToPadicChain0 p Y c w = (c w : ℤ_[p]) := by
  simp [intToPadicChain0]

private lemma intToPadicChain0_laplacianOp (p : ℕ) [Fact p.Prime] (Y : SerreGraph)
    [Finite Y.E] (c : Chain0 ℤ Y) :
    intToPadicChain0 p Y (laplacianOp ℤ Y c) = laplacianOp ℤ_[p] Y (intToPadicChain0 p Y c) := by
  classical
  let _ := Fintype.ofFinite Y.E
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp [map_add, h1, h2]
  | single w a =>
    rw [show Finsupp.single w a = a • Finsupp.single w (1 : ℤ) by simp,
      show intToPadicChain0 p Y (a • Finsupp.single w (1 : ℤ)) =
        (a : ℤ_[p]) • Finsupp.single w (1 : ℤ_[p]) by simp,
      map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[p], map_smul]; congr 1
    rw [laplacianOp_apply, laplacianOp_apply, map_sub, valencyOp_single, valencyOp_single,
      adjOp_single_outgoingDarts, adjOp_single_outgoingDarts, map_zsmul,
      ← Int.cast_smul_eq_zsmul ℤ_[p], intToPadicChain0_single, map_sum]; simp

private def intToPadicPic (p : ℕ) [Fact p.Prime] (Y : SerreGraph) [Finite Y.E] :
    Pic Y →+ PicR ℤ_[p] Y :=
  QuotientAddGroup.lift (PrincipalDivisors ℤ Y).toAddSubgroup
    ((Submodule.mkQ (PrincipalDivisors ℤ_[p] Y)).toAddMonoidHom.comp (intToPadicChain0 p Y))
    fun c (hc : c ∈ PrincipalDivisors ℤ Y) ↦ by
      rw [principalDivisors_def] at hc; obtain ⟨b, rfl⟩ := hc
      change Submodule.Quotient.mk (intToPadicChain0 p Y (laplacianOp ℤ Y b)) = 0
      rw [intToPadicChain0_laplacianOp, Submodule.Quotient.mk_eq_zero, principalDivisors_def]
      exact ⟨intToPadicChain0 p Y b, rfl⟩

@[simp] private lemma intToPadicPic_mk (p : ℕ) [Fact p.Prime] (Y : SerreGraph) [Finite Y.E]
    (c : Chain0 ℤ Y) :
    intToPadicPic p Y (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (intToPadicChain0 p Y c) := rfl

private lemma degPicR_intToPadicPic (p : ℕ) [Fact p.Prime] (Y : SerreGraph) [Finite Y.E]
    (q : Pic Y) : degPicR ℤ_[p] Y (intToPadicPic p Y q) = (degPic Y q : ℤ_[p]) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ Y) q
  rw [intToPadicPic_mk, degPicR_mk, degPicR_mk]
  induction c using Finsupp.induction_linear <;> simp [*]

private lemma padic_smul_eq_nsmul_of_pow_nsmul_eq_zero {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] (r : ℤ_[p]) {y : M} {k : ℕ} (hk : (p ^ k) • y = 0) :
    r • y = (PadicInt.toZModPow k r).val • y := by
  set m : ℕ := (PadicInt.toZModPow k r).val
  have hker : r - (m : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow k (p := p)).symm ▸ hker)
  have hr : r = (m : ℤ_[p]) + b * ((p ^ k : ℕ) : ℤ_[p]) := by push_cast; linear_combination hb
  rw [hr, add_smul, Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_smul_eq_nsmul, hk, smul_zero,
    add_zero]

/-- Canonical $\mathbb{Z}_p$-linear map $\mathrm{Pic}^0(Y)[p^\infty] \to
\ker(\mathrm{deg}_{\mathbb{Z}_p} : \mathrm{Pic}_{\mathbb{Z}_p}(Y) \to \mathbb{Z}_p)$. -/
def pPrimaryPic0ToPic0Zp (p : ℕ) [Fact p.Prime] (Y : SerreGraph) [Finite Y.E] :
    AddCommGroup.primaryComponent (Pic0 Y) p →ₗ[ℤ_[p]] ↥(LinearMap.ker (degPicR ℤ_[p] Y)) where
  toFun x := ⟨intToPadicPic p Y x.1.1, by
    rw [LinearMap.mem_ker, degPicR_intToPadicPic, LinearMap.mem_ker.mp x.1.2, Int.cast_zero]⟩
  map_add' x y := Subtype.ext (map_add (intToPadicPic p Y) x.1.1 y.1.1)
  map_smul' r x := by
    obtain ⟨k, hk_val0⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    have hk : (p ^ k) • x = 0 := Subtype.ext hk_val0
    have hk_val : (p ^ k) • x.1.1 = 0 := congrArg Subtype.val hk_val0
    apply Subtype.ext; change intToPadicPic p Y (r • x).1.1 = r • intToPadicPic p Y x.1.1
    have hky : (p ^ k) • intToPadicPic p Y x.1.1 = 0 := by rw [← map_nsmul, hk_val, map_zero]
    rw [padicInt_smul_primaryComponent_eq p r hk, padic_smul_eq_nsmul_of_pow_nsmul_eq_zero r hky]
    exact map_nsmul (intToPadicPic p Y) _ x.1.1

@[simp] private lemma coe_pPrimaryPic0ToPic0Zp (p : ℕ) [Fact p.Prime] (Y : SerreGraph)
    [Finite Y.E] (x : AddCommGroup.primaryComponent (Pic0 Y) p) :
    (pPrimaryPic0ToPic0Zp p Y x : PicR ℤ_[p] Y) = intToPadicPic p Y x.1.1 := rfl

/-- Naturality of `pPrimaryPic0ToPic0Zp` under branched-cover pushforwards. -/
theorem pPrimaryPic0ToPic0Zp_pushforward (p : ℕ) [Fact p.Prime] {Y X : SerreGraph}
    [Finite Y.E] [Finite X.E] (f : BranchedCover Y X)
    (x : AddCommGroup.primaryComponent (Pic0 Y) p) :
    pushforwardPic0R ℤ_[p] f (pPrimaryPic0ToPic0Zp p Y x) =
      pPrimaryPic0ToPic0Zp p X (primaryComponentLinearMap p (pushforwardPic0 f) x) := by
  apply Subtype.ext
  rw [coe_pushforwardPic0R, coe_pPrimaryPic0ToPic0Zp, coe_pPrimaryPic0ToPic0Zp,
    coe_primaryComponentLinearMap, coe_pushforwardPic0]
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ Y) x.1.1
  change pushforwardPicR ℤ_[p] f (intToPadicPic p Y x.1.1) =
    intToPadicPic p X (pushforwardPic f x.1.1)
  rw [← hc, intToPadicPic_mk, pushforwardPicR_mk, pushforwardPicR_mk, intToPadicPic_mk]; congr 1
  clear hc; induction c using Finsupp.induction_linear <;> simp [*]

private lemma exists_eq_pow_mul_coprime (p : ℕ) [hp : Fact p.Prime] :
    ∀ {κ : ℕ}, 0 < κ → ∃ a m : ℕ, κ = p ^ a * m ∧ p.Coprime m := by
  intro κ hκ; induction κ using Nat.strongRecOn with
  | ind κ ih =>
    by_cases hdvd : p ∣ κ
    · obtain ⟨κ', rfl⟩ := hdvd; have hκ' : 0 < κ' := Nat.pos_of_mul_pos_left hκ
      obtain ⟨a, m, rfl, hcop⟩ := ih κ' (lt_mul_of_one_lt_left hκ' hp.out.one_lt) hκ'
      exact ⟨a + 1, m, by rw [pow_succ', mul_assoc], hcop⟩
    · exact ⟨0, κ, (one_mul κ).symm, hp.out.coprime_iff_not_dvd.mpr hdvd⟩

/-- Canonical $\mathbb{Z}_p$-linear isomorphism $\mathrm{Pic}^0(Y)[p^\infty] \simeq_{\mathbb{Z}_p}
\ker(\mathrm{deg}_{\mathbb{Z}_p} : \mathrm{Pic}_{\mathbb{Z}_p}(Y) \to \mathbb{Z}_p)$. -/
def pPrimaryPic0EquivPic0Zp (p : ℕ) [hp : Fact p.Prime] (Y : SerreGraph)
    [Finite Y.V] [Finite Y.E] (hY : Y.Connected) :
    AddCommGroup.primaryComponent (Pic0 Y) p ≃ₗ[ℤ_[p]] ↥(LinearMap.ker (degPicR ℤ_[p] Y)) :=
  LinearEquiv.ofBijective (pPrimaryPic0ToPic0Zp p Y) (by
    classical
    let _ := Fintype.ofFinite Y.V; let _ := Fintype.ofFinite Y.E
    obtain ⟨v₀⟩ := (Y.connected_iff.mp hY).1; obtain ⟨T₀⟩ := Y.exists_spanningTree hY
    have hκ_pos : 0 < spanningTreeCount Y := by
      rw [spanningTreeCount_def]; exact @Nat.card_pos Y.SpanningTree ⟨T₀⟩ _
    obtain ⟨a, m, hκ_eq, hcop⟩ := exists_eq_pow_mul_coprime p hκ_pos
    let S := {v : Y.V // v ≠ v₀}
    let A : Matrix S S ℤ := (laplacianMatrix Y ℤ).submatrix Subtype.val Subtype.val
    let Ap : Matrix S S ℤ_[p] := (laplacianMatrix Y ℤ_[p]).submatrix Subtype.val Subtype.val
    have hAp_eq : Ap = A.map (Int.castRingHom ℤ_[p]) := by
      ext u w; simp [Ap, A, ← map_laplacianMatrix Y (Int.castRingHom ℤ_[p])]
    have hdetA : A.det = (spanningTreeCount Y : ℤ) :=
      det_reducedLaplacian_eq_spanningTreeCount Y v₀
    have hdetAp : Ap.det = (spanningTreeCount Y : ℤ_[p]) := by
      rw [hAp_eq, ← (Int.castRingHom ℤ_[p]).mapMatrix_apply A,
        ← RingHom.map_det (Int.castRingHom ℤ_[p]) A, hdetA, eq_intCast, Int.cast_natCast]
    let NZ := LinearMap.range A.mulVecLin; let NP := LinearMap.range Ap.mulVecLin
    have hkill_Z : ∀ x : S → ℤ,
        spanningTreeCount Y • (Submodule.Quotient.mk x : (S → ℤ) ⧸ NZ) = 0 := fun x ↦ by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨A.adjugate *ᵥ x, funext fun u ↦ by
        simp [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdetA]⟩
    have hkill_Zp : ∀ q : (S → ℤ_[p]) ⧸ NP, ((p : ℤ_[p]) ^ a) • q = 0 := fun q ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective NP q
      obtain ⟨um, hum⟩ := PadicInt.isUnit_natCast_of_coprime (p := p) hcop
      have h1 : (spanningTreeCount Y : ℤ_[p]) •
          (Submodule.Quotient.mk y : (S → ℤ_[p]) ⧸ NP) = 0 := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨Ap.adjugate *ᵥ y, funext fun u ↦ by
          simp [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdetAp, Matrix.smul_mulVec]⟩
      rw [hκ_eq, Nat.cast_mul, Nat.cast_pow, mul_comm ((p : ℤ_[p]) ^ a), mul_smul, ← hum] at h1
      simpa [← mul_smul] using congrArg ((↑um⁻¹ : ℤ_[p]) • ·) h1
    let eZ := pic0REquivReducedCoker ℤ Y v₀; let eP := pic0REquivReducedCoker ℤ_[p] Y v₀
    have hcomm : ∀ x : AddCommGroup.primaryComponent (Pic0 Y) p, ∀ f : S → ℤ,
        eZ x.1 = Submodule.Quotient.mk f →
        eP (pPrimaryPic0ToPic0Zp p Y x) = Submodule.Quotient.mk (fun u ↦ (f u : ℤ_[p])) := by
      intro x f hf
      obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ Y) x.1.1
      have hxc : x.1 = ⟨Submodule.Quotient.mk c, hc.symm ▸ x.1.2⟩ := Subtype.ext hc.symm
      rw [hxc, pic0REquivReducedCoker_mk] at hf; obtain ⟨g, hg⟩ := (Submodule.Quotient.eq NZ).mp hf
      have hc_deg : degPic Y (Submodule.Quotient.mk c) = 0 := LinearMap.mem_ker.mp (hc ▸ x.1.2)
      have hpx : pPrimaryPic0ToPic0Zp p Y x =
          ⟨Submodule.Quotient.mk (intToPadicChain0 p Y c), by
            rw [LinearMap.mem_ker, degPicR_mk, ← degPicR_mk ℤ_[p] Y, ← intToPadicPic_mk,
              degPicR_intToPadicPic, hc_deg, Int.cast_zero]⟩ :=
        Subtype.ext (by rw [coe_pPrimaryPic0ToPic0Zp, ← hc]; rfl)
      rw [hpx, pic0REquivReducedCoker_mk]; symm; rw [Submodule.Quotient.eq NP]
      refine ⟨fun u ↦ -(g u : ℤ_[p]), funext fun u ↦ ?_⟩
      have hgu : ∑ x, A u x * g x = c u.1 - f u := congrFun hg u
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, hAp_eq,
        Matrix.map_apply, eq_intCast, intToPadicChain0_apply]
      have hcs : (∑ x, (A u x : ℤ_[p]) * -(g x : ℤ_[p])) = -(((∑ x, A u x * g x : ℤ) : ℤ_[p])) := by
        push_cast; simp only [mul_neg, Finset.sum_neg_distrib]
      rw [hcs, hgu]; push_cast; ring
    refine ⟨fun x₁ x₂ h12 ↦ ?_, fun y₀ ↦ ?_⟩
    · suffices x₁ - x₂ = 0 from sub_eq_zero.mp this
      set x := x₁ - x₂; obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.2
      obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective NZ (eZ x.1)
      have hP0 : (Submodule.Quotient.mk (fun u : S ↦ (f u : ℤ_[p])) : (S → ℤ_[p]) ⧸ NP) = 0 := by
        rw [← hcomm x f hf.symm, show pPrimaryPic0ToPic0Zp p Y x = 0 by rw [map_sub, h12, sub_self],
          eP.map_zero]
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero NP).mp hP0
      let nVec : S → ℤ := fun u ↦ ((PadicInt.toZModPow a (z u)).val : ℤ)
      have hdvd : ∀ u : S, ((p ^ a : ℕ) : ℤ) ∣ (f - A *ᵥ nVec) u := fun u ↦ by
        have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.out.ne_zero⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hzu_eq : ∑ x, (A u x : ℤ_[p]) * z x = (f u : ℤ_[p]) := by
          simpa [Matrix.mulVecLin_apply, hAp_eq, Matrix.mulVec, dotProduct] using congrFun hz u
        have heq_p : (((f - A *ᵥ nVec) u : ℤ) : ℤ_[p]) =
            ∑ w : S, (A u w : ℤ_[p]) * (z w - (nVec w : ℤ_[p])) := by
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib,
            Int.cast_sub, Int.cast_sum, Int.cast_mul]; rw [hzu_eq]
        have hmod : PadicInt.toZModPow a (((f - A *ᵥ nVec) u : ℤ) : ℤ_[p]) = 0 := by
          rw [heq_p, map_sum]; exact Finset.sum_eq_zero fun w _ ↦ by
            rw [map_mul, map_sub, show PadicInt.toZModPow a (nVec w : ℤ_[p]) =
              PadicInt.toZModPow a (z w) by simp [nVec], sub_self, mul_zero]
        simpa using hmod
      let rVec : S → ℤ := fun u ↦ (hdvd u).choose
      have hqf : Submodule.Quotient.mk f =
          (p ^ a) • (Submodule.Quotient.mk rVec : (S → ℤ) ⧸ NZ) := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq NZ]
        refine ⟨nVec, funext fun u ↦ ?_⟩
        have h1 := (hdvd u).choose_spec
        change f u - (A *ᵥ nVec) u = (p ^ a : ℤ) * rVec u at h1
        change (A *ᵥ nVec) u = f u - (p ^ a : ℕ) • rVec u; rw [nsmul_eq_mul, Nat.cast_pow]; linarith
      have hm_kill : m • eZ x.1 = 0 := by
        rw [← hf, hqf, ← mul_smul, mul_comm m (p ^ a), ← hκ_eq]; exact hkill_Z rVec
      have hk_kill : (p ^ k) • eZ x.1 = 0 := by rw [← map_nsmul, hk, eZ.map_zero]
      have hbez := Nat.gcd_eq_gcd_ab (p ^ k) m
      rw [(hcop.pow_left k).gcd_eq_one, Nat.cast_one] at hbez
      have heZ0 : eZ x.1 = 0 := by
        calc eZ x.1 = (1 : ℤ) • eZ x.1 := (one_smul ℤ _).symm
          _ = (((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) m +
                (m : ℤ) * Nat.gcdB (p ^ k) m) • eZ x.1 := by rw [← hbez]
          _ = Nat.gcdA (p ^ k) m • ((p ^ k) • eZ x.1) +
                Nat.gcdB (p ^ k) m • (m • eZ x.1) := by
              rw [add_smul, mul_comm ((p ^ k : ℕ) : ℤ), mul_smul, natCast_zsmul,
                mul_comm (m : ℤ), mul_smul, natCast_zsmul]
          _ = 0 := by rw [hk_kill, hm_kill, smul_zero, smul_zero, add_zero]
      exact Subtype.ext (eZ.injective (heZ0.trans eZ.map_zero.symm))
    · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective NP (eP y₀)
      let yInt : S → ℤ := fun u ↦ ((PadicInt.toZModPow a (y u)).val : ℤ)
      have hy_diff : ∀ u : S, ∃ w : ℤ_[p], y u - (yInt u : ℤ_[p]) = (p : ℤ_[p]) ^ a * w :=
        fun u ↦ Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow a (p := p)).symm ▸
          by rw [RingHom.mem_ker]; simp [yInt])
      have hy_mk : (Submodule.Quotient.mk (fun u : S ↦ (yInt u : ℤ_[p])) : (S → ℤ_[p]) ⧸ NP) =
          Submodule.Quotient.mk y := by
        symm; rw [Submodule.Quotient.eq NP, ← Submodule.Quotient.mk_eq_zero,
          show y - (fun u ↦ (yInt u : ℤ_[p])) = ((p : ℤ_[p]) ^ a) • fun u ↦ (hy_diff u).choose
            from funext fun u ↦ (hy_diff u).choose_spec, Submodule.Quotient.mk_smul]
        exact hkill_Zp (Submodule.Quotient.mk fun u ↦ (hy_diff u).choose)
      let uB : ℤ := Nat.gcdA (p ^ a) m; let vB : ℤ := Nat.gcdB (p ^ a) m
      have hbez : (1 : ℤ) = (p ^ a : ℤ) * uB + (m : ℤ) * vB := by
        simpa [(hcop.pow_left a).gcd_eq_one, uB, vB] using Nat.gcd_eq_gcd_ab (p ^ a) m
      let qZ : (S → ℤ) ⧸ NZ := (vB * (m : ℤ)) • Submodule.Quotient.mk yInt
      have hqZ_tors : (p ^ a) • qZ = 0 := by
        dsimp [qZ]; rw [← natCast_zsmul, ← mul_smul,
          show ((p ^ a : ℕ) : ℤ) * (vB * (m : ℤ)) = vB * (spanningTreeCount Y : ℤ) by
            rw [hκ_eq]; push_cast; ring,
          mul_smul, natCast_zsmul, hkill_Z yInt, smul_zero]
      let x : AddCommGroup.primaryComponent (Pic0 Y) p := ⟨eZ.symm qZ,
        AddCommGroup.mem_primaryComponent.mpr
          ⟨a, by rw [← map_nsmul, hqZ_tors, eZ.symm.map_zero]⟩⟩
      refine ⟨x, eP.injective ?_⟩
      rw [hcomm x ((vB * (m : ℤ)) • yInt) (eZ.apply_symm_apply qZ),
        show (fun u : S ↦ (((vB * (m : ℤ)) • yInt) u : ℤ_[p])) =
          (vB * (m : ℤ)) • fun u : S ↦ (yInt u : ℤ_[p]) from funext fun u ↦ by simp [zsmul_eq_mul],
        Submodule.Quotient.mk_smul, hy_mk, hy]
      have hkill_y₀ : ((p ^ a : ℕ) : ℤ) • eP y₀ = 0 := by
        rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]; exact hkill_Zp (eP y₀)
      calc (vB * (m : ℤ)) • eP y₀
        _ = (1 - uB * ((p ^ a : ℕ) : ℤ)) • eP y₀ := by
            rw [show vB * (m : ℤ) = 1 - uB * ((p ^ a : ℕ) : ℤ) by
              push_cast; linear_combination -hbez]
        _ = eP y₀ - uB • (((p ^ a : ℕ) : ℤ) • eP y₀) := by rw [sub_smul, one_smul, mul_smul]
        _ = eP y₀ := by rw [hkill_y₀, smul_zero, sub_zero])

@[simp] theorem pPrimaryPic0EquivPic0Zp_apply (p : ℕ) [Fact p.Prime] (Y : SerreGraph)
    [Finite Y.V] [Finite Y.E] (hY : Y.Connected)
    (x : AddCommGroup.primaryComponent (Pic0 Y) p) :
    pPrimaryPic0EquivPic0Zp p Y hY x = pPrimaryPic0ToPic0Zp p Y x := by rfl

end LevelPicardIdentification

/-! ### §3. Group Actions and Projective-Limit Iwasawa Module $\mathrm{Pic}^0_\Lambda$ -/

section GroupActionAndIwasawaModule

/-- Linear action of an automorphism group `G` on $C_0(Y; R)$ via $g \cdot w$. -/
def smulChain0R (R : Type*) [CommRing R] {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.V] (g : G) : Chain0 R Y →ₗ[R] Chain0 R Y := Finsupp.lmapDomain R R (g • ·)

@[simp] theorem smulChain0R_single (R : Type*) [CommRing R] {G : Type*} [Group G]
    {Y : SerreGraph} [MulAction G Y.V] (g : G) (w : Y.V) (a : R) :
    smulChain0R R g (Finsupp.single w a) = Finsupp.single (g • w) a := by simp [smulChain0R]

@[simp] theorem smulChain0R_apply (R : Type*) [CommRing R] {G : Type*} [Group G]
    {Y : SerreGraph} [MulAction G Y.V] (g : G) (c : Chain0 R Y) (w : Y.V) :
    smulChain0R R g c w = c (g⁻¹ • w) := by
  change Finsupp.mapDomain (MulAction.toPerm g) c w = c (g⁻¹ • w)
  rw [Finsupp.mapDomain_equiv_apply]; rfl

/-- Equivariance of `laplacianOp` with respect to `smulChain0R` on basis vertices. -/
theorem smulChain0R_laplacianOp_single (R : Type*) [CommRing R] {G : Type*} [Group G]
    {Y : SerreGraph} [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Finite Y.E]
    (g : G) (w : Y.V) :
    smulChain0R R g (laplacianOp R Y (Finsupp.single w 1)) =
      laplacianOp R Y (Finsupp.single (g • w) 1) := by
  classical
  let _ := Fintype.ofFinite Y.E
  rw [laplacianOp_apply, laplacianOp_apply, map_sub]; congr 1
  · rw [valencyOp_single, valencyOp_single, map_smul, smulChain0R_single, valency_smul]
  · rw [adjOp_single_outgoingDarts, adjOp_single_outgoingDarts, map_sum]
    refine Finset.sum_bij (fun e _ ↦ g • e)
      (fun e he ↦ (mem_outgoingDarts Y (g • w) (g • e)).mpr
        (by rw [serre_src_smul, (mem_outgoingDarts Y w e).mp he]))
      (fun _ _ _ _ h ↦ MulAction.injective g h)
      (fun e he ↦ ⟨g⁻¹ • e, (mem_outgoingDarts Y w (g⁻¹ • e)).mpr
        (by rw [serre_src_smul, (mem_outgoingDarts Y (g • w) e).mp he, inv_smul_smul]),
        smul_inv_smul g e⟩)
      fun e _ ↦ by rw [smulChain0R_single, serre_tgt_smul]

private lemma principalDivisors_le_comap_smulChain0R (R : Type*) [CommRing R] {G : Type*}
    [Group G] {Y : SerreGraph} [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y]
    [Finite Y.E] (g : G) :
    PrincipalDivisors R Y ≤ (PrincipalDivisors R Y).comap (smulChain0R R (Y := Y) g) := by
  rw [principalDivisors_def, ← Submodule.map_le_iff_le_comap]
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 =>
    rw [map_add, map_add]; exact (LinearMap.range (laplacianOp R Y)).add_mem h1 h2
  | single w a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
      smulChain0R_laplacianOp_single]
    exact (LinearMap.range (laplacianOp R Y)).smul_mem a ⟨Finsupp.single (g • w) 1, rfl⟩

/-- Induced `R`-linear action of `g : G` on $\mathrm{Pic}_R(Y)$. -/
def smulPicR (R : Type*) [CommRing R] {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Finite Y.E] (g : G) :
    PicR R Y →ₗ[R] PicR R Y :=
  Submodule.mapQ (PrincipalDivisors R Y) (PrincipalDivisors R Y) (smulChain0R R g)
    (principalDivisors_le_comap_smulChain0R R g)

@[simp] theorem smulPicR_mk (R : Type*) [CommRing R] {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Finite Y.E]
    (g : G) (c : Chain0 R Y) :
    smulPicR R g (Submodule.Quotient.mk c) = Submodule.Quotient.mk (smulChain0R R g c) :=
  Submodule.mapQ_apply _ _ _ c

@[simp] theorem degPicR_smulPicR (R : Type*) [CommRing R] {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [Finite Y.E]
    (g : G) (q : PicR R Y) : degPicR R Y (smulPicR R g q) = degPicR R Y q := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors R Y) q
  change degMapR R Y (smulChain0R R g c) = degMapR R Y c
  induction c using Finsupp.induction_linear <;> simp [*]

/-- Induced additive automorphism of $\mathrm{Pic}^0(Y)$ given by $g \in G$. -/
def smulPic0 {G : Type*} [Group G] {Y : SerreGraph} [MulAction G Y.V] [MulAction G Y.E]
    [IsSerreGraphAction G Y] [Finite Y.E] (g : G) : Pic0 Y →+ Pic0 Y where
  toFun x := ⟨smulPicR ℤ g x.1, by
    rw [LinearMap.mem_ker, degPicR_smulPicR]; exact LinearMap.mem_ker.mp x.2⟩
  map_zero' := Subtype.ext (map_zero (smulPicR ℤ g))
  map_add' x y := Subtype.ext (map_add (smulPicR ℤ g) x.1 y.1)

@[simp] theorem coe_smulPic0 {G : Type*} [Group G] {Y : SerreGraph} [MulAction G Y.V]
    [MulAction G Y.E] [IsSerreGraphAction G Y] [Finite Y.E] (g : G) (x : Pic0 Y) :
    (smulPic0 g x : Pic Y) = smulPicR ℤ g x.1 := by rfl

/-- The prime $p \in \mathbb{Z}_p$ lies in the maximal ideal of $\mathbb{Z}_p$. -/
theorem p_mem_maximalIdeal_padicInt (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
  mem_nonunits_iff.mpr (Irreducible.not_isUnit PadicInt.irreducible_p)

/-- Group action homomorphism $\Gamma_n \to \mathrm{End}_{\mathbb{Z}_p}(C_0(X_n; \mathbb{Z}_p))$. -/
def levelChain0Act {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X) (n : ℕ) :
    levelGroup p n →* (Chain0 ℤ_[p] (T.levelGraph n) →ₗ[ℤ_[p]] Chain0 ℤ_[p] (T.levelGraph n)) where
  toFun g := smulChain0R ℤ_[p] (Y := T.levelGraph n) g
  map_one' := Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp)
  map_mul' _ _ := Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp [mul_smul])

@[simp] theorem levelChain0Act_apply {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (n : ℕ) (g : levelGroup p n) (c : Chain0 ℤ_[p] (T.levelGraph n)) :
    levelChain0Act T n g c = smulChain0R ℤ_[p] g c := by rfl

/-- Group action homomorphism $\Gamma_n \to
\mathrm{End}_{\mathbb{Z}_p}(\mathrm{Pic}_{\mathbb{Z}_p}(X_n))$. -/
def levelPicZpAct {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) :
    levelGroup p n →* (PicR ℤ_[p] (T.levelGraph n) →ₗ[ℤ_[p]] PicR ℤ_[p] (T.levelGraph n)) where
  toFun g := smulPicR ℤ_[p] (Y := T.levelGraph n) g
  map_one' := LinearMap.ext fun q ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ_[p] _) q
    change Submodule.Quotient.mk (levelChain0Act T n 1 c) = _; rw [map_one]; rfl
  map_mul' g₁ g₂ := LinearMap.ext fun q ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ_[p] _) q
    change Submodule.Quotient.mk (levelChain0Act T n (g₁ * g₂) c) = _; rw [map_mul]; rfl

@[simp] theorem levelPicZpAct_apply {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) (g : levelGroup p n) (q : PicR ℤ_[p] (T.levelGraph n)) :
    levelPicZpAct T n g q = smulPicR ℤ_[p] g q := by rfl

/-- Group action homomorphism $\Gamma_n \to
\mathrm{End}_{\mathbb{Z}_p}(\mathrm{Pic}^0(X_n)[p^\infty])$. -/
def levelPPrimaryPic0Act {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) :
    levelGroup p n →* (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p →ₗ[ℤ_[p]]
      AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p) where
  toFun g := primaryComponentLinearMap p (smulPic0 (Y := T.levelGraph n) g)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext <| Subtype.ext <| by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ _) x.1.1
    change smulPicR ℤ 1 x.1.1 = x.1.1; rw [← hc, smulPicR_mk]; congr 1; clear hc
    induction c using Finsupp.induction_linear <;> simp [*]
  map_mul' g₁ g₂ := LinearMap.ext fun x ↦ Subtype.ext <| Subtype.ext <| by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ _) x.1.1
    change smulPicR ℤ (g₁ * g₂) x.1.1 = smulPicR ℤ g₁ (smulPicR ℤ g₂ x.1.1)
    rw [← hc, smulPicR_mk, smulPicR_mk, smulPicR_mk]; congr 1; clear hc
    induction c using Finsupp.induction_linear <;> simp [mul_smul, *]

@[simp] theorem levelPPrimaryPic0Act_apply {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) (g : levelGroup p n)
    (x : AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p) :
    levelPPrimaryPic0Act T n g x = primaryComponentLinearMap p (smulPic0 g) x := by rfl

/-- Algebra homomorphism $\mathbb{Z}_p\llbracket X \rrbracket \to
\mathrm{End}_{\mathbb{Z}_p}(C_0(X_n; \mathbb{Z}_p))$. -/
def levelChain0AlgHom {p : ℕ} [Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X) (n : ℕ) :
    ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] Module.End ℤ_[p] (Chain0 ℤ_[p] (T.levelGraph n)) :=
  (MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (Chain0 ℤ_[p] (T.levelGraph n)))
    (levelGroup p n) (levelChain0Act T n)).comp
    (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n)

/-- Algebra homomorphism $\mathbb{Z}_p\llbracket X \rrbracket \to
\mathrm{End}_{\mathbb{Z}_p}(\mathrm{Pic}_{\mathbb{Z}_p}(X_n))$. -/
def levelPicZpAlgHom {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) :
    ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] Module.End ℤ_[p] (PicR ℤ_[p] (T.levelGraph n)) :=
  (MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (PicR ℤ_[p] (T.levelGraph n)))
    (levelGroup p n) (levelPicZpAct T n)).comp
    (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n)

/-- Canonical $\mathbb{Z}_p\llbracket X \rrbracket$-module on $\mathrm{Pic}^0(X_n)[p^\infty]$. -/
scoped instance instModuleIwasawaLevelPic0 {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) :
    Module ℤ_[p]⟦X⟧ (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p) :=
  Module.compHom (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)
    ((MonoidAlgebra.lift ℤ_[p]
        (Module.End ℤ_[p] (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p))
        (levelGroup p n) (levelPPrimaryPic0Act T n)).toRingHom.comp
      (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n).toRingHom)

/-- Direct `AddCommGroup` instance on $\prod_{n \ge 0} \mathrm{Pic}^0(X_n)[p^\infty]$. -/
scoped instance instAddCommGroupLevelPic0Pi {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) :
    AddCommGroup (∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)) :=
  @Pi.addCommGroup ℕ
    (fun n ↦ ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p))
    fun n ↦
      AddSubgroup.toAddCommGroup (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)

/-- Direct `AddCommMonoid` instance on $\prod_{n \ge 0} \mathrm{Pic}^0(X_n)[p^\infty]$. -/
scoped instance instAddCommMonoidLevelPic0Pi {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) :
    AddCommMonoid (∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)) :=
  (instAddCommGroupLevelPic0Pi T).toAddCommMonoid

/-- Direct $\mathbb{Z}_p\llbracket X \rrbracket$-module on
$\prod_{n \ge 0} \mathrm{Pic}^0(X_n)[p^\infty]$. -/
scoped instance instModuleIwasawaLevelPic0Pi {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) :
    Module ℤ_[p]⟦X⟧ (∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)) :=
  @Pi.module ℕ (fun n ↦ ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p))
    ℤ_[p]⟦X⟧ _
    (fun n ↦
      (AddSubgroup.toAddCommGroup
        (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)).toAddCommMonoid)
    (fun n ↦ instModuleIwasawaLevelPic0 T n)

/-- Direct $\mathbb{Z}_p\llbracket X \rrbracket$-scalar action on
$\prod_{n \ge 0} \mathrm{Pic}^0(X_n)[p^\infty]$. -/
scoped instance instSMulIwasawaLevelPic0Pi {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) :
    SMul ℤ_[p]⟦X⟧ (∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)) :=
  (instModuleIwasawaLevelPic0Pi T).toSMul

/-- Explicit formula for `levelChain0AlgHom` via `levelCoordinate`. -/
theorem levelChain0AlgHom_apply {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) (n : ℕ) (F : ℤ_[p]⟦X⟧) (c : Chain0 ℤ_[p] (T.levelGraph n)) :
    levelChain0AlgHom T n F c =
      MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (Chain0 ℤ_[p] (T.levelGraph n)))
        (levelGroup p n) (levelChain0Act T n)
        (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F) c := by rfl

/-- Explicit formula for `levelPicZpAlgHom` via `levelCoordinate`. -/
theorem levelPicZpAlgHom_apply {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) (F : ℤ_[p]⟦X⟧) (q : PicR ℤ_[p] (T.levelGraph n)) :
    levelPicZpAlgHom T n F q =
      MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] (PicR ℤ_[p] (T.levelGraph n)))
        (levelGroup p n) (levelPicZpAct T n)
        (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F) q := by rfl

/-- Explicit formula for the $\mathbb{Z}_p\llbracket X \rrbracket$-action on
$\mathrm{Pic}^0(X_n)[p^\infty]$. -/
theorem iwasawa_smul_levelPic0_def {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) (F : ℤ_[p]⟦X⟧)
    (x : AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p) :
    F • x = MonoidAlgebra.lift ℤ_[p]
      (Module.End ℤ_[p] (AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p))
      (levelGroup p n) (levelPPrimaryPic0Act T n)
      (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F) x := by rfl

/-- Equivariance of `pPrimaryPic0ToPic0Zp` under $\mathbb{Z}_p\llbracket X \rrbracket$ at $n$. -/
theorem pPrimaryPic0ToPic0Zp_smul_level {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.E] (T : ZpVoltageTower p X) (n : ℕ) (F : ℤ_[p]⟦X⟧)
    (x : AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p) :
    (pPrimaryPic0ToPic0Zp p (T.levelGraph n) (F • x) : PicR ℤ_[p] (T.levelGraph n)) =
      levelPicZpAlgHom T n F (pPrimaryPic0ToPic0Zp p (T.levelGraph n) x).1 := by
  rw [iwasawa_smul_levelPic0_def, levelPicZpAlgHom_apply]
  generalize TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F = A
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, Submodule.coe_add,
      h1, h2]
  | single g r =>
    simp only [MonoidAlgebra.lift_single, LinearMap.smul_apply, map_smul, SetLike.val_smul,
      levelPPrimaryPic0Act_apply, levelPicZpAct_apply]
    congr 1; rw [coe_pPrimaryPic0ToPic0Zp, coe_pPrimaryPic0ToPic0Zp, coe_primaryComponentLinearMap,
      coe_smulPic0]
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ _) x.1.1
    change intToPadicPic p (T.levelGraph n) (smulPicR ℤ g x.1.1) =
      smulPicR ℤ_[p] g (intToPadicPic p (T.levelGraph n) x.1.1)
    rw [← hc, smulPicR_mk, intToPadicPic_mk, intToPadicPic_mk, smulPicR_mk]; congr 1
    clear hc; induction c using Finsupp.induction_linear <;> simp [*]

@[simp] theorem mk_levelChain0AlgHom {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) (F : ℤ_[p]⟦X⟧) (c : Chain0 ℤ_[p] (T.levelGraph n)) :
    (Submodule.Quotient.mk (levelChain0AlgHom T n F c) : PicR ℤ_[p] (T.levelGraph n)) =
      levelPicZpAlgHom T n F (Submodule.Quotient.mk c) := by
  rw [levelChain0AlgHom_apply, levelPicZpAlgHom_apply]
  generalize TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F = A
  induction A using MonoidAlgebra.induction_linear <;> simp [MonoidAlgebra.lift_single, *]

private lemma padicTower_t_eq_transitionGroupHom (p : ℕ) [hp : Fact p.Prime] {n m : ℕ}
    (hnm : n ≤ m) :
    (TauCeti.FiniteQuotientTower.padicTower p).t hnm = transitionGroupHom p hnm := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  refine MonoidHom.ext fun x ↦ ?_
  rw [← ofAdd_toAdd x]; set z : ZMod (p ^ m) := Multiplicative.toAdd x
  rw [← ZMod.natCast_zmod_val z]
  have h1 := TauCeti.Iwasawa.levelTransition_single_ofAdd_natCast (p := p) (O := ℤ) hnm z.val 1
  rw [TauCeti.Iwasawa.levelTransition_single] at h1
  rw [MonoidAlgebra.single_left_injective (one_ne_zero' ℤ) h1, transitionGroupHom_ofAdd]
  congr 1; exact (map_natCast _ z.val).symm

/-- Identification of `(FiniteQuotientTower.padicTower p).t hnm` with `transitionGroupHom p hnm`. -/
theorem levelTransition_apply_eq_mapDomain_transitionGroupHom (p : ℕ) [Fact p.Prime]
    {n m : ℕ} (hnm : n ≤ m) (A : MonoidAlgebra ℤ_[p] (levelGroup p m)) :
    TauCeti.Iwasawa.levelTransition p ℤ_[p] hnm A =
      MonoidAlgebra.mapDomain (transitionGroupHom p hnm) A := by
  rw [TauCeti.Iwasawa.levelTransition_apply, padicTower_t_eq_transitionGroupHom]

/-- Compatibility of `MonoidAlgebra`-actions with `levelCoordinate` across $n \le m$. -/
theorem eqv_transition_monoidAlgebraAct {p : ℕ} [Fact p.Prime] {M_m M_n : Type*}
    [AddCommGroup M_m] [Module ℤ_[p] M_m] [AddCommGroup M_n] [Module ℤ_[p] M_n] {n m : ℕ}
    (hnm : n ≤ m) (act_m : levelGroup p m →* (M_m →ₗ[ℤ_[p]] M_m))
    (act_n : levelGroup p n →* (M_n →ₗ[ℤ_[p]] M_n)) (Φ : M_m →ₗ[ℤ_[p]] M_n)
    (heqv : ∀ (g : levelGroup p m) (x : M_m),
      Φ (act_m g x) = act_n (transitionGroupHom p hnm g) (Φ x))
    (F : ℤ_[p]⟦X⟧) (x : M_m) :
    Φ (MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] M_m) (levelGroup p m) act_m
        (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) m F) x) =
      MonoidAlgebra.lift ℤ_[p] (Module.End ℤ_[p] M_n) (levelGroup p n) act_n
        (TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) n F) (Φ x) := by
  rw [← TauCeti.Iwasawa.levelTransition_levelCoordinate (p_mem_maximalIdeal_padicInt p) hnm F]
  generalize TauCeti.Iwasawa.levelCoordinate (p_mem_maximalIdeal_padicInt p) m F = A
  induction A using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply]; rw [h1, h2]
  | single g r =>
    rw [TauCeti.Iwasawa.levelTransition_single, padicTower_t_eq_transitionGroupHom,
      MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, heqv]

/-- Transition pushforwards $C_0(X_m; \mathbb{Z}_p) \to C_0(X_n; \mathbb{Z}_p)$ commute with
`levelChain0AlgHom`. -/
theorem pushforward_levelChain0AlgHom {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    (T : ZpVoltageTower p X) {n m : ℕ} (hnm : n ≤ m) (F : ℤ_[p]⟦X⟧)
    (c : Chain0 ℤ_[p] (T.levelGraph m)) :
    pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm) (levelChain0AlgHom T m F c) =
      levelChain0AlgHom T n F (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm) c) := by
  refine eqv_transition_monoidAlgebraAct hnm (levelChain0Act T m) (levelChain0Act T n)
    (pushforwardChain0R ℤ_[p] (T.levelTransitionCover hnm)) (fun g y ↦ ?_) F c
  simp only [levelChain0Act_apply]
  induction y using Finsupp.induction_linear <;> simp [T.levelTransitionCover_mapV_smul hnm g, *]

/-- Transition pushforwards $\mathrm{Pic}_{\mathbb{Z}_p}(X_m) \to \mathrm{Pic}_{\mathbb{Z}_p}(X_n)$
commute with `levelPicZpAlgHom`. -/
theorem pushforward_levelPicZpAlgHom {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) {n m : ℕ} (hnm : n ≤ m) (F : ℤ_[p]⟦X⟧)
    (q : PicR ℤ_[p] (T.levelGraph m)) :
    pushforwardPicR ℤ_[p] (T.levelTransitionCover hnm) (levelPicZpAlgHom T m F q) =
      levelPicZpAlgHom T n F (pushforwardPicR ℤ_[p] (T.levelTransitionCover hnm) q) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ_[p] _) q
  rw [← mk_levelChain0AlgHom, pushforwardPicR_mk, pushforwardPicR_mk,
    pushforward_levelChain0AlgHom, mk_levelChain0AlgHom]

/-- Transition maps $\mathrm{Pic}^0(X_m)[p^\infty] \to \mathrm{Pic}^0(X_n)[p^\infty]$ commute
with $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem pushforward_pPrimaryPic0_smul {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) {n m : ℕ} (hnm : n ≤ m) (F : ℤ_[p]⟦X⟧)
    (x : AddCommGroup.primaryComponent (Pic0 (T.levelGraph m)) p) :
    primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm)) (F • x) =
      F • primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm)) x := by
  refine eqv_transition_monoidAlgebraAct hnm (levelPPrimaryPic0Act T m)
    (levelPPrimaryPic0Act T n)
    (primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm)))
    (fun g y ↦ ?_) F x
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (PrincipalDivisors ℤ _) y.1.1
  change pushforwardPic (T.levelTransitionCover hnm) (smulPicR ℤ g y.1.1) =
    smulPicR ℤ (transitionGroupHom p hnm g) (pushforwardPic (T.levelTransitionCover hnm) y.1.1)
  rw [← hc, smulPicR_mk, pushforwardPicR_mk, pushforwardPicR_mk, smulPicR_mk]; congr 1; clear hc
  induction c using Finsupp.induction_linear <;> simp [T.levelTransitionCover_mapV_smul hnm g, *]

/-- Submodule of compatible sequences inside $\prod_{n \ge 0} \mathrm{Pic}^0(X_n)[p^\infty]$. -/
def Pic0LambdaSubmodule {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) :
    Submodule ℤ_[p]⟦X⟧
      (∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)) where
  carrier := {x | ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
    primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm)) (x m) = x n}
  zero_mem' _ _ hnm :=
    (primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm))).map_zero
  add_mem' {x y} hx hy n m hnm :=
    ((primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm))).map_add (x m)
      (y m)).trans (by rw [hx hnm, hy hnm]; rfl)
  smul_mem' F x hx n m hnm := by
    change primaryComponentLinearMap p
      (pushforwardPic0 (T.levelTransitionCover hnm)) (F • x m) = F • x n
    rw [pushforward_pPrimaryPic0_smul T hnm F (x m), hx hnm]

/-- Membership characterization for `Pic0LambdaSubmodule T`. -/
theorem mem_Pic0LambdaSubmodule {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X)
    (x : ∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)) :
    x ∈ Pic0LambdaSubmodule T ↔ ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
      primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm)) (x m) = x n :=
  Iff.rfl

/-- **Definition 6.14** (`Pic0Lambda`): $\mathrm{Pic}^0_\Lambda = \varprojlim_n
\mathrm{Pic}^0(X_n)[p^\infty]$. -/
@[ext]
structure Pic0Lambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) where
  /-- Level-$n$ torsion class in $\mathrm{Pic}^0(X_n)[p^\infty]$. -/
  val : ∀ n : ℕ, ↥(AddCommGroup.primaryComponent (Pic0 (T.levelGraph n)) p)
  /-- Compatibility under transition pushforwards for $n \le m$. -/
  compat : ∀ ⦃n m : ℕ⦄ (hnm : n ≤ m),
    primaryComponentLinearMap p (pushforwardPic0 (T.levelTransitionCover hnm)) (val m) =
      val n

/-- Additive commutative group structure on `Pic0Lambda T`. -/
scoped instance instAddCommGroupPic0Lambda {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) : AddCommGroup (Pic0Lambda T) :=
  @Function.Injective.addCommGroup _ _
    ⟨fun x y ↦ ⟨fun n ↦ x.val n + y.val n, fun _ _ h ↦ by rw [map_add, x.compat h, y.compat h]⟩⟩
    ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ map_zero _⟩⟩
    ⟨fun k x ↦ ⟨fun n ↦ k • x.val n, fun _ _ h ↦ by rw [map_nsmul, x.compat h]⟩⟩
    ⟨fun x ↦ ⟨fun n ↦ -x.val n, fun _ _ h ↦ by rw [map_neg, x.compat h]⟩⟩
    ⟨fun x y ↦ ⟨fun n ↦ x.val n - y.val n, fun _ _ h ↦ by rw [map_sub, x.compat h, y.compat h]⟩⟩
    ⟨fun k x ↦ ⟨fun n ↦ k • x.val n, fun _ _ h ↦ by rw [map_zsmul, x.compat h]⟩⟩
    (instAddCommGroupLevelPic0Pi T)
    Pic0Lambda.val (fun _ _ ↦ Pic0Lambda.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Iwasawa algebra `ℤ_p⟦X⟧`-module structure on `Pic0Lambda T`. -/
scoped instance instModuleIwasawaPic0Lambda {p : ℕ} [Fact p.Prime] {X : SerreGraph}
    [Finite X.E] (T : ZpVoltageTower p X) : Module ℤ_[p]⟦X⟧ (Pic0Lambda T) where
  smul F x := ⟨fun n ↦ F • x.val n, fun _ _ hnm ↦ by
    rw [pushforward_pPrimaryPic0_smul, x.compat hnm]⟩
  one_smul x := Pic0Lambda.ext (funext fun n ↦ one_smul ℤ_[p]⟦X⟧ (x.val n))
  mul_smul F G x := Pic0Lambda.ext (funext fun n ↦ mul_smul F G (x.val n))
  smul_zero F := Pic0Lambda.ext (funext fun n ↦ smul_zero F)
  smul_add F x y := Pic0Lambda.ext (funext fun n ↦ smul_add F (x.val n) (y.val n))
  add_smul F G x := Pic0Lambda.ext (funext fun n ↦ add_smul F G (x.val n))
  zero_smul x := Pic0Lambda.ext (funext fun n ↦ zero_smul ℤ_[p]⟦X⟧ (x.val n))

@[simp] theorem Pic0Lambda.zero_val {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (n : ℕ) : (0 : Pic0Lambda T).val n = 0 := rfl

@[simp] theorem Pic0Lambda.add_val {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (x y : Pic0Lambda T) (n : ℕ) :
    (x + y).val n = x.val n + y.val n := rfl

@[simp] theorem Pic0Lambda.sub_val {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (x y : Pic0Lambda T) (n : ℕ) :
    (x - y).val n = x.val n - y.val n := rfl

@[simp] theorem Pic0Lambda.smul_val {p : ℕ} [Fact p.Prime] {X : SerreGraph} [Finite X.E]
    (T : ZpVoltageTower p X) (F : ℤ_[p]⟦X⟧) (x : Pic0Lambda T) (n : ℕ) :
    (F • x).val n = F • x.val n := rfl

end GroupActionAndIwasawaModule

end
end Papers.arxiv_2508_07373
