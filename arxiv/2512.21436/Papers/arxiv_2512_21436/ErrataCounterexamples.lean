module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.TorusAncillaDuality
public import Papers.arxiv_2512_21436.TorusDefectMotion
public import Papers.arxiv_2512_21436.CylinderDuality
public import Papers.arxiv_2512_21436.CylinderDefectSteps
public import Papers.arxiv_2512_21436.CylinderPartialGauging
public import Papers.arxiv_2512_21436.FractonNoGoAndFusion

/-!
# Explicit Counterexamples for Paper Errata on Canonical Carriers

Formalizes concrete counterexamples on canonical Hilbert spaces (`extSpace`, `cylSpace`,
`partGaugedSpace`, `cylPgSpace`) witnessing every mathematical discrepancy in `arXiv:2512.21436v1`
alongside the repaired identities across End Matter and Supplemental Material Secs. I–III.D.
-/

public section
namespace Papers.arxiv_2512_21436
open QuantumInformation

section SharedHelpers
private lemma sum_ext_apply_ofLp {n : ℕ} {α : Type*} (s : Finset α)
    (F : α → QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    ((∑ a ∈ s, F a) ψ).ofLp x = ∑ a ∈ s, (F a ψ).ofLp x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, LinearMap.add_apply, PiLp.add_apply, Finset.sum_insert ha, ih]

private lemma noncommProd_ancZ_ket {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {α : Type*}
    (s : Finset α) (f : α → BoundarySite Lx Ly) (hc : (↑s : Set α).Pairwise
      (Function.onFun Commute fun a ↦ ancZ (f a))) (x : ExtQubit Lx Ly → Bool) :
    (s.noncommProd (fun a ↦ ancZ (f a)) hc) (ket x) =
      (∏ a ∈ s, (bitSpin (x (ancIdx (f a))) : ℂ)) • ket x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ hc ha, mul_apply_eq_comp, ih (hc.mono
        (Finset.coe_subset.mpr (Finset.subset_insert a s))), map_smul, ancZ_def, pauliZOp_ket,
        smul_smul, Finset.prod_insert ha, mul_comm (bitSpin _ : ℂ)]

private lemma noncommProd_extX_projPlus_ne {S₁ S₂ : Finset (TorusSite 3 3)}
    (q : TorusSite 3 3) (hq : q ∈ S₁ ↔ q ∉ S₂) :
    S₁.noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _) * projPlus 3 3 ≠
      S₂.noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _) * projPlus 3 3 := by
  classical
  have hpp : projPlus 3 3 (ket (fun _ ↦ false)) = ket (fun _ ↦ false) := by
    ext x; rw [projPlus_apply]; split_ifs with h; · rfl
    symm; rw [ket_apply, ite_eq_right_iff]; exact fun hx ↦ absurd (fun _ ↦ by simp [hx]) h
  have heq (T : Finset (TorusSite 3 3)) : T.noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _) =
      pauliXProd (T.image physIdx) := ((Finset.noncommProd_congr rfl (fun r _ ↦ extX_def r)
    _).trans (noncommProd_image T physIdx (physIdx_injective 3 3) pauliXOp _).symm).trans
      (pauliXProd_eq_noncommProd _).symm
  intro h; have hk := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ T (ket (fun _ ↦ false))) h
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hpp, heq S₁, heq S₂, pauliXProd_ket,
    pauliXProd_ket] at hk
  have hb := congr_fun (ket_injective hk) (physIdx q)
  simp only [flipSet_apply, Finset.mem_image, physIdx_inj, exists_eq_right] at hb
  by_cases h1 : q ∈ S₁ <;> simp_all

private lemma pauliZProd_image_pair {α : Type*} [DecidableEq α] {n : ℕ} (f : α → Fin n)
    (hf : ∀ x y, f x = f y ↔ x = y) {a b : α} (hab : a ≠ b) :
    pauliZProd (Finset.image f ({a, b} : Finset α)) = pauliZOp (f a) * pauliZOp (f b) := by
  rw [Finset.image_insert, Finset.image_singleton,
    pauliZProd_insert_of_notMem _ _ (by simp [hf, hab]), pauliZProd_singleton]
end SharedHelpers

section Erratum1_BareBMapAndAutomorphism
/-- Canonical duality intertwiner $\mathcal{D} = \mathcal{U}_{\mathrm{EM}} \widehat P_+$
on `extSpace 3 3` (`eqn:bare_B_map`, L1244–1246). -/
noncomputable def D3 : extSpace 3 3 →ₗ[ℂ] extSpace 3 3 :=
  (uTorusEM (Lx := 3) (Ly := 3) : extSpace 3 3 →ₗ[ℂ] extSpace 3 3) * projPlus 3 3
lemma D3_def : D3 = (uTorusEM (Lx := 3) (Ly := 3) : _) * projPlus 3 3 := by rfl

private lemma star_D3_mul_D3 (A : extSpace 3 3 →ₗ[ℂ] extSpace 3 3) : star D3 * A * D3 = projPlus
    3 3 * Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus A * projPlus 3 3 := by
  have hs : star (uTorusEM (Lx := 3) (Ly := 3) : extSpace 3 3 →ₗ[ℂ] extSpace 3 3) =
      (uTorus (Lx := 3) (Ly := 3) : _) := by rw [← Unitary.coe_star, uTorusEM_def, star_star]
  rw [D3_def, star_mul, isStarProjection_projPlus.isSelfAdjoint.star_eq, hs,
    Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, ← uTorusEM_def]; simp only [mul_assoc]

private lemma D3_conj_noncommProd {S : Finset (TorusSite 3 3)} {q : TorusSite 3 3}
    (hm : Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus (extBarePlaquette q) =
      S.noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _)) : star D3 * extBarePlaquette q * D3 =
    S.noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _) * projPlus 3 3 := by
  have hc := (Finset.noncommProd_commute S extX (fun _ _ _ _ _ ↦ extX_comm _ _) (projPlus 3 3)
    fun p _ ↦ by rw [← physLift_physX]; exact projPlus_comm_physLift (physX p)).eq
  rw [star_D3_mul_D3, hm, hc, mul_assoc, (isStarProjection_iff'.mp isStarProjection_projPlus).1]

private lemma extBP_map3_parts :
    (∀ j : ZMod 3, j ≠ 0 → Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus
      (extBarePlaquette (0, j)) = (Finset.univ.erase (0 : ZMod 3)).noncommProd
      (fun i ↦ extX (i, j)) (fun _ _ _ _ _ ↦ extX_comm _ _)) ∧
    Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus (extBarePlaquette (0, 0)) =
      (Finset.univ.filter (fun q : TorusSite 3 3 ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd extX
        (fun _ _ _ _ _ ↦ extX_comm _ _) :=
  have h := map_extBarePlaquette_boundary_of_extAut (Lx := 3) (Ly := 3) (by omega) (by omega)
    (Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus).toAlgEquiv.toAlgHom
    (conjStarAlgAut_uTorus_extPlaquette le_rfl le_rfl)
  ⟨h.1, h.2.2.1⟩

/-- Repaired bulk case of `eqn:bare_B_map` (L1244) at `(1, 1) ∉ torusL0`. -/
theorem bare_B_map_bulk_11 :
    star D3 * extBarePlaquette (1, 1) * D3 = extX (1, 1) * projPlus 3 3 := by
  rw [star_D3_mul_D3, ← extPlaquette_of_notMem (by simp), conjStarAlgAut_uTorus_extPlaquette
    (Lx := 3) (Ly := 3) le_rfl le_rfl (1, 1), ← physLift_physX, projPlus_comm_physLift,
    mul_assoc, (isStarProjection_iff'.mp isStarProjection_projPlus).1]

/-- Counterexample to `eqn:bare_B_map` (L1244) at `(0, 1) ∈ torusL0` on `extSpace 3 3`. -/
theorem counterexample_bare_B_map_boundary :
    star D3 * extBarePlaquette (0, 1) * D3 ≠ extX (0, 1) * projPlus 3 3 := by
  have hm := extBP_map3_parts.1 1 (by decide)
  rw [← noncommProd_image _ (fun i : ZMod 3 ↦ (i, (1 : ZMod 3))) (fun _ _ h ↦
    (Prod.ext_iff.mp h).1) extX (fun _ _ _ _ _ ↦ extX_comm _ _)] at hm
  rw [D3_conj_noncommProd hm, show extX (Lx := 3) (Ly := 3) (0, 1) = ({((0 : ZMod 3),
    (1 : ZMod 3))} : Finset _).noncommProd extX (fun _ _ _ _ _ ↦ extX_comm _ _) by simp]
  exact noncommProd_extX_projPlus_ne (0, 1) (by simp)

/-- Sharp repaired corner image of `eqn:bare_B_map` (L1246) at `(0, 0)` on `extSpace 3 3`. -/
theorem bare_B_map_corner_sharp : star D3 * extBarePlaquette (0, 0) * D3 = ((Finset.univ.filter
    (fun q : TorusSite 3 3 ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)).noncommProd extX
    (fun _ _ _ _ _ ↦ extX_comm _ _)) * projPlus 3 3 := D3_conj_noncommProd extBP_map3_parts.2

/-- Counterexample to `eqn:bare_B_map` (L1246) at corner `(0, 0)`: both 1D products fail. -/
theorem counterexample_bare_B_map_corner : star D3 * extBarePlaquette (0, 0) * D3 ≠
    ((Finset.univ.erase (0 : ZMod 3)).noncommProd (fun i ↦ extX (i, 0))
      (fun _ _ _ _ _ ↦ extX_comm _ _)) * projPlus 3 3 ∧ star D3 * extBarePlaquette (0, 0) * D3 ≠
    ((Finset.univ.erase (0 : ZMod 3)).noncommProd (fun j ↦ extX (0, j))
      (fun _ _ _ _ _ ↦ extX_comm _ _)) * projPlus 3 3 := by
  rw [bare_B_map_corner_sharp]; constructor <;> [
    rw [← noncommProd_image _ (fun i : ZMod 3 ↦ (i, (0 : ZMod 3)))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1) extX (fun _ _ _ _ _ ↦ extX_comm _ _)];
    rw [← noncommProd_image _ (fun j : ZMod 3 ↦ ((0 : ZMod 3), j))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2) extX (fun _ _ _ _ _ ↦ extX_comm _ _)]] <;>
    exact noncommProd_extX_projPlus_ne (1, 1) (by simp)

/-- Counterexample to SM I `eqn:def_automorphism_xu_moore` clause 4 (L1809). -/
theorem counterexample_def_automorphism_clause4_L1809 :
    ((1 : ZMod 3), (1 : ZMod 3)) ∉ (torusL0 : Finset (TorusSite 3 3)) ∧
      ((0 : ZMod 3), (0 : ZMod 3)) ∈ (torusL0 : Finset (TorusSite 3 3)) ∧
      Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus
        (extBarePlaquette (0, 0) * ancZ ⟨(0, 0), Or.inl rfl⟩) = extX (0, 0) :=
  ⟨by simp, by simp, (extPlaquette_of_mem (q := ((0 : ZMod 3), (0 : ZMod 3))) (Or.inl rfl)) ▸
    conjStarAlgAut_uTorus_extPlaquette le_rfl le_rfl (0, 0)⟩
end Erratum1_BareBMapAndAutomorphism

section Erratum2_ConsistencyCheck2
/-- Counterexample to SM I `eqn:consistency_check_2_xm_bond_algebra_automorphism` (L1904). -/
theorem counterexample_consistency_check_2_L1904 :
    Unitary.conjStarAlgAut ℂ (extSpace 3 3 →ₗ[ℂ] extSpace 3 3) uTorus
      (extZ (0, 0) * extZ (1, 0) * extZ (0, 1) * extZ (0, 0) * ancZ ⟨(0, 0), Or.inl rfl⟩) ≠
      extX (0, 0) := by
  intro heq; have hinv := congr_arg (Unitary.conjStarAlgAut ℂ _ uTorusEM) heq
  rw [uTorusEM_def, conjStarAlgAut_star_conj, ← uTorusEM_def, conjStarAlgAut_uTorusEM_extX
    (Lx := 3) (Ly := 3) le_rfl le_rfl (0, 0), extPlaquette_of_mem (Or.inl rfl),
    extBarePlaquette_eq_mul (by omega) (by omega)] at hinv
  let x₁ := flipSet {physIdx (Lx := 3) (Ly := 3) (1, 1)} (fun _ ↦ false)
  have hval := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ (T (ket x₁)).ofLp x₁) hinv
  have hbit (q : TorusSite 3 3) : (bitSpin (x₁ (physIdx q)) : ℂ) = if q = (1, 1) then -1 else 1 :=
    by simp only [x₁, flipSet_apply, Finset.mem_singleton, physIdx_inj]; split_ifs <;> simp
  have hanc : x₁ (ancIdx (Lx := 3) (Ly := 3) ⟨(0, 0), Or.inl rfl⟩) = false := by
    simp only [x₁, flipSet_apply, Finset.mem_singleton, ancIdx_ne_physIdx, ↓reduceIte]
  simp only [mul_apply_eq_comp, extZ_def, ancZ_def, pauliZOp_ket, map_smul, PiLp.smul_apply,
    smul_eq_mul, ket_apply, ↓reduceIte, mul_one, hanc, bitSpin_false, Complex.ofReal_one,
    hbit] at hval; norm_num at hval
end Erratum2_ConsistencyCheck2

section Erratum3_SquaredDualityBoundaryCol
/-- Repaired squared-duality image on `(3, 0)` on `extSpace 4 3` (SM I.A.1, L2003). -/
theorem uTorusEM_sq_ancZ_lastCol_repaired : Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ]
    extSpace 4 3) (uTorusEM * uTorusEM) (ancZ ⟨(3, 0), Or.inr rfl⟩) = Finset.univ.noncommProd
    (fun j : ZMod 3 ↦ ancZ ⟨(0, j), Or.inl rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _) ∧
    Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3) (uTorusEM * uTorusEM)
      (ancZ ⟨(3, 0), Or.inr rfl⟩) = Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
      uTorusEM (extEtaCol 0) := by
  have hsq := conjStarAlgAut_uTorusEM_sq_ancZ_x0 (Lx := 4) (Ly := 3) le_rfl (by omega) 3 (by decide)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (3 : ZMod 4) = -1) h)] at hsq
  have hcol := conjStarAlgAut_uTorusEM_extEtaCol (Lx := 4) (Ly := 3) le_rfl (by omega) 0
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hcol; exact ⟨hsq, hsq.trans hcol.symm⟩

/-- Counterexample to SM I.A.1 (L2003) on `extSpace 4 3`. -/
theorem counterexample_uTorusEM_sq_ancZ_lastCol_L2003 :
    Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3) uTorusEM (extEtaRow 0) ≠
      Finset.univ.noncommProd (fun j : ZMod 3 ↦ ancZ ⟨(0, j), Or.inl rfl⟩)
        (fun _ _ _ _ _ ↦ ancZ_comm _ _) ∧ Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ]
        extSpace 4 3) (uTorusEM * uTorusEM) (ancZ ⟨(3, 0), Or.inr rfl⟩) ≠ Unitary.conjStarAlgAut
      ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3) uTorusEM (extEtaRow 0) := by
  have hrow := conjStarAlgAut_uTorusEM_extEtaRow (Lx := 4) (Ly := 3) le_rfl (by omega) 0
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hrow
  have hneq : Finset.univ.noncommProd (fun i : ZMod 4 ↦ ancZ ⟨(i, 0), Or.inr rfl⟩) (fun _ _ _ _ _ ↦
      ancZ_comm _ _) ≠ Finset.univ.noncommProd (fun j : ZMod 3 ↦ ancZ ⟨(0, j), Or.inl rfl⟩)
      (fun _ _ _ _ _ ↦ ancZ_comm _ _) := by
    intro heq; let x := flipSet {ancIdx (Lx := 4) (Ly := 3) ⟨(1, 0), Or.inr rfl⟩} (fun _ ↦ false)
    have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ (T (ket x)).ofLp x) heq
    have hL := noncommProd_ancZ_ket (Lx := 4) (Ly := 3) Finset.univ
      (fun i : ZMod 4 ↦ ⟨(i, 0), Or.inr rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _) x
    have hR := noncommProd_ancZ_ket (Lx := 4) (Ly := 3) Finset.univ
      (fun j : ZMod 3 ↦ ⟨(0, j), Or.inl rfl⟩) (fun _ _ _ _ _ ↦ ancZ_comm _ _) x
    rw [hL, hR] at hv
    have hb (i : ZMod 4) : (bitSpin (x (ancIdx ⟨(i, 0), Or.inr rfl⟩)) : ℂ) = if i = 1 then -1
      else 1 := by simp only [x, flipSet_apply, Finset.mem_singleton, ancIdx_inj, Subtype.ext_iff,
      Prod.mk.injEq, and_true]; split_ifs <;> simp
    have h0 (j : ZMod 3) : x (ancIdx (Lx := 4) (Ly := 3) ⟨(0, j), Or.inl rfl⟩) = false := by
      simp only [x, flipSet_apply, Finset.mem_singleton, ancIdx_inj, Subtype.ext_iff, Prod.mk.injEq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide)
    simp only [Finset.prod_congr rfl (fun i _ ↦ hb i), Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte, h0, bitSpin_false, Complex.ofReal_one, Finset.prod_const_one, PiLp.smul_apply,
      smul_eq_mul, ket_apply, mul_one] at hv
    norm_num at hv
  exact ⟨hrow.symm ▸ hneq, fun h ↦ hneq (hrow ▸ uTorusEM_sq_ancZ_lastCol_repaired.1 ▸ h.symm)⟩
end Erratum3_SquaredDualityBoundaryCol

section Erratum4_CylinderDefectMove
/-- Literal `cylUMoveLiteral` from End Matter `eqn:defect_movement_unitary_1` (L1568). -/
noncomputable def cylUMoveLiteral (Lx N : ℕ) (k : ZMod Lx) :
    unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  lpCzProd (((lpWindow N).image (fun j ↦ (Sum.inl (k, j), Sum.inl (k + 1, j + 1)))) ∪
      ((lpWindow N).image (fun j ↦ (Sum.inl (k, j), Sum.inl (k, j + 1))))) *
    lpHadamardProd ((lpWindow N).image (fun j ↦ Sum.inl (k, j))) *
    lpCxStaircase (-(N : ℤ) + 1) (N : ℤ) (fun j ↦ Sum.inl (k, j))
lemma cylUMoveLiteral_def (Lx N : ℕ) (k : ZMod Lx) : cylUMoveLiteral Lx N k =
    lpCzProd (((lpWindow N).image (fun j ↦ (Sum.inl (k, j), Sum.inl (k + 1, j + 1)))) ∪
        ((lpWindow N).image (fun j ↦ (Sum.inl (k, j), Sum.inl (k, j + 1))))) *
      lpHadamardProd ((lpWindow N).image (fun j ↦ Sum.inl (k, j))) *
      lpCxStaircase (-(N : ℤ) + 1) (N : ℤ) (fun j ↦ Sum.inl (k, j)) := by rfl

private lemma cylConj_mul (u v : unitary (cylSpace 3 →L[ℂ] cylSpace 3))
    (x : cylSpace 3 →L[ℂ] cylSpace 3) : Unitary.conjStarAlgAut ℂ (cylSpace 3 →L[ℂ] cylSpace 3)
    (u * v) x = Unitary.conjStarAlgAut ℂ (cylSpace 3 →L[ℂ] cylSpace 3) u
      (Unitary.conjStarAlgAut ℂ (cylSpace 3 →L[ℂ] cylSpace 3) v x) := conjStarAlgAut_mul_apply u v x

private lemma conj_lpCzProd_ne_pauliX {Λ : Type*} (E : Finset (Λ × Λ)) (a b : Λ)
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hab : a ≠ b) (heab : (a, b) ∈ E) (hba : (b, a) ∉ E) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) (lpCzProd E)
      (lpPauliXProdOp {a}) ≠ lpPauliXProdOp {a} := by
  classical
  rw [← mul_one (lpPauliXProdOp {a}), ← lpPauliZProdOp_empty,
    conjStarAlgAut_lpCzProd E hne, Finset.filter_eq_empty_iff.mpr (fun e he h ↦ hne e he
      ((Finset.mem_singleton.mp h.1).trans (Finset.mem_singleton.mp h.2).symm)),
    Finset.card_empty, pow_zero, one_smul, ← Finset.bot_eq_empty, bot_symmDiff]
  intro heq
  have hm : b ∈ lpSymmDiffFold E (fun e ↦ symmDiff (if e.1 ∈ ({a} : Finset Λ) then ({e.2} :
      Finset Λ) else ∅) (if e.2 ∈ ({a} : Finset Λ) then ({e.1} : Finset Λ) else ∅)) := by
    rw [mem_lpSymmDiffFold_iff, show E.filter _ = {(a, b)} from
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨heab, by simp
        [Finset.mem_symmDiff, hab.symm]⟩, fun ⟨u, v⟩ he ↦ by
        rcases Finset.mem_filter.mp he with ⟨_, _⟩
        by_cases hu : u = a <;> by_cases hv : v = a <;> simp_all [Finset.mem_symmDiff]⟩,
      Finset.card_singleton]; exact ⟨0, rfl⟩
  have hsz := (lpPauliWord_inj heq).2; simp only [Finset.bot_eq_empty] at hsz; simp_all

private lemma cylUMoveLiteral_factor : ∃ eDiff : Finset (CylSite 3 × CylSite 3),
    cylUMoveLiteral 3 4 1 = lpCzProd eDiff * cylUMove 4 1 ∧ (∀ e ∈ eDiff, e.1 ≠ e.2) ∧
    (Sum.inl ((1 : ZMod 3), (0 : ℤ)), Sum.inl ((1 : ZMod 3) + 1, (0 : ℤ))) ∈ eDiff ∧
    (Sum.inl ((1 : ZMod 3) + 1, (0 : ℤ)), Sum.inl ((1 : ZMod 3), (0 : ℤ))) ∉ eDiff := by
  let f : ℤ → CylSite 3 := fun j ↦ Sum.inl ((1 : ZMod 3), j)
  let g : ℤ → CylSite 3 := fun j ↦ Sum.inl ((1 : ZMod 3) + 1, j)
  let eL := ((lpWindow 4).image fun j ↦ (f j, g (j + 1))) ∪
    ((lpWindow 4).image fun j ↦ (f j, f (j + 1)))
  have h12 : (1 : ZMod 3) ≠ 1 + 1 := by decide
  refine ⟨symmDiff eL (lpShiftCzEdges 4 f g), ?_, ?_, ?_, ?_⟩
  · have hcm : cylUMove (Lx := 3) 4 1 = lpCzProd (lpShiftCzEdges 4 f g) * lpHadamardProd
        ((lpWindow 4).image f) * lpCxStaircase (-((4 : ℕ) : ℤ) + 1) (4 : ℕ) f := by
      rw [cylUMove_eq_prod, ← lpCzProd_shiftEdges _ f g (fun _ _ h ↦ (Prod.mk.inj
        (Sum.inl.inj h)).2) (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2), ← lpShiftCzEdges_def,
        ← lpHadamardProd_image _ f (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)]
    rw [cylUMoveLiteral_def, hcm, show _ ∪ _ = eL from rfl, ← mul_assoc, ← mul_assoc (lpCzProd _),
      lpCzProd_mul_lpCzProd, symmDiff_assoc, symmDiff_self, symmDiff_bot]
  · intro e he; rcases Finset.mem_symmDiff.mp he |>.imp And.left And.left with h | h
    · rcases Finset.mem_union.mp h with h1 | h1 <;> rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      · exact fun heq ↦ h12 (Prod.mk.inj (Sum.inl.inj heq)).1
      · exact fun heq ↦ by have := (Prod.mk.inj (Sum.inl.inj heq)).2; omega
    · rcases mem_lpShiftCzEdges.mp h with ⟨_, _, rfl | rfl⟩ <;>
        exact fun heq ↦ h12 (Prod.mk.inj (Sum.inl.inj heq)).1
  · refine Finset.mem_symmDiff.mpr (Or.inr ⟨mem_lpShiftCzEdges.mpr ⟨0, by simp, Or.inl rfl⟩,
      fun h ↦ ?_⟩)
    rcases Finset.mem_union.mp h with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, hj⟩
    · have := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj hj).1)).2
      have := (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj hj).2)).2; omega
    · exact h12 (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj hj).2)).1
  · intro h; rcases Finset.mem_symmDiff.mp h |>.imp And.left And.left with hm | hm
    · rcases Finset.mem_union.mp hm with hm | hm <;> rcases Finset.mem_image.mp hm with
        ⟨_, _, hj⟩ <;> exact h12 (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj hj).1)).1
    · rcases mem_lpShiftCzEdges.mp hm with ⟨_, _, hj | hj⟩ <;>
        exact h12 (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj hj).1)).1.symm

/-- Repaired cylinder movement identity at `Lx = 3, N = 4, k = 1, j = 0`. -/
theorem cylUMove_repaired_10 : Unitary.conjStarAlgAut ℂ (cylSpace 3 →L[ℂ] cylSpace 3)
    (cylUMove 4 1 * cylUStart 4) (cylExtPlaquette (1, 0)) = cylX (1, 0) := by
  rw [conjStarAlgAut_cylUMove1_cylUStart_cylExtPlaquette (Lx := 3) le_rfl (N := 4) 1 (j := 0)
    (by decide)]; split_ifs with h0 h1; exacts [absurd h0 (by decide), rfl, absurd rfl h1]

/-- Counterexample to End Matter `eqn:defect_movement_unitary_1` /
`eqn:defect_movement_unitary_general` (L1568, L1581) on `cylSpace 3`. -/
theorem counterexample_cylUMove_literal_L1568 : Unitary.conjStarAlgAut ℂ
    (cylSpace 3 →L[ℂ] cylSpace 3) (cylUMoveLiteral 3 4 1 * cylUStart 4)
    (cylExtPlaquette (1, 0)) ≠ cylX (1, 0) := by
  obtain ⟨eDiff, hfac, hne, he0, hba⟩ := cylUMoveLiteral_factor
  rw [hfac, mul_assoc, cylConj_mul, cylUMove_repaired_10, cylX_def, ← lpPauliXProdOp_singleton]
  exact conj_lpCzProd_ne_pauliX eDiff _ _ hne
    (fun h ↦ (by decide : (1 : ZMod 3) ≠ 1 + 1) (Prod.mk.inj (Sum.inl.inj h)).1) he0 hba
end Erratum4_CylinderDefectMove

section Erratum5_HamiltonianLayerSumAndIntraLayerCZ
/-- Counterexample to SM II (L2238): summing bulk layers `Ico 1 3` omits `torusL0` and layer `3`
on `extSpace 4 3`. -/
theorem counterexample_hamiltonian_layer_sum_L2238 :
    ∑ k ∈ Finset.Ico 1 3, ∑ q ∈ torusLayer k \ torusL0,
        (((1 : ℝ)⁻¹ : ℂ) • extPlaquette (Lx := 4) (Ly := 3) q + ((1 : ℝ) : ℂ) • extX q) ≠
      extXuMooreHam (Lx := 4) (Ly := 3) 1 := by
  intro heq; let x₀ : Fin (4 * 3 + (4 + 3 - 1)) → Bool := fun _ ↦ false
  have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ ((T (ket x₀)).ofLp x₀).re) heq
  have ht (q : TorusSite 4 3) : ((((((1 : ℝ)⁻¹ : ℂ) • extPlaquette (Lx := 4) (Ly := 3) q +
      ((1 : ℝ) : ℂ) • extX q) (ket x₀)).ofLp x₀).re) = 1 := by
    rw [LinearMap.add_apply, PiLp.add_apply, Complex.add_re, LinearMap.smul_apply, PiLp.smul_apply,
      LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, extPlaquette_def,
      pauliZProd_ket, extX_def, ← pauliXProd_singleton, pauliXProd_ket, ket_apply, ite_eq_right_iff
      |>.mpr (fun h ↦ absurd (congr_fun h (physIdx q)) (by simp [x₀, flipSet_apply]))]; simp [x₀]
  rw [extXuMooreHam_def, sum_ext_apply_ofLp, Complex.re_sum, sum_ext_apply_ofLp, Complex.re_sum]
    at hv; simp_rw [sum_ext_apply_ofLp, Complex.re_sum, ht] at hv
  let S := (Finset.Ico 1 3).biUnion (fun k ↦ (torusLayer (Lx := 4) (Ly := 3) k) \ torusL0)
  have hL : ∑ k ∈ Finset.Ico 1 3, ∑ _q ∈ (torusLayer (Lx := 4) (Ly := 3) k) \ torusL0, (1 : ℝ) =
      (S.card : ℝ) := by
    rw [Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne ↦ pairwiseDisjoint_torusLayer_sdiff
      (by rw [Finset.mem_coe, Finset.mem_Ico] at hk₁; exact ⟨hk₁.1, by omega⟩)
      (by rw [Finset.mem_coe, Finset.mem_Ico] at hk₂; exact ⟨hk₂.1, by omega⟩) hne)]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hle : (S.card : ℝ) ≤ 11 := Nat.cast_le (α := ℝ).mpr <| by
    simpa [Finset.card_erase_of_mem, Fintype.card_prod] using Finset.card_le_card
      (fun q hq ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_sdiff.mp (Finset.mem_biUnion.mp
        hq).choose_spec.2).2 (h0 ▸ by simp), Finset.mem_univ _⟩ :
        S ⊆ Finset.univ.erase ((0 : ZMod 4), (0 : ZMod 3)))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hL, Finset.card_univ, Fintype.card_prod] at hv
  simp only [ZMod.card, Nat.cast_mul, Nat.cast_ofNat] at hv; linarith

/-- Literal `torusMoveCzEdges` from SM II (L2616) on `4 × 4` at `m = 0`,
omitting `∉ torusLayer 1`. -/
noncomputable def torusMoveCzEdgesLiteral : Finset (ExtQubit 4 4 × ExtQubit 4 4) :=
  ((torusLayer 1 \ {(0, 1), (1, 0)}).product torusMoveDirs).image
    (fun p ↦ (physIdx p.1, physIdx (p.1 + p.2)))
lemma torusMoveCzEdgesLiteral_def : torusMoveCzEdgesLiteral = ((torusLayer 1 \ {(0, 1),
    (1, 0)}).product torusMoveDirs).image (fun p ↦ (physIdx p.1, physIdx (p.1 + p.2))) := by rfl

/-- Literal $\mathcal{U}_{0, 1}$ from SM II (L2616) on `extSpace 4 4`. -/
noncomputable def uMove0Literal : unitary (extSpace 4 4 →ₗ[ℂ] extSpace 4 4) :=
  u0MoveTorus 0 * czProd torusMoveCzEdgesLiteral * hadamardLayerTorus 1 *
    cxVerticalLayerTorus 0 * cxHorizontalLayerTorus 0
lemma uMove0Literal_def : uMove0Literal = u0MoveTorus 0 * czProd torusMoveCzEdgesLiteral *
    hadamardLayerTorus 1 * cxVerticalLayerTorus 0 * cxHorizontalLayerTorus 0 := by rfl

/-- Repaired first-step torus movement on `(1, 2)` in `extSpace 4 4`. -/
theorem uMoveTorus0_repaired_12 : Unitary.conjStarAlgAut ℂ (extSpace 4 4 →ₗ[ℂ] extSpace 4 4)
    (uMoveTorus 0) (extPlaquette (1, 2)) = extX (1, 2) := by
  have hs : Unitary.conjStarAlgAut ℂ (extSpace 4 4 →ₗ[ℂ] extSpace 4 4) uStartTorus
      (extPlaquette (1, 2)) = extPlaquette (1, 2) := by
    rw [conjStarAlgAut_uStartTorus_extPlaquette (by omega) (by omega),
      dite_eq_right (by decide), ← extPlaquette_of_notMem (by decide)]
  rw [← hs, ← conjStarAlgAut_mul_apply, ← uMoveSeq_one,
    conjStarAlgAut_uMoveSeq_uStartTorus_extPlaquette (Lx := 4) (Ly := 4) (by omega) le_rfl
      (by omega), moveSeqExtPlaqTarget_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    dite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    dite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), ite_eq_left_iff.mpr fun h ↦ absurd
      ((mem_torusU_iff (Lx := 4) (Ly := 4) le_rfl (by omega) (1, 2)).mpr
        (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))) h]

private lemma conj_czProd_ne_pauliX {n : ℕ} (E : Finset (Fin n × Fin n)) (a b : Fin n)
    (hne : ∀ e ∈ E, e.1 ≠ e.2) (hab : a ≠ b) (heba : (b, a) ∈ E) (hnab : (a, b) ∉ E) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czProd E) (pauliXProd {a} * pauliZProd ∅) ≠ pauliXProd {a} * pauliZProd ∅ := by
  rw [conjStarAlgAut_czProd E hne, Finset.filter_eq_empty_iff.mpr (fun e he h ↦ hne e he
    ((Finset.mem_singleton.mp h.1).trans (Finset.mem_singleton.mp h.2).symm)), Finset.card_empty,
    pow_zero, one_smul, ← Finset.bot_eq_empty, bot_symmDiff]; intro heq
  have hm : b ∈ symmDiffFold E (fun e ↦ symmDiff (if e.1 ∈ ({a} : Finset (Fin n)) then ({e.2} :
      Finset (Fin n)) else ∅) (if e.2 ∈ ({a} : Finset (Fin n)) then ({e.1} : Finset (Fin n))
      else ∅)) := by
    rw [mem_symmDiffFold_iff, show E.filter _ = {(b, a)} from
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨heba, by simp
        [Finset.mem_symmDiff, hab.symm]⟩, fun ⟨u, v⟩ he ↦ by
        rcases Finset.mem_filter.mp he with ⟨_, _⟩
        by_cases hu : u = a <;> by_cases hv : v = a <;> simp_all [Finset.mem_symmDiff]⟩,
      Finset.card_singleton]; exact ⟨0, rfl⟩
  have hsz := (pauliWord_inj heq).2; simp only [Finset.bot_eq_empty] at hsz; simp_all

/-- Counterexample to SM II (L2616): `uMove0Literal` includes intra-layer `C^z` edge
`((1, 1), (1, 2))` and fails to map `extPlaquette (1, 2)` to `extX (1, 2)`. -/
theorem counterexample_uMoveTorus_intraLayer_L2616 : Unitary.conjStarAlgAut ℂ (extSpace 4 4 →ₗ[ℂ]
    extSpace 4 4) uMove0Literal (extPlaquette (1, 2)) ≠ extX (1, 2) := by
  let eDiff := symmDiff torusMoveCzEdgesLiteral (torusMoveCzEdges (Lx := 4) (Ly := 4) 0)
  have hcz (a b : ExtQubit 4 4) (E : Finset (ExtQubit 4 4 × ExtQubit 4 4)) :
      Commute (czUnitary a b) (czProd E) := by
    rw [Commute, SemiconjBy, show czUnitary a b = czProd {(a, b)} from by rw [← insert_empty_eq
      (a, b), czProd_insert (Finset.notMem_empty _), czProd_empty, mul_one], czProd_mul_czProd,
      czProd_mul_czProd, symmDiff_comm]
  have hfac : uMove0Literal = czProd eDiff * uMoveTorus 0 := by
    have hc : Commute (u0MoveTorus (Lx := 4) (Ly := 4) 0) (czProd eDiff) := by
      rw [u0MoveTorus_def]; exact (hcz _ _ _).mul_left (hcz _ _ _)
    rw [uMove0Literal_def, uMoveTorus_def, czInterLayerTorus_def, show czProd
      torusMoveCzEdgesLiteral = czProd eDiff * czProd (torusMoveCzEdges (Lx := 4) (Ly := 4) 0)
      from by rw [czProd_mul_czProd, symmDiff_assoc, symmDiff_self, symmDiff_bot],
      ← mul_assoc (u0MoveTorus 0) (czProd eDiff), hc.eq]; simp only [mul_assoc]
  have hne : ∀ e ∈ eDiff, e.1 ≠ e.2 := fun e he ↦ by
    rcases Finset.mem_symmDiff.mp he |>.imp And.left And.left with h | h
    · rw [torusMoveCzEdgesLiteral_def] at h; rcases Finset.mem_image.mp h with ⟨⟨q, d⟩, hqd, rfl⟩
      intro heq; have h0 := Prod.ext_iff.mp (physIdx_inj.mp heq).symm
      have hd0 : d = (0, 0) := Prod.ext (add_eq_left.mp h0.1) (add_eq_left.mp h0.2)
      have hm := (Finset.mem_product.mp hqd).2; rw [hd0, torusMoveDirs_def] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact absurd hm (by decide)
    · exact torusMoveCzEdges_ne 0 e h
  have hL1 (y : ZMod 4) (hy : y = 1 ∨ y = 2) : ((1 : ZMod 4), y) ∈ torusLayer (Lx := 4) (Ly := 4) 1
      := by rw [torusLayer_lt (by decide)]; simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; rcases hy with rfl | rfl <;> decide
  have heba : (physIdx (Lx := 4) (Ly := 4) (1, 1), physIdx (1, 2)) ∈ eDiff := by
    refine Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_image.mpr ⟨((1, 1), (0, 1)),
      Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hL1 1 (Or.inl rfl), by decide⟩,
        by rw [torusMoveDirs_def]; simp⟩, by simp; rfl⟩, fun hm ↦ ?_⟩)
    rw [torusMoveCzEdges_def, Finset.mem_image] at hm; rcases hm with ⟨⟨_, _⟩, hqd, he⟩
    exact (Finset.mem_filter.mp hqd).2 ((physIdx_inj.mp (Prod.mk.inj he).2) ▸ hL1 2 (Or.inr rfl))
  have hnab : (physIdx (Lx := 4) (Ly := 4) (1, 2), physIdx (1, 1)) ∉ eDiff := by
    have hc (q d : TorusSite 4 4) (hd : d ∈ torusMoveDirs) (h1 : physIdx q = physIdx (1, 2))
        (h2 : physIdx (q + d) = physIdx (1, 1)) : False := by
      have h2' := physIdx_inj.mp h2; rw [physIdx_inj.mp h1] at h2'; rw [torusMoveDirs_def] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> exact absurd h2' (by decide)
    intro h; rcases Finset.mem_symmDiff.mp h |>.imp And.left And.left with hm | hm <;>
      [rw [torusMoveCzEdgesLiteral_def] at hm; rw [torusMoveCzEdges_def] at hm] <;>
      rcases Finset.mem_image.mp hm with ⟨⟨q, d⟩, hqd, he⟩
    · exact hc q d (Finset.mem_product.mp hqd).2 (Prod.mk.inj he).1 (Prod.mk.inj he).2
    · exact hc q d (Finset.mem_product.mp (Finset.mem_filter.mp hqd).1).2
        (Prod.mk.inj he).1 (Prod.mk.inj he).2
  rw [hfac, conjStarAlgAut_mul_apply, uMoveTorus0_repaired_12, extX_def, ← pauliXProd_singleton,
    ← mul_one (pauliXProd {physIdx (1, 2)}), ← pauliZProd_empty]
  exact conj_czProd_ne_pauliX eDiff _ _ hne
    (fun h ↦ (by decide : ((1 : ZMod 4), (2 : ZMod 4)) ≠ (1, 1)) (physIdx_inj.mp h)) heba hnab
end Erratum5_HamiltonianLayerSumAndIntraLayerCZ

section Erratum6_TearTerms
/-- Literal tear Hamiltonian from SM II.A `eqn:tear_terms` (L2627–2628), missing $g^{-1}$ and
double-counting $k = L_y$ when $m = L_y$. -/
noncomputable def torusTearHamLiteral (Lx Ly m : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  (∑ k ∈ Finset.Icc 1 m, (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0) +
    ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extX (0, (k : ZMod Ly)))) +
  if m = Ly then ∑ k ∈ Finset.Ico Ly Lx,
    ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0) else 0
lemma torusTearHamLiteral_def (Lx Ly m : ℕ) [NeZero Lx] [NeZero Ly] : torusTearHamLiteral Lx Ly m =
    (∑ k ∈ Finset.Icc 1 m, (ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0) +
      ancX ⟨(0, (k : ZMod Ly)), Or.inl rfl⟩ * extX (0, (k : ZMod Ly)))) +
    if m = Ly then ∑ k ∈ Finset.Ico Ly Lx,
      ancX ⟨((k : ZMod Lx), 0), Or.inr rfl⟩ * extX ((k : ZMod Lx), 0) else 0 := by rfl

private lemma tearOp_ket_false_ofLp {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly)
    (s₁ s₂ : BoundarySite Lx Ly) (hs₁ : s₁.1 = q) : ((ancX s₁ * extX q) (ket (fun _ ↦ false))).ofLp
    (flipSet {ancIdx s₂, physIdx s₂.1} (fun _ ↦ false)) = if q = s₂.1 then 1 else 0 := by
  subst hs₁; have hmul : ancX s₁ * extX s₁.1 = pauliXProd {ancIdx s₁, physIdx s₁.1} := by
    rw [ancX_def, extX_def, ← pauliXProd_singleton, ← pauliXProd_singleton, pauliXProd_mul,
      (Finset.disjoint_singleton.mpr (ancIdx_ne_physIdx s₁ s₁.1)).symmDiff_eq_sup]; rfl
  rw [hmul, pauliXProd_ket, ket_apply]; by_cases h : s₁.1 = s₂.1
  · have hs : s₁ = s₂ := Subtype.ext h; subst hs; simp
  · have hne : flipSet {ancIdx s₂, physIdx s₂.1} (fun _ ↦ false) ≠
        flipSet {ancIdx s₁, physIdx s₁.1} (fun _ ↦ false) := fun hfe ↦ by
      have hb := congr_fun hfe (physIdx s₂.1); simp only [flipSet_apply, Finset.mem_insert,
        Finset.mem_singleton, or_true, ↓reduceIte, physIdx_ne_ancIdx, physIdx_inj, Ne.symm h] at hb
      cases hb
    simp [h, hne]

/-- Counterexample to SM II.A `eqn:tear_terms` (L2627) on `extSpace 4 3`. -/
theorem counterexample_tear_terms_prefactor_L2627 :
    torusTearHamLiteral 4 3 1 ≠ torusTearHam (Lx := 4) (Ly := 3) 1 2 := by
  intro heq; let s10 : BoundarySite 4 3 := ⟨(1, 0), Or.inr rfl⟩
  have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦
    (T (ket (fun _ ↦ false))).ofLp (flipSet {ancIdx s10, physIdx (1, 0)} (fun _ ↦ false))) heq
  rw [torusTearHamLiteral_def, torusTearHam_one (by omega), ite_eq_right_iff.mpr (by omega)] at hv
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, add_zero, LinearMap.add_apply,
    PiLp.add_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, tearOp_ket_false_ofLp _ _
    s10 rfl, s10, ↓reduceIte, show ((0 : ZMod 4), (1 : ZMod 3)) ≠ (1, 0) by decide] at hv
  norm_num at hv

private lemma tearHamLiteral_ne_three (Lx : ℕ) [NeZero Lx] :
    torusTearHamLiteral Lx 3 3 ≠ torusTearHam (Lx := Lx) (Ly := 3) 3 1 := by
  intro heq; let s30 : BoundarySite Lx 3 := ⟨((3 : ZMod Lx), 0), Or.inr rfl⟩
  have hdiff : torusTearHamLiteral Lx 3 3 - torusTearHam (Lx := Lx) (Ly := 3) 3 1 =
      ancX s30 * extX s30.1 := by
    rw [torusTearHamLiteral_def, torusTearHam_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show min 3 (3 - 1) = 2 by omega,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3)]
    simp only [Complex.ofReal_one, inv_one, one_smul, show ((3 : ℕ) : ZMod 3) = 0 by decide]; abel
  have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ (T (ket (fun _ ↦ false))).ofLp
    (flipSet {ancIdx s30, physIdx s30.1} (fun _ ↦ false))) (hdiff.symm.trans (sub_eq_zero.mpr heq))
  rw [tearOp_ket_false_ofLp _ _ s30 rfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hv
  simp at hv

/-- Counterexample to SM II.A `eqn:tear_terms` (L2628) at $m = L_y$ on `4 × 3` and `3 × 3`. -/
theorem counterexample_tear_terms_boundary_L2628 : torusTearHamLiteral 4 3 3 ≠
    torusTearHam (Lx := 4) (Ly := 3) 3 1 ∧ torusTearHamLiteral 3 3 3 ≠
    torusTearHam (Lx := 3) (Ly := 3) 3 1 := ⟨tearHamLiteral_ne_three 4, tearHamLiteral_ne_three 3⟩
end Erratum6_TearTerms

section Erratum7_Step1AndAncillaCoupling
/-- Counterexample to SM II.A `eqn:u1_defect_motion_result` (L3003–3004) on `extSpace 4 3`. -/
theorem counterexample_u1_defect_motion_L3003_L3004 :
    ((1 : ZMod 4), (2 : ZMod 3)) - (0, 1) ∉ (torusL0 : Finset (TorusSite 4 3)) ∧
      ((2 : ZMod 4), (1 : ZMod 3)) - (1, 0) ∉ (torusL0 : Finset (TorusSite 4 3)) := by
  simp only [mem_torusL0, not_or]; decide

/-- Repaired step-1 (`m = 1`) defect-motion images of `extX (1, 2)` and `extX (2, 1)` on
`extSpace 4 3` (`eqn:u1_defect_motion_result`). -/
theorem u1_defect_motion_repaired_4x3 : Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
    (uMoveSeq 1 * uStartTorus) (extX (1, 2)) =
    extZ (1, 2) * extZ (1, 1) * ancZ ⟨(0, 2), Or.inl rfl⟩ * ancZ ⟨(0, 1), Or.inl rfl⟩ ∧
    Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3) (uMoveSeq 1 * uStartTorus)
      (extX (2, 1)) =
    extZ (2, 1) * extZ (1, 1) * ancZ ⟨(2, 0), Or.inr rfl⟩ * ancZ ⟨(1, 0), Or.inr rfl⟩ := by
  refine ⟨?_, ?_⟩ <;> [
    rw [conjStarAlgAut_uMoveSeq_uStartTorus_extX (Lx := 4) (Ly := 3) le_rfl (by omega) (by omega),
      moveSeqExtXTarget_def, ite_eq_left_iff.mpr fun h ↦ absurd ((mem_torusU_iff (Lx := 4) (Ly := 3)
        (by omega) (by omega) (1, 2)).mpr (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))) h,
      startCzAncNb_1y (by omega) le_rfl (by decide) (by decide), show ((1 : ZMod 4), (2 : ZMod 3)) -
        (1, 1) = (0, 1) by decide, plaquetteCorners_def, show (2 : ZMod 3) - 1 = 1 by decide,
      show ({(0, 1), (0, 1) + (1, 0), (0, 1) + (0, 1), (0, 1) + (1, 1)} : Finset (TorusSite 4 3)) \
        ({⟨(0, 2), Or.inl rfl⟩, ⟨(0, 1), Or.inl rfl⟩} : Finset (BoundarySite 4 3)).image
          Subtype.val = {(1, 2), (1, 1)} by decide,
      pauliZProd_image_pair (physIdx (Lx := 4) (Ly := 3)) (fun _ _ ↦ physIdx_inj) (by decide),
      pauliZProd_image_pair (ancIdx (Lx := 4) (Ly := 3)) (fun _ _ ↦ ancIdx_inj)
        (by simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq, true_and]; decide)];
    rw [conjStarAlgAut_uMoveSeq_uStartTorus_extX (Lx := 4) (Ly := 3) le_rfl (by omega) (by omega),
      moveSeqExtXTarget_def, ite_eq_left_iff.mpr fun h ↦ absurd ((mem_torusU_iff (Lx := 4) (Ly := 3)
        (by omega) (by omega) (2, 1)).mpr (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))) h,
      startCzAncNb_x1 (by omega) le_rfl (k := 2) (by decide) (by decide), show ((2 : ZMod 4),
        (1 : ZMod 3)) - (1, 1) = (1, 0) by decide, plaquetteCorners_def, show (2 : ZMod 4) - 1 = 1
        by decide,
      show ({(1, 0), (1, 0) + (1, 0), (1, 0) + (0, 1), (1, 0) + (1, 1)} : Finset (TorusSite 4 3)) \
        ({⟨(2, 0), Or.inr rfl⟩, ⟨(1, 0), Or.inr rfl⟩} : Finset (BoundarySite 4 3)).image
          Subtype.val = {(2, 1), (1, 1)} by decide,
      pauliZProd_image_pair (physIdx (Lx := 4) (Ly := 3)) (fun _ _ ↦ physIdx_inj) (by decide),
      pauliZProd_image_pair (ancIdx (Lx := 4) (Ly := 3)) (fun _ _ ↦ ancIdx_inj)
        (by simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq, and_true]; decide)]] <;>
    simp only [← extZ_def, ← ancZ_def, mul_assoc]

/-- Counterexample to SM II.A `eq:ancilla_coupling_b4_Uf_2` (L3111) on `extSpace 4 3`. -/
theorem counterexample_ancilla_coupling_L3111 :
    ((1 : ZMod 4), (1 : ZMod 3)) ∉ (torusL0 : Finset (TorusSite 4 3)) ∧
      Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
          (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (2, 0)) = extBarePlaquette (1, -1) ∧
      Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
          (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (2, 0)) ≠ extBarePlaquette (2, 0) := by
  have himg : Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (2, 0)) = extBarePlaquette (1, -1) := by
    rw [conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX (Lx := 4) (Ly := 3) le_rfl (by omega) (2, 0),
      startCzAncNb_x0 (by omega) le_rfl (by decide) (by decide), Finset.image_empty,
      pauliZProd_empty, mul_one, show ((2 : ZMod 4), (0 : ZMod 3)) - (1, 1) = (1, -1) by decide]
  refine ⟨by simp only [mem_torusL0, not_or]; decide, himg, fun h ↦ ?_⟩
  rw [himg, extBarePlaquette_eq_pauliZProd, extBarePlaquette_eq_pauliZProd,
    ← one_mul (pauliZProd _), ← one_mul (pauliZProd ((plaquetteCorners ((2 : ZMod 4), 0)).image _)),
    ← pauliXProd_empty] at h
  have hm : physIdx (Lx := 4) (Ly := 3) (1, -1) ∈ (plaquetteCorners ((1 : ZMod 4), -1)).image
      physIdx := Finset.mem_image_of_mem _ (mem_plaquetteCorners.mpr (Or.inl rfl))
  rw [(pauliWord_inj h).2, Finset.mem_image] at hm; rcases hm with ⟨p, hp, hpe⟩
  have h1 := physIdx_inj.mp hpe; rw [mem_plaquetteCorners] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)

/-- Repaired boundary couplings before $\mathcal{U}^{(2)}_f$ on `extSpace 4 3`
(`eq:ancilla_coupling_b4_Uf_2`, L3111). -/
theorem ancilla_coupling_repaired_4x3 : Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
    (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (1, 0)) =
    extBarePlaquette (0, -1) * ancZ ⟨(0, -1), Or.inl rfl⟩ * ancZ ⟨(0, 0), Or.inl rfl⟩ ∧
    Unitary.conjStarAlgAut ℂ (extSpace 4 3 →ₗ[ℂ] extSpace 4 3)
      (uFinish1Torus * (uBulkTorus * uStartTorus)) (extX (2, 1)) =
    extBarePlaquette (1, 0) * ancZ ⟨(1, 0), Or.inr rfl⟩ * ancZ ⟨(2, 0), Or.inr rfl⟩ :=
  ⟨conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_10 (Lx := 4) (Ly := 3) le_rfl (by omega),
   conjStarAlgAut_uFinish1Torus_uBulk_uStart_extX_x1 (Lx := 4) (Ly := 3) le_rfl (by omega)
     (k := 1) (by decide) (by decide)⟩
end Erratum7_Step1AndAncillaCoupling

section Erratum8_PartialGaugingLeftEdge
/-- Counterexample to SM III.B `eqn:delta_H_QxQy_open` (L3627) on `partGaugedSpace 5 5 3 3`
(`Qx = 1, Qy = 1, j = 2`). -/
theorem counterexample_delta_H_QxQy_open_L3627 :
    pgTildeX (Lx := 5) (Ly := 5) 1 1 3 3 (1, 2) * pgZ (torusSiteOfNat 5 5 (1, 2)) *
        pgZ (torusSiteOfNat 5 5 (1, 3)) ≠ pgTildeX (Lx := 5) (Ly := 5) 1 1 3 3 (1, 3) *
        pgZ (torusSiteOfNat 5 5 (1, 2)) * pgZ (torusSiteOfNat 5 5 (1, 3)) := by
  intro heq
  have hm := congr_arg (· * pgZ (torusSiteOfNat 5 5 (1, 3)) * pgZ (torusSiteOfNat 5 5 (1, 2))) heq
  have hsq (q : TorusSite 5 5) : pgZ (Sx := 3) (Sy := 3) q * pgZ q = 1 := by
    rw [pgZ_def, ← pauliZProd_singleton, pauliZProd_mul_self]
  simp only [mul_assoc, hsq, mul_one] at hm
  have h12 : (1, 2) ∈ pgPlaqSites 1 1 3 3 := by simp [pgPlaqSites_def]
  have h13 : (1, 3) ∈ pgPlaqSites 1 1 3 3 := by simp [pgPlaqSites_def]
  have hneg : pgTildeZ (Lx := 5) (Ly := 5) (Sx := 3) (Sy := 3) 1 1 (1, 2) *
      pgTildeX 1 1 3 3 (1, 2) = -(pgTildeZ 1 1 (1, 2) * pgTildeX 1 1 3 3 (1, 2)) := by
    conv_lhs => rw [hm, ← (pgTildeX_comm_pgTildeZ_of_ne h13 h12 (by decide)).eq, ← hm,
      pgTildeX_mul_pgTildeZ_same]
  have h1 : (1 : partGaugedSpace 5 5 3 3 →ₗ[ℂ] partGaugedSpace 5 5 3 3) = -1 := by
    calc (1 : _ →ₗ[ℂ] _) = pgTildeX 1 1 3 3 (1, 2) * (pgTildeZ 1 1 (1, 2) * pgTildeZ 1 1 (1, 2)) *
          pgTildeX 1 1 3 3 (1, 2) := by rw [pgTildeZ_mul_self, mul_one, pgTildeX_mul_self]
      _ = pgTildeX 1 1 3 3 (1, 2) * pgTildeZ 1 1 (1, 2) *
          (pgTildeZ 1 1 (1, 2) * pgTildeX 1 1 3 3 (1, 2)) := by simp only [mul_assoc]
      _ = -1 := by rw [hneg, mul_neg, ← mul_assoc, mul_assoc (pgTildeX _ _ _ _ _),
          pgTildeZ_mul_self, mul_one, pgTildeX_mul_self]
  have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) h1
  simp only [one_apply_eq_self, LinearMap.neg_apply, PiLp.neg_apply, ket_apply, ↓reduceIte] at hv
  norm_num at hv

/-- Repaired left-edge defect term in `partGaugedProjHam_plaqSum_decomp` on
`partGaugedSpace 5 5 3 3` (`Qx = 1, Qy = 1, j = 2`). -/
theorem delta_H_QxQy_open_repaired : pgTildeX (Lx := 5) (Ly := 5) 1 1 3 3 (1, 2) *
    pgBoundaryZProd 5 5 1 1 3 3 (1, 2) = pgTildeX 1 1 3 3 (1, 2) *
    pgZ (torusSiteOfNat 5 5 (1, 2)) * pgZ (torusSiteOfNat 5 5 (1, 3)) := by
  rw [pgBoundaryZProd_leftEdge (by omega) (by omega) (by omega) (by omega) (by omega), mul_assoc]
end Erratum8_PartialGaugingLeftEdge

section Erratum9_EtaDualityFusion
private noncomputable def pgStarZ (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Sx]
    [NeZero Sy] (v : ℕ × ℕ) : partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pgTildeZ Qx Qy v * pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
    pgTildeZ Qx Qy (v.1 - 1, v.2 - 1)

private noncomputable def pgHam4 (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Sx]
    [NeZero Sy] (sE : TorusSite Lx Ly → ℂ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, ((1 : ℝ)⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy p *
      pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) + (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy
    Sx Sy, sE q • pgBarePlaquette q) + (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, ((1 : ℝ) : ℂ) •
    pgStarZ Lx Ly Qx Qy Sx Sy v) + (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy,
    ((1 : ℝ) : ℂ) • pgX q)

private lemma pgTerm_ofLp {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Sx]
    [NeZero Sy] (p : ℕ × ℕ) (x y : Fin (Lx * Ly + Sx * Sy) → Bool) :
    ((pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)
      (ket x)).ofLp y = if y = flipSet {pgAncIdx Qx Qy p} x then (∏ i ∈ (natPlaqCorners p ∩
      pgBoundaryVerts Qx Qy Sx Sy).image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)),
      (bitSpin (x i) : ℂ)) * (∏ i ∈ (natPlaqCorners p ∩ pgInteriorVerts Qx Qy Sx Sy).image
      (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)), (bitSpin (x i) : ℂ)) else 0 := by
  rw [mul_apply_eq_comp, pgBoundaryZProd_def, pauliZProd_ket, map_smul, pgTildeX_def,
    mul_apply_eq_comp, pauliZProd_ket, map_smul, pgAncX_def, ← pauliXProd_singleton, pauliXProd_ket,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply]; split_ifs <;> ring

private lemma pgHam4_diag_re {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Sx]
    [NeZero Sy] (sE : TorusSite Lx Ly → ℂ) {x : Fin (Lx * Ly + Sx * Sy) → Bool}
    (hx : ∀ p : ℕ × ℕ, x (pgAncIdx Qx Qy p) = false) : ((pgHam4 Lx Ly Qx Qy Sx Sy sE
      (ket x)).ofLp x).re = (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, (sE q *
      (pgBarePlaquette (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) q (ket x)).ofLp x).re) +
      ((pgInteriorVerts Qx Qy Sx Sy).card : ℝ) := by
  have h1 : (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, (((pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p *
      pgBoundaryZProd Lx Ly Qx Qy Sx Sy p) (ket x)).ofLp x).re) = 0 := Finset.sum_eq_zero fun p _ ↦
    by
    have hne : x ≠ flipSet {pgAncIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p} x :=
      fun h ↦ by
      have hb := congr_fun h (pgAncIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p)
      simp [flipSet_apply, hx] at hb
    rw [pgTerm_ofLp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Complex.zero_re]
  have hs (v : ℕ × ℕ) : ((pgStarZ Lx Ly Qx Qy Sx Sy v (ket x)).ofLp x).re = 1 := by
    simp [pgStarZ, mul_apply_eq_comp, pgTildeZ_def, pgAncZ_def, pauliZOp_ket, hx]
  have h4 : (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, ((pgX (Sx := Sx) (Sy := Sy) q
      (ket x)).ofLp x).re) = 0 := Finset.sum_eq_zero fun q _ ↦ by
    rw [pgX_def, ← pauliXProd_singleton, pauliXProd_ket, ket_apply, ite_eq_right_iff.mpr fun h ↦ by
      have hb := congr_fun h (pgPhysIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) q)
      by_cases hq : x (pgPhysIdx q) = true <;> simp [flipSet_apply, hq] at hb, Complex.zero_re]
  simp only [pgHam4, LinearMap.add_apply, PiLp.add_apply, Complex.add_re, sum_ext_apply_ofLp,
    Complex.re_sum, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one,
    inv_one, one_mul, h1, h4, zero_add, add_zero, hs, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma pgHam4_offdiag {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Sx]
    [NeZero Sy] (sE : TorusSite Lx Ly → ℂ) (p₀ : ℕ × ℕ) (hp₀ : p₀ ∈ pgPlaqSites Qx Qy Sx Sy)
    {x y : Fin (Lx * Ly + Sx * Sy) → Bool} (hxy : x (pgAncIdx Qx Qy p₀) ≠ y (pgAncIdx Qx Qy p₀)) :
    (pgHam4 Lx Ly Qx Qy Sx Sy sE (ket x)).ofLp y = ((pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p₀
      * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p₀) (ket x)).ofLp y := by
  have hne : y ≠ x := fun h ↦ hxy (congr_fun h _).symm
  have h1 : (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, ((pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p *
      pgBoundaryZProd Lx Ly Qx Qy Sx Sy p) (ket x)).ofLp y) = ((pgTildeX (Lx := Lx) (Ly := Ly) Qx
      Qy Sx Sy p₀ * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p₀) (ket x)).ofLp y := by
    refine Finset.sum_eq_single p₀ (fun p hp hp0 ↦ ?_) (fun h ↦ absurd hp₀ h)
    have ha : pgAncIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p₀ ≠
        pgAncIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p :=
      fun h ↦ hp0 (pgAncIdx_injOn (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy hp₀ hp h).symm
    rw [pgTerm_ofLp, ite_eq_right_iff.mpr fun hy ↦ absurd (congr_fun hy (pgAncIdx (Lx := Lx)
      (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p₀)) (by simp [flipSet_apply, ha, hxy.symm])]
  have h2 : (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, sE q * ((pgBarePlaquette
      (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) q) (ket x)).ofLp y) = 0 := Finset.sum_eq_zero
    fun q _ ↦ by simp [pgBarePlaquette_def, pauliZProd_ket, ket_apply, hne]
  have h3 : (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (pgStarZ Lx Ly Qx Qy Sx Sy v (ket x)).ofLp y) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [pgStarZ, mul_apply_eq_comp, pgTildeZ_def, pgAncZ_def,
      pauliZOp_ket, ket_apply, hne]
  have h4 : (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, ((pgX (Lx := Lx) (Ly := Ly)
      (Sx := Sx) (Sy := Sy) q) (ket x)).ofLp y) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [pgX_def, ← pauliXProd_singleton, pauliXProd_ket, ket_apply, ite_eq_right_iff]
    intro h
    exact absurd (congr_fun h (pgAncIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p₀)).symm
      (by simp [flipSet_apply, pgAncIdx_ne_pgPhysIdx, hxy])
  simp only [pgHam4, LinearMap.add_apply, PiLp.add_apply, sum_ext_apply_ofLp, LinearMap.smul_apply,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one, inv_one, one_mul, h1, h2, h3, h4, add_zero]

/-- Counterexample to SM III.C `eqn:EtaDualityFusionOps` col fusion (L3788) on
`partGaugedSpace 7 7 3 2` (`Qx = 2, Qy = 3, i = 3, j = 1, g = 1`). -/
theorem counterexample_eta_col_fusion_L3788 : (2, 2) ∉ pgPlaqSites 2 3 3 2 ∧
    (let lamLiteral := pauliXProd ((Finset.Ioc 1 2).image (fun k ↦ pgPhysIdx (torusSiteOfNat 7 7
        (k, 1)))) * pgAncZ (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 2) 2 3 (2, 2) * pgAncZ 2 3 (3, 2)
    lamLiteral * etaColDefectPartHam 7 7 3 1 2 3 3 2 1 * lamLiteral ≠
      partGaugedProjHam 7 7 2 3 3 2 1) := by
  refine ⟨by simp [pgPlaqSites_def], ?_⟩; intro lamLiteral heq
  let x₀ : Fin (7 * 7 + 3 * 2) → Bool := fun _ ↦ false
  let sx := (Finset.Ioc 1 2).image (fun k ↦ pgPhysIdx (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 2)
    (torusSiteOfNat 7 7 (k, 1))); let x₁ := flipSet sx x₀
  have hsx : sx = {pgPhysIdx (torusSiteOfNat 7 7 (2, 1))} := by simp [sx, show Finset.Ioc 1 2 = {2}
    by decide]
  have hx₁a (p : ℕ × ℕ) : x₁ (pgAncIdx 2 3 p) = false := by
    simp only [x₁, flipSet_apply, hsx, Finset.mem_singleton, x₀]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (pgAncIdx_ne_pgPhysIdx _ _ _ _)
  have hlk : lamLiteral (ket x₀) = ket x₁ := by simp only [lamLiteral, x₁, sx, mul_apply_eq_comp,
    pgAncZ_def, pauliZOp_ket, x₀, bitSpin_false, Complex.ofReal_one, one_smul, pauliXProd_ket]
  have hld (ψ : partGaugedSpace 7 7 3 2) : (lamLiteral ψ).ofLp x₀ = ψ.ofLp x₁ := by
    simp only [lamLiteral, mul_apply_eq_comp, pauliXProd_apply, pgAncZ_def, pauliZOp_apply]
    rw [show (Finset.Ioc 1 2).image _ = sx from rfl, show flipSet sx x₀ = x₁ from rfl, hx₁a, hx₁a]
    simp
  have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ ((T (ket x₀)).ofLp x₀).re) heq
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hld, hlk, etaColDefectPartHam_def,
    partGaugedProjHam_def] at hv
  change ((pgHam4 7 7 2 3 3 2 _ (ket x₁)).ofLp x₁).re =
    ((pgHam4 7 7 2 3 3 2 _ (ket x₀)).ofLp x₀).re at hv
  rw [pgHam4_diag_re _ hx₁a, pgHam4_diag_re _ (fun _ ↦ rfl), show (3 - 1 : ℕ) = 2 from rfl] at hv
  simp only [Complex.ofReal_one, inv_one, one_mul, mul_one, add_left_inj] at hv
  have hle (q : TorusSite 7 7) : ((if q = torusSiteOfNat 7 7 (2, 1) ∨ q = torusSiteOfNat 7 7 (3, 1)
      then (-1 : ℂ) else 1) * (pgBarePlaquette (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 2) q
      (ket x₁)).ofLp x₁).re ≤ ((pgBarePlaquette (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 2) q
      (ket x₀)).ofLp x₀).re := by
    have hp : (∏ p ∈ (plaquetteCorners q).image pgPhysIdx, (bitSpin (x₁ p) : ℝ)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun _ _ ↦ bitSpin_sq _
    simp only [pgBarePlaquette_def, pauliZProd_ket]; rcases sq_eq_one_iff.mp hp with hp1 | hp1 <;>
      split_ifs <;> simp [x₀, ket_apply, ← Complex.ofReal_prod, hp1]
  have h31m : torusSiteOfNat 7 7 (3, 1) ∈ Finset.univ \ pgPlaqTorusSites 7 7 2 3 3 2 := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, pgPlaqTorusSites_def, Finset.mem_image,
      pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico, torusSiteOfNat_def, Prod.mk.injEq,
      true_and]; rintro ⟨⟨_, b⟩, ⟨_, hb, _⟩, _, h2⟩
    have hbv := congr_arg ZMod.val h2; rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt
      (by omega)] at hbv; omega
  have h31l : (((if torusSiteOfNat 7 7 (3, 1) = torusSiteOfNat 7 7 (2, 1) ∨ torusSiteOfNat 7 7
      (3, 1) = torusSiteOfNat 7 7 (3, 1) then (-1 : ℂ) else 1) * (pgBarePlaquette (Lx := 7)
      (Ly := 7) (Sx := 3) (Sy := 2) (torusSiteOfNat 7 7 (3, 1)) (ket x₁)).ofLp x₁).re) <
      ((pgBarePlaquette (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 2) (torusSiteOfNat 7 7 (3, 1))
      (ket x₀)).ofLp x₀).re := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]
    have hprod : (∏ i ∈ (plaquetteCorners (torusSiteOfNat 7 7 (3, 1))).image (pgPhysIdx (Lx := 7)
        (Ly := 7) (Sx := 3) (Sy := 2)), (bitSpin (x₁ i) : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      have hne : pgPhysIdx (Sx := 3) (Sy := 2) p ≠ pgPhysIdx (torusSiteOfNat 7 7 (2, 1)) := by
        intro hpe; have h := pgPhysIdx_inj.mp hpe; rw [mem_plaquetteCorners] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          exact absurd h (by simp only [torusSiteOfNat_def]; decide)
      simp [x₁, hsx, bitFlip_apply, Function.update_of_ne hne, x₀]
    simp [pgBarePlaquette_def, pauliZProd_ket, ← Complex.ofReal_prod, hprod, x₀]
  exact absurd hv (Finset.sum_lt_sum (fun q _ ↦ hle q) ⟨torusSiteOfNat 7 7 (3, 1), h31m, h31l⟩).ne

/-- Repaired vertical fusion $\mathcal{D} \times \eta^{\mathrm{col}} = \mathcal{D}$ on
`partGaugedSpace 7 7 3 2` (`Qx = 2, Qy = 3, i = 3, j = 1, g = 1`). -/
theorem eta_col_fusion_repaired : lambdaEtaColD 7 7 3 1 2 3 3 2 * etaColDefectPartHam 7 7 3 1 2 3
    3 2 1 * lambdaEtaColD 7 7 3 1 2 3 3 2 = partGaugedProjHam 7 7 2 3 3 2 1 :=
  conj_lambdaEtaColD_etaColDefectPartHam (by omega) (by omega) (by omega) (by omega) (by omega) 1

/-- Counterexample to SM III.C `eqn:EtaDualityFusionOps` row fusion (L3787). -/
theorem counterexample_eta_row_fusion_L3787 :
    ((2, 1) ∉ pgPlaqSites 2 3 3 2 ∧ (2, 2) ∉ pgPlaqSites 2 3 3 2) ∧
      (let lamLiteral := pauliXProd ((Finset.Ioc 1 3).image (fun k ↦ pgPhysIdx (torusSiteOfNat 7 7
        (k, 4)))) * pgAncZ (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3) 3 2 (3, 2) * pgAncZ 3 2 (3, 3)
      lamLiteral * etaRowDefectPartHam 7 7 1 4 3 2 3 3 1 * lamLiteral ≠
        partGaugedProjHam 7 7 3 2 3 3 1) := by
  refine ⟨⟨by simp [pgPlaqSites_def], by simp [pgPlaqSites_def]⟩, ?_⟩; intro lamLiteral heq
  let sx := (Finset.Ioc 1 3).image (fun k ↦ pgPhysIdx (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3)
    (torusSiteOfNat 7 7 (k, 4))); let x₀ : Fin (7 * 7 + 3 * 3) → Bool := fun _ ↦ false
  let a32 := pgAncIdx (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3) 3 2 (3, 2)
  let x₁ := flipSet sx x₀; let y₀ := flipSet {a32} x₀; let y₁ := flipSet sx y₀
  have ha32 : a32 ≠ pgAncIdx (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3) 3 2 (3, 3) := fun h ↦
    (by decide : (3, 2) ≠ (3, 3)) (pgAncIdx_injOn 3 2 3 3 (by simp [pgPlaqSites_def]) (by simp
      [pgPlaqSites_def]) h)
  have hnsx (p : ℕ × ℕ) : pgAncIdx (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3) 3 2 p ∉ sx := fun h ↦
    by rcases Finset.mem_image.mp h with ⟨_, _, hk⟩; exact pgAncIdx_ne_pgPhysIdx _ _ _ _ hk.symm
  have hlk : lamLiteral (ket x₀) = ket x₁ := by simp only [lamLiteral, mul_apply_eq_comp,
    pgAncZ_def, pauliZOp_ket, x₀, bitSpin_false, Complex.ofReal_one, one_smul, pauliXProd_ket,
    x₁, sx]
  have hld (ψ : partGaugedSpace 7 7 3 3) : (lamLiteral ψ).ofLp y₀ = -ψ.ofLp y₁ := by
    have h2 : y₁ a32 = true := by dsimp only [y₁]; rw [flipSet_apply, ite_eq_right_iff.mpr
      (fun h ↦ absurd h (hnsx _))]; simp [y₀, bitFlip_apply, x₀]
    have h3 : y₁ (pgAncIdx (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3) 3 2 (3, 3)) = false := by
      dsimp only [y₁]; rw [flipSet_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnsx _))]
      simp [y₀, bitFlip_apply, ha32.symm, x₀]
    simp only [lamLiteral, mul_apply_eq_comp, pauliXProd_apply, pgAncZ_def, pauliZOp_apply]
    rw [show (Finset.Ioc 1 3).image _ = sx from rfl, show flipSet sx y₀ = y₁ from rfl,
      show pgAncIdx 3 2 (3, 2) = a32 from rfl, h2, h3]; simp
  have hx0y : x₀ a32 ≠ y₀ a32 := by simp [x₀, y₀, bitFlip_apply]
  have hx1y : x₁ a32 ≠ y₁ a32 := by
    dsimp only [x₁, y₁]
    rw [flipSet_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hnsx _)), flipSet_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hnsx _))]
    exact hx0y
  have hy1e : y₁ = flipSet {a32} x₁ := by dsimp only [y₁, y₀, x₁]; rw [flipSet_flipSet,
    symmDiff_comm, ← flipSet_flipSet]
  have hx1o (w : ℕ × ℕ) (hw : w ∈ natPlaqCorners (3, 2)) : x₁ (pgPhysW (Lx := 7) (Ly := 7)
      (Sx := 3) (Sy := 3) w) = false := by
    have hnw : pgPhysW (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3) w ∉ sx := by
      intro h; rcases Finset.mem_image.mp h with ⟨k, _, hk2⟩
      have h2 := (Prod.mk.inj (pgPhysIdx_inj.mp hk2)).2
      simp only [natPlaqCorners_def, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact absurd h2 (by simp only [torusSiteOfNat_def, Nat.reduceAdd]; decide)
    simp [x₁, flipSet_apply, hnw, x₀]
  have hv := congr_arg (fun T : _ →ₗ[ℂ] _ ↦ (T (ket x₀)).ofLp y₀) heq
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hld, hlk, etaRowDefectPartHam_def,
    partGaugedProjHam_def] at hv
  change -((pgHam4 7 7 3 2 3 3 _ (ket x₁)).ofLp y₁) = (pgHam4 7 7 3 2 3 3 _ (ket x₀)).ofLp y₀
    at hv; rw [pgHam4_offdiag _ (3, 2) (by simp [pgPlaqSites_def]) hx1y, pgTerm_ofLp,
    ite_eq_left_iff.mpr (fun h ↦ absurd hy1e h), pgHam4_offdiag _ (3, 2) (by simp
    [pgPlaqSites_def]) hx0y, pgTerm_ofLp, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hv
  have hL1 : (∏ i ∈ (natPlaqCorners (3, 2) ∩ pgBoundaryVerts 3 2 3 3).image (pgPhysW (Lx := 7)
      (Ly := 7) (Sx := 3) (Sy := 3)), (bitSpin (x₁ i) : ℂ)) * (∏ i ∈ (natPlaqCorners (3, 2) ∩
      pgInteriorVerts 3 2 3 3).image (pgPhysW (Lx := 7) (Ly := 7) (Sx := 3) (Sy := 3)),
      (bitSpin (x₁ i) : ℂ)) = 1 := by
    have hB : (∏ i ∈ (natPlaqCorners (3, 2) ∩ pgBoundaryVerts 3 2 3 3).image (pgPhysW (Lx := 7)
        (Ly := 7) (Sx := 3) (Sy := 3)), (bitSpin (x₁ i) : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rcases Finset.mem_image.mp hi with ⟨w, hw, rfl⟩
      simp [hx1o w (Finset.mem_inter.mp hw).1]
    have hI : (∏ i ∈ (natPlaqCorners (3, 2) ∩ pgInteriorVerts 3 2 3 3).image (pgPhysW (Lx := 7)
        (Ly := 7) (Sx := 3) (Sy := 3)), (bitSpin (x₁ i) : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rcases Finset.mem_image.mp hi with ⟨w, hw, rfl⟩
      simp [hx1o w (Finset.mem_inter.mp hw).1]
    rw [hB, hI, mul_one]
  simp only [x₀, bitSpin_false, Complex.ofReal_one, Finset.prod_const_one, mul_one] at hv
  rw [hL1] at hv; norm_num at hv

/-- Repaired horizontal fusion $\mathcal{D} \times \eta^{\mathrm{row}} = \mathcal{D}$ on
`partGaugedSpace 7 7 3 2` (`Qx = 2, Qy = 3, i = 1, j = 4, g = 1`). -/
theorem eta_row_fusion_repaired : lambdaEtaRowD 7 7 1 4 2 3 3 2 * etaRowDefectPartHam 7 7 1 4 2 3
    3 2 1 * lambdaEtaRowD 7 7 1 4 2 3 3 2 = partGaugedProjHam 7 7 2 3 3 2 1 :=
  conj_lambdaEtaRowD_etaRowDefectPartHam (by omega) (by omega) (by omega) (by omega) (by omega) 1
end Erratum9_EtaDualityFusion

section Erratum10_CylinderPartialGauging
private lemma cylPgAncX_comm_lpZ (s : Finset (CylPgSite 5 3))
    (hs : Sum.inr (⟨2, by omega⟩, (0 : ℤ)) ∉ s) : lpPauliXProdOp {Sum.inr (⟨2, by omega⟩, (0 :
    ℤ))} * lpPauliZProdOp s = lpPauliZProdOp s * lpPauliXProdOp {Sum.inr (⟨2, by omega⟩, (0 : ℤ))}
    := by rw [lpPauliXProdOp_mul_lpPauliZProdOp_comm, Finset.singleton_inter_of_notMem hs,
  Finset.card_empty, pow_zero, one_smul]

private lemma lpZProd_pair_mul_two {a b c d : CylPgSite 5 3} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lpPauliZProdOp {a, b} * lpPauliZOp c * lpPauliZOp d = lpPauliZProdOp {a, b, c, d} := by
  rw [← lpPauliZProdOp_singleton c, ← lpPauliZProdOp_singleton d, lpPauliZProdOp_mul,
    lpPauliZProdOp_mul]; congr 1; ext s; by_cases ha : s = a <;> by_cases hb : s = b <;>
    by_cases hc : s = c <;> by_cases hd : s = d <;> simp_all [Finset.mem_symmDiff]

private lemma cylPgTilX_2_0 : cylPgTilX (Lx := 5) (Sx := 3) 2 (by omega) 0 = lpPauliXProdOp
    {Sum.inr (⟨2, by omega⟩, (0 : ℤ))} * lpPauliZProdOp {Sum.inl (2, 0), Sum.inl (2, 1)} := by
  rw [cylPgTilX_def, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    show ((3 - 1 : ℕ) : ZMod 5) = 2 by decide, cylPgZ_def, cylPgZ_def, cylPgAncX_def,
    ← lpPauliXProdOp_singleton, ← lpPauliZProdOp_singleton, ← lpPauliZProdOp_singleton,
    lpPauliZProdOp_mul, show ((0 : ℤ) + 1) = 1 from rfl, (Finset.disjoint_singleton_right.mpr
      (by simp)).symmDiff_eq_sup, cylPgAncX_comm_lpZ _ (by simp)]; rfl

/-- Counterexample to SM III.D `eqn:gauge_invariant_matter_fields_xm_cyl_p.g` (L3938) on
`cylPgSpace 5 3`. -/
theorem counterexample_cyl_pg_right_matter_L3938 : (¬ ∃ s : Fin 3, s.val = 3) ∧
    cylPgBarePlaquette (Lx := 5) (Sx := 3) (2, 0) * cylPgAncX (⟨2, by omega⟩, 0) = cylPgTilX
      (Lx := 5) (Sx := 3) 2 (by omega) 0 * cylPgZ (Lx := 5) (Sx := 3) (3, 1) * cylPgZ (Lx := 5)
      (Sx := 3) (3, 0) ∧ (cylPgZ (Lx := 5) (Sx := 3) (3, 0) * cylPgZ (Lx := 5) (Sx := 3) (3, 1) *
      cylPgAncX (⟨2, by omega⟩, 0)) * cylPgZ (Lx := 5) (Sx := 3) (3, 1) * cylPgZ (Lx := 5)
      (Sx := 3) (3, 0) ≠ cylPgBarePlaquette (Lx := 5) (Sx := 3) (2, 0) * cylPgAncX (⟨2, by omega⟩,
      0) := by
  let a : CylPgSite 5 3 := Sum.inr (⟨2, by omega⟩, (0 : ℤ))
  have h23 : (2 : ZMod 5) ≠ 3 := by decide
  have h10 : (1 : ℤ) ≠ 0 := by decide
  have hrhs : cylPgBarePlaquette (Lx := 5) (Sx := 3) (2, 0) * cylPgAncX (⟨2, by omega⟩, 0) =
      lpPauliXProdOp {a} * lpPauliZProdOp (cylPgPlaqSupport (2, 0)) := by
    rw [cylPgBarePlaquette_def, cylPgAncX_def, ← lpPauliXProdOp_singleton,
      ← cylPgAncX_comm_lpZ _ (by simp [cylPgPlaqSupport_def])]
  refine ⟨fun ⟨s, hs⟩ ↦ by omega, ?_, ?_⟩
  · rw [hrhs, cylPgTilX_2_0, cylPgZ_def, cylPgZ_def, mul_assoc, mul_assoc (lpPauliXProdOp _),
      ← mul_assoc (lpPauliZProdOp _), lpZProd_pair_mul_two (by simp [h23]) (by simp [h23])
        (by simp [h23]) (by simp [h23]) (by simp [h10])]
    congr 2; ext s; simp only [cylPgPlaqSupport_def, Prod.mk_add_mk, add_zero,
      show (2 : ZMod 5) + 1 = 3 by decide, Finset.mem_insert, Finset.mem_singleton]; tauto
  · intro heq; have hc : (cylPgZ (Lx := 5) (Sx := 3) (3, 0) * cylPgZ (Lx := 5) (Sx := 3) (3, 1) *
        cylPgAncX (⟨2, by omega⟩, 0)) * cylPgZ (Lx := 5) (Sx := 3) (3, 1) * cylPgZ (Lx := 5)
        (Sx := 3) (3, 0) = lpPauliXProdOp {a} * lpPauliZProdOp ∅ := by
      simp only [cylPgZ_def, cylPgAncX_def, ← lpPauliXProdOp_singleton, ← lpPauliZProdOp_singleton,
        lpPauliZProdOp_mul]
      rw [show Sum.inr (⟨2, by omega⟩, (0 : ℤ)) = a from rfl, mul_assoc (_ * lpPauliXProdOp {a}),
        lpPauliZProdOp_mul, mul_assoc (lpPauliZProdOp _), cylPgAncX_comm_lpZ _ (by simp
        [Finset.mem_symmDiff]), ← mul_assoc, lpPauliZProdOp_mul, ← cylPgAncX_comm_lpZ _ (by simp
        [Finset.mem_symmDiff]), symmDiff_comm {Sum.inl ((3 : ZMod 5), (1 : ℤ))}, symmDiff_self,
        Finset.bot_eq_empty]
    rw [hc, hrhs] at heq
    have hm : (Sum.inl ((2 : ZMod 5), (0 : ℤ)) : CylPgSite 5 3) ∈ (∅ : Finset (CylPgSite 5 3)) :=
      by rw [(lpPauliWord_inj heq).2]; simp [cylPgPlaqSupport_def]
    simp at hm

/-- Counterexample to SM III.D `eqn:defect_terms_xm_cyl_LEFT_RIGHT` (L3954) on `cylPgSpace 5 3`. -/
theorem counterexample_cyl_pg_DL_defect_L3954 : Unitary.conjStarAlgAut ℂ (cylPgSpace 5 3 →L[ℂ]
    cylPgSpace 5 3) (cylPgUFlipLR 4) (cylPgTilX 2 (by omega) 0 * cylPgZ (3, 0) * cylPgZ (3, -1))
    ≠ cylPgTilX 2 (by omega) 0 := by
  let f : ℤ → CylPgSite 5 3 := fun y ↦ Sum.inr (⟨2, by omega⟩, y)
  let gc : ℤ → CylPgSite 5 3 := fun y ↦ Sum.inl ((3 : ZMod 5), y)
  have h23 : (2 : ZMod 5) ≠ 3 := by decide
  have h01 : (0 : ℤ) ≠ -1 := by decide
  have hlhs : cylPgTilX (Lx := 5) (Sx := 3) 2 (by omega) 0 * cylPgZ (3, 0) * cylPgZ (3, -1) =
      lpPauliXProdOp {f 0} * lpPauliZProdOp {Sum.inl (2, 0), Sum.inl (2, 1), Sum.inl (3, 0),
        Sum.inl (3, -1)} := by rw [cylPgTilX_2_0, cylPgZ_def, cylPgZ_def, mul_assoc, mul_assoc
    (lpPauliXProdOp _), ← mul_assoc (lpPauliZProdOp _), lpZProd_pair_mul_two (by simp [h23])
    (by simp [h23]) (by simp [h23]) (by simp [h23]) (by simp [h01])]
  rw [hlhs, cylPgUFlipLR_def, show (⟨3 - 1, _⟩ : Fin 3) = ⟨2, by omega⟩ from rfl,
    show ((3 : ℕ) : ZMod 5) = 3 by decide, ← insert_empty_eq (f 0)]
  change Unitary.conjStarAlgAut ℂ _ (lpCzProd (lpShiftCzEdges 4 f gc)) _ ≠ _
  rw [conjStarAlgAut_lpShiftCz_left f gc (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2)
    (fun _ _ ↦ by simp [f, gc]) (mem_lpWindow.mpr ⟨by omega, by omega⟩) (by simp) (by simp),
    insert_empty_eq, cylPgTilX_2_0]
  intro heq; have hsz := (lpPauliWord_inj heq).2
  have hm : Sum.inl ((3 : ZMod 5), (-1 : ℤ)) ∈ symmDiff ({Sum.inl (2, 0), Sum.inl (2, 1),
      Sum.inl (3, 0), Sum.inl (3, -1)} : Finset (CylPgSite 5 3)) {gc 0, gc (0 + 1)} := by
    simp only [Finset.mem_symmDiff, gc, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Prod.mk.injEq]; decide
  rw [hsz] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Prod.mk.injEq] at hm; exact absurd hm (by decide)

/-- Repaired left–right cylinder flip identity on `cylPgSpace 5 3` (`N = 4, R = 3, g = 1`). -/
theorem cyl_pg_DL_defect_repaired : Unitary.conjStarAlgAut ℂ (cylPgSpace 5 3 →L[ℂ] cylPgSpace 5 3)
    (cylPgUFlipLR 4) (cylHamDR0DLSx 3 1) = cylHamDR0DRSxHalf 3 1 :=
  conjStarAlgAut_cylPgUFlipLR_cylHamDR0DLSx (Lx := 5) (Sx := 3) (by omega) (by omega) (by omega) 1
end Erratum10_CylinderPartialGauging

end Papers.arxiv_2512_21436
