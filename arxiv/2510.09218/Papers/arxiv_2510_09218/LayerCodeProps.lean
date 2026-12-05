module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.LayerCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Exact Logical Dimension and 3D Constant-Weight Locality of Layer Codes

This module proves the core structural properties of the 3D extended Layer Code
`layerCode C coords`: exact preservation of the number of logical qubits (`k_LC = k_in`),
the cleaned $X$-stabilizer membership characterization used in the Concatenated Matching
Decoder, constant check weights (`≤ 6`), constant qubit degrees (`≤ 4` per sector), and exact
check-count formulas (`N = Θ(L^3)`).

## Main results

* `Papers.arxiv_2510_09218.layerCode_mem_generatedBy_hX_of_blue_zero`: exact $X$-stabilizer
  membership on blue-cleaned errors in terms of grey logical $X$-sectors.
* `Papers.arxiv_2510_09218.layerCode_numLogicalQubits`: exact logical qubit preservation
  `(layerCode C coords).toStabilizerCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits`.
* `Papers.arxiv_2510_09218.layerCode_xCheckWeight_le_six`,
  `Papers.arxiv_2510_09218.layerCode_zCheckWeight_le_six`,
  `Papers.arxiv_2510_09218.layerCode_xCheckDegree_le_four`,
  `Papers.arxiv_2510_09218.layerCode_zCheckDegree_le_four`: 3D LDPC locality bounds.
* `Papers.arxiv_2510_09218.layerCode_card_checks_eq`: exact check count.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding
open QuantumCoding.CSSCode (repetitionParityCheck)

private lemma zmod2_add_self'' (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-! ### 1. Exact $X$-Stabilizer Membership and Logical Dimension Preservation -/

section Homology

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
  {Lx Ly Lz : ℕ}

/-- Exact $X$-stabilizer characterization on cleaned errors `(0, eG, eR)` with zero Layer Code
$Z$-syndrome: such an error lies in `(layerCode C coords).hX.generatedBy` iff its vector of
grey logical $X$-sectors lies in `C.hX.generatedBy`. -/
theorem layerCode_mem_generatedBy_hX_of_blue_zero (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    {e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2}
    (hZ : (layerCode C coords).hZ *ᵥ e = 0) (hB : bluePart e = 0) :
    e ∈ (layerCode C coords).hX.generatedBy ↔
      (fun q ↦ greyLogicalXParity (fun j ↦ greyPart e (q, j))) ∈ C.hX.generatedBy := by
  have hGker : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ greyPart e (q, j)) = 0 := by
    intro q
    ext p
    have h := congrFun hZ (.grey (q, p))
    rw [layerHZ_mulVec_grey, hB, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h
    exact h
  constructor
  · intro he
    obtain ⟨u, hu⟩ := Matrix.mem_generatedBy_iff.mp he
    have huB_const : ∀ a x y, bluePart u (a, (x, y)) = bluePart u (a, (0, 0)) := by
      intro a
      refine (blueLayerCode_vecMul_hX_eq_zero_iff Lx Ly (fun i ↦ bluePart u (a, i))).mp ?_
      funext q
      have h := congrFun hu (.blue (a, q))
      rw [layerHX_vecMul_blue] at h
      have h0 : e (.blue (a, q)) = 0 := congrFun hB (a, q)
      rw [h, h0]; rfl
    let α : rowX → ZMod 2 := fun a ↦ bluePart u (a, (0, 0))
    rw [Matrix.mem_generatedBy_iff]
    refine ⟨α, funext fun q ↦ ?_⟩
    have hq_eq : (fun j ↦ greyPart e (q, j)) =
        (fun j ↦ ((fun p : rowX × BlueXCheck Lx Ly ↦ α p.1) ᵥ* layerABG C coords) (q, j)) +
        ((fun i ↦ greyPart u (q, i)) ᵥ* (greyLayerCode Lx Lz).hX) := by
      funext j
      have h := congrFun hu (.grey (q, j))
      rw [layerHX_vecMul_grey] at h
      have huB_eq : bluePart u = fun p ↦ α p.1 := funext fun ⟨a, x, y⟩ ↦ huB_const a x y
      rw [huB_eq] at h
      exact h.symm
    rw [hq_eq, greyLogicalXParity_add, greyLogicalXParity_vecMul_layerABG_const]
    have hst :
        greyLogicalXParity ((fun i ↦ greyPart u (q, i)) ᵥ* (greyLayerCode Lx Lz).hX) = 0 := by
      rw [greyLogicalXParity_eq]
      exact greyLayerCode_slice_parity_vecMul_hX Lx Lz _ 0
    rw [hst, add_zero]
  · intro hx
    obtain ⟨α, hα⟩ := Matrix.mem_generatedBy_iff.mp hx
    let uB : rowX × BlueXCheck Lx Ly → ZMod 2 := fun p ↦ α p.1
    let u₀ : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2 := mkThree uB 0 0
    have hu₀_B : ∀ a q, (u₀ ᵥ* (layerCode C coords).hX) (.blue (a, q)) = 0 := by
      intro a q
      rw [layerHX_vecMul_blue]
      have hconst := (blueLayerCode_vecMul_hX_eq_zero_iff Lx Ly (fun _ ↦ α a)).mpr
        (fun _ _ ↦ rfl)
      exact congrFun hconst q
    let e₁ := e + u₀ ᵥ* (layerCode C coords).hX
    have he₁_Z : (layerCode C coords).hZ *ᵥ e₁ = 0 := by
      rw [Matrix.mulVec_add, hZ, zero_add]
      have horth : (layerCode C coords).hZ * (layerCode C coords).hXᵀ = 0 := by
        simpa using (layerCode C coords).swapXZ.orth
      exact Matrix.mem_checkedBy_iff.mp
        ((Matrix.generatedBy_le_checkedBy_iff.mpr horth)
          (Matrix.mem_generatedBy_iff.mpr ⟨u₀, rfl⟩))
    have he₁_B : bluePart e₁ = 0 := by
      funext ⟨a, q⟩
      change e (.blue (a, q)) + (u₀ ᵥ* (layerCode C coords).hX) (.blue (a, q)) = 0
      have h0 : e (.blue (a, q)) = 0 := congrFun hB (a, q)
      rw [h0, hu₀_B, add_zero]
    have he₁_Gker : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ greyPart e₁ (q, j)) = 0 := by
      intro q
      ext p
      have h := congrFun he₁_Z (.grey (q, p))
      rw [layerHZ_mulVec_grey, he₁_B, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h
      exact h
    have he₁_Gpar : ∀ q : Q, greyLogicalXParity (fun j ↦ greyPart e₁ (q, j)) = 0 := by
      intro q
      have hq' : (fun j ↦ greyPart e₁ (q, j)) =
          (fun j ↦ greyPart e (q, j)) +
          (fun j ↦ (uB ᵥ* layerABG C coords) (q, j)) := by
        funext j
        change greyPart e (q, j) + (u₀ ᵥ* (layerCode C coords).hX) (.grey (q, j)) = _
        rw [layerHX_vecMul_grey]
        have hu0B : bluePart u₀ = uB := rfl
        have hu0G : (fun i ↦ greyPart u₀ (q, i)) = 0 := rfl
        rw [hu0B, hu0G, Matrix.zero_vecMul, Pi.zero_apply, add_zero]; rfl
      rw [hq', greyLogicalXParity_add, greyLogicalXParity_vecMul_layerABG_const, hα,
        zmod2_add_self'']
    have he₁_Gmem : ∀ q : Q,
        (fun j ↦ greyPart e₁ (q, j)) ∈ (greyLayerCode Lx Lz).hX.generatedBy :=
      fun q ↦ (greyLayerCode_ker_hZ_mem_generatedBy_iff (he₁_Gker q)).mpr (he₁_Gpar q)
    choose uG huG using fun q ↦ Matrix.mem_generatedBy_iff.mp (he₁_Gmem q)
    let u₁ : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2 := mkThree 0 (fun p ↦ uG p.1 p.2) 0
    let e₂ := e₁ + u₁ ᵥ* (layerCode C coords).hX
    have he₂_Z : (layerCode C coords).hZ *ᵥ e₂ = 0 := by
      rw [Matrix.mulVec_add, he₁_Z, zero_add]
      have horth : (layerCode C coords).hZ * (layerCode C coords).hXᵀ = 0 := by
        simpa using (layerCode C coords).swapXZ.orth
      exact Matrix.mem_checkedBy_iff.mp
        ((Matrix.generatedBy_le_checkedBy_iff.mpr horth)
          (Matrix.mem_generatedBy_iff.mpr ⟨u₁, rfl⟩))
    have he₂_B : bluePart e₂ = 0 := by
      funext ⟨a, q⟩
      change bluePart e₁ (a, q) + (u₁ ᵥ* (layerCode C coords).hX) (.blue (a, q)) = 0
      rw [congrFun he₁_B (a, q), layerHX_vecMul_blue]
      have hu1B : (fun i ↦ bluePart u₁ (a, i)) = 0 := rfl
      rw [hu1B, Matrix.zero_vecMul, Pi.zero_apply, Pi.zero_apply, add_zero]
    have he₂_G : greyPart e₂ = 0 := by
      funext ⟨q, j⟩
      change greyPart e₁ (q, j) + (u₁ ᵥ* (layerCode C coords).hX) (.grey (q, j)) = 0
      rw [layerHX_vecMul_grey]
      have hu1B : bluePart u₁ = 0 := rfl
      rw [hu1B, Matrix.zero_vecMul, Pi.zero_apply, zero_add]
      have hgj := congrFun (huG q) j
      change greyPart e₁ (q, j) + (uG q ᵥ* (greyLayerCode Lx Lz).hX) j = 0
      rw [hgj, zmod2_add_self'']
    have he₂_Rmem : ∀ b : rowZ,
        (fun j ↦ redPart e₂ (b, j)) ∈ (redLayerCode Ly Lz).hX.generatedBy := by
      intro b
      rw [← redLayerCode_ker_hZ_iff]
      ext p
      have h := congrFun he₂_Z (.red (b, p))
      rw [layerHZ_mulVec_red, he₂_B, he₂_G, Matrix.mulVec_zero, Matrix.mulVec_zero,
        Pi.zero_apply, Pi.zero_apply, zero_add, zero_add] at h
      exact h
    choose uR huR using fun b ↦ Matrix.mem_generatedBy_iff.mp (he₂_Rmem b)
    let u₂ : LayerXCheck rowX Q rowZ Lx Ly Lz → ZMod 2 := mkThree 0 0 (fun p ↦ uR p.1 p.2)
    have he₂_eq : e₂ = u₂ ᵥ* (layerCode C coords).hX := by
      funext x
      rcases x with ⟨a, q⟩ | ⟨q, j⟩ | ⟨b, j⟩
      · rw [layerHX_vecMul_blue]
        have h0 : e₂ (.blue (a, q)) = 0 := congrFun he₂_B (a, q)
        have hu2B : (fun i ↦ bluePart u₂ (a, i)) = 0 := rfl
        rw [h0, hu2B, Matrix.zero_vecMul, Pi.zero_apply]
      · rw [layerHX_vecMul_grey]
        have h0 : e₂ (.grey (q, j)) = 0 := congrFun he₂_G (q, j)
        have hu2B : bluePart u₂ = 0 := rfl
        have hu2G : (fun i ↦ greyPart u₂ (q, i)) = 0 := rfl
        rw [h0, hu2B, hu2G, Matrix.zero_vecMul, Matrix.zero_vecMul, Pi.zero_apply, Pi.zero_apply,
          add_zero]
      · rw [layerHX_vecMul_red]
        have hu2B : bluePart u₂ = 0 := rfl
        have hu2G : greyPart u₂ = 0 := rfl
        rw [hu2B, hu2G, Matrix.zero_vecMul, Matrix.zero_vecMul, Pi.zero_apply,
          zero_add, zero_add]
        exact (congrFun (huR b) j).symm
    have he_eq : e = (u₀ + u₁ + u₂) ᵥ* (layerCode C coords).hX := by
      rw [Matrix.add_vecMul, Matrix.add_vecMul, ← he₂_eq]
      funext x
      simp only [e₂, e₁, Pi.add_apply]
      set v₀ := (u₀ ᵥ* (layerCode C coords).hX) x
      set v₁ := (u₁ ᵥ* (layerCode C coords).hX) x
      calc
        e x = e x + (v₀ + v₀) + (v₁ + v₁) := by
          rw [zmod2_add_self'', zmod2_add_self'', add_zero, add_zero]
        _ = v₀ + v₁ + (e x + v₀ + v₁) := by ring
    exact Matrix.mem_generatedBy_iff.mpr ⟨u₀ + u₁ + u₂, he_eq.symm⟩

private lemma finrank_quot_ker_hZ_eq_numLogicalQubits {rX rZ ι : Type*}
    [Fintype rX] [Fintype rZ] [Fintype ι] [DecidableEq ι] (D : CSSCode rX rZ ι) :
    Module.finrank (ZMod 2)
      (D.hZ.checkedBy ⧸ (D.hX.generatedBy.comap D.hZ.checkedBy.subtype)) =
      D.toStabilizerCode.numLogicalQubits := by
  have hle : D.hX.generatedBy ≤ D.hZ.checkedBy := by
    have horth : D.hZ * D.hXᵀ = 0 := by simpa using D.swapXZ.orth
    exact Matrix.generatedBy_le_checkedBy_iff.mpr horth
  have hadd := Submodule.finrank_quotient_add_finrank
    (D.hX.generatedBy.comap D.hZ.checkedBy.subtype)
  have hcomap : Module.finrank (ZMod 2) (D.hX.generatedBy.comap D.hZ.checkedBy.subtype) =
      D.hX.rank := by
    have hmap : (D.hX.generatedBy.comap D.hZ.checkedBy.subtype).map D.hZ.checkedBy.subtype =
        D.hX.generatedBy := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    rw [← Submodule.finrank_map_subtype_eq D.hZ.checkedBy
      (D.hX.generatedBy.comap D.hZ.checkedBy.subtype), hmap, Matrix.finrank_generatedBy]
  rw [hcomap, Matrix.finrank_checkedBy] at hadd
  rw [D.numLogicalQubits_toStabilizerCode]
  omega

/-- **Exact Logical Dimension Preservation**: the 3D extended Layer Code has the exact same
number of logical qubits as its input CSS code `C`: `k_LC = k_in`. -/
theorem layerCode_numLogicalQubits (C : CSSCode rowX rowZ Q)
    (coords : LayerCoords rowX Q rowZ Lx Ly Lz) :
    (layerCode C coords).toStabilizerCode.numLogicalQubits =
      C.toStabilizerCode.numLogicalQubits := by
  rw [← finrank_quot_ker_hZ_eq_numLogicalQubits (layerCode C coords),
    ← finrank_quot_ker_hZ_eq_numLogicalQubits C]
  let W_in := C.hX.generatedBy.comap C.hZ.checkedBy.subtype
  let W_LC := (layerCode C coords).hX.generatedBy.comap (layerCode C coords).hZ.checkedBy.subtype
  let uBSection : (rowX × BlueQubit Lx Ly → ZMod 2) →ₗ[ZMod 2] (rowX × BlueXCheck Lx Ly → ZMod 2) :=
    { toFun := fun eB p ↦
        (∑ x ∈ Finset.univ.filter fun x : Fin Lx ↦ x.1 < p.2.1.1, eB (p.1, .inr (x, 0))) +
          (∑ y ∈ Finset.univ.filter fun y : Fin Ly ↦ y.1 < p.2.2.1, eB (p.1, .inl (p.2.1, y)))
      map_add' := fun f g ↦ by
        funext p
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c f ↦ by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  have huBSection_spec : ∀ e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2,
      (layerCode C coords).hZ *ᵥ e = 0 →
      ∀ a q, (mkThree (uBSection (bluePart e)) 0 0 ᵥ* (layerCode C coords).hX) (.blue (a, q)) =
        bluePart e (a, q) := by
    intro e he a q
    rw [layerHX_vecMul_blue]
    have hB : (blueLayerCode Lx Ly).hZ *ᵥ (fun j ↦ bluePart e (a, j)) = 0 := by
      ext p
      have h := congrFun he (.blue (a, p))
      rw [layerHZ_mulVec_blue] at h
      exact h
    have he_mem := (blueLayerCode_ker_hZ_iff Lx Ly (fun j ↦ bluePart e (a, j))).mp hB
    obtain ⟨u', hu'⟩ := Matrix.mem_generatedBy_iff.mp he_mem
    have hsec : ∀ p : BlueXCheck Lx Ly,
        uBSection (bluePart e) (a, p) = u' p + u' (0, 0) := by
      intro ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩
      simp only [uBSection, LinearMap.coe_mk, AddHom.coe_mk]
      have hrow :
          (∑ x ∈ Finset.univ.filter fun x : Fin Lx ↦ x.1 < kx, bluePart e (a, .inr (x, 0))) =
            u' (⟨kx, hkx⟩, 0) + u' (0, 0) := by
        induction kx with
        | zero =>
          have hlt0 : ∀ x : Fin Lx, ¬ x.1 < 0 := fun _ ↦ Nat.not_lt_zero _
          simp only [hlt0, Finset.filter_false, Finset.sum_empty]
          exact (zmod2_add_self'' _).symm
        | succ k ih =>
          let xk : Fin Lx := ⟨k, by omega⟩
          have hsplit :
              (Finset.univ.filter fun x : Fin Lx ↦ x.1 < k + 1) =
                insert xk (Finset.univ.filter fun x : Fin Lx ↦ x.1 < k) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, xk]
            omega
          have hnot : xk ∉ Finset.univ.filter fun x : Fin Lx ↦ x.1 < k := by simp [xk]
          rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
          have hstep := congrFun hu' (.inr (xk, 0))
          rw [blueLayerCode_vecMul_hX_inr] at hstep
          rw [← hstep]
          have hcast : xk.castSucc = ⟨k, by omega⟩ := rfl
          have hsucc : xk.succ = ⟨k + 1, hkx⟩ := rfl
          rw [hcast, hsucc]
          calc
            u' (⟨k, by omega⟩, 0) + u' (⟨k + 1, hkx⟩, 0) + (u' (⟨k, by omega⟩, 0) + u' (0, 0))
              = (u' (⟨k, by omega⟩, 0) + u' (⟨k, by omega⟩, 0)) +
                  (u' (⟨k + 1, hkx⟩, 0) + u' (0, 0)) := by ring
            _ = u' (⟨k + 1, hkx⟩, 0) + u' (0, 0) := by rw [zmod2_add_self'', zero_add]
      have hcol :
          (∑ y ∈ Finset.univ.filter fun y : Fin Ly ↦ y.1 < ky,
            bluePart e (a, .inl (⟨kx, hkx⟩, y))) =
            u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (⟨kx, hkx⟩, 0) := by
        induction ky with
        | zero =>
          have hlt0 : ∀ y : Fin Ly, ¬ y.1 < 0 := fun _ ↦ Nat.not_lt_zero _
          simp only [hlt0, Finset.filter_false, Finset.sum_empty]
          exact (zmod2_add_self'' _).symm
        | succ k ih =>
          let yk : Fin Ly := ⟨k, by omega⟩
          have hsplit :
              (Finset.univ.filter fun y : Fin Ly ↦ y.1 < k + 1) =
                insert yk (Finset.univ.filter fun y : Fin Ly ↦ y.1 < k) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, yk]
            omega
          have hnot : yk ∉ Finset.univ.filter fun y : Fin Ly ↦ y.1 < k := by simp [yk]
          rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
          have hstep := congrFun hu' (.inl (⟨kx, hkx⟩, yk))
          rw [blueLayerCode_vecMul_hX_inl] at hstep
          rw [← hstep]
          have hcast : yk.castSucc = ⟨k, by omega⟩ := rfl
          have hsucc : yk.succ = ⟨k + 1, hky⟩ := rfl
          rw [hcast, hsucc]
          calc
            u' (⟨kx, hkx⟩, ⟨k, by omega⟩) + u' (⟨kx, hkx⟩, ⟨k + 1, hky⟩) +
                (u' (⟨kx, hkx⟩, ⟨k, by omega⟩) + u' (⟨kx, hkx⟩, 0))
              = (u' (⟨kx, hkx⟩, ⟨k, by omega⟩) + u' (⟨kx, hkx⟩, ⟨k, by omega⟩)) +
                  (u' (⟨kx, hkx⟩, ⟨k + 1, hky⟩) + u' (⟨kx, hkx⟩, 0)) := by ring
            _ = u' (⟨kx, hkx⟩, ⟨k + 1, hky⟩) + u' (⟨kx, hkx⟩, 0) := by
                rw [zmod2_add_self'', zero_add]
      rw [hrow, hcol]
      calc
        u' (⟨kx, hkx⟩, 0) + u' (0, 0) + (u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (⟨kx, hkx⟩, 0))
          = (u' (⟨kx, hkx⟩, 0) + u' (⟨kx, hkx⟩, 0)) +
              (u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (0, 0)) := by ring
        _ = u' (⟨kx, hkx⟩, ⟨ky, hky⟩) + u' (0, 0) := by rw [zmod2_add_self'', zero_add]
    have hdiff : (fun p ↦ bluePart (mkThree (uBSection (bluePart e))
        (0 : Q × GreyXCheck Lx Lz → ZMod 2) (0 : rowZ × RedXCheck Ly Lz → ZMod 2)) (a, p)) =
        u' + fun _ ↦ u' (0, 0) := funext hsec
    rw [hdiff, Matrix.add_vecMul, Pi.add_apply]
    have hconst := (blueLayerCode_vecMul_hX_eq_zero_iff Lx Ly (fun _ ↦ u' (0, 0))).mpr
      (fun _ _ ↦ rfl)
    rw [congrFun hconst q, Pi.zero_apply, add_zero]
    exact congrFun hu' q
  let clean : (layerCode C coords).hZ.checkedBy →ₗ[ZMod 2] (layerCode C coords).hZ.checkedBy :=
    { toFun := fun e ↦
        ⟨e.1 + mkThree (uBSection (bluePart e.1)) 0 0 ᵥ* (layerCode C coords).hX, by
          rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_add,
            Matrix.mem_checkedBy_iff.mp e.2, zero_add]
          have horth : (layerCode C coords).hZ * (layerCode C coords).hXᵀ = 0 := by
            simpa using (layerCode C coords).swapXZ.orth
          exact Matrix.mem_checkedBy_iff.mp
            ((Matrix.generatedBy_le_checkedBy_iff.mpr horth)
              (Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩))⟩
      map_add' := fun e₁ e₂ ↦ by
        ext x
        have hmk : mkThree (uBSection (bluePart (e₁.1 + e₂.1))) (0 : Q × GreyXCheck Lx Lz → ZMod 2)
              (0 : rowZ × RedXCheck Ly Lz → ZMod 2) =
            mkThree (uBSection (bluePart e₁.1)) 0 0 +
              mkThree (uBSection (bluePart e₂.1)) 0 0 := by
          funext y
          rcases y with a | b | c
          · exact congrFun (uBSection.map_add (bluePart e₁.1) (bluePart e₂.1)) a
          · simp
          · simp
        change (e₁.1 + e₂.1) x +
            (mkThree (uBSection (bluePart (e₁.1 + e₂.1))) 0 0 ᵥ* (layerCode C coords).hX) x =
          (e₁.1 x + (mkThree (uBSection (bluePart e₁.1)) 0 0 ᵥ* (layerCode C coords).hX) x) +
          (e₂.1 x + (mkThree (uBSection (bluePart e₂.1)) 0 0 ᵥ* (layerCode C coords).hX) x)
        rw [hmk, Matrix.add_vecMul]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c e ↦ by
        ext x
        have hmk : mkThree (uBSection (bluePart (c • e.1))) (0 : Q × GreyXCheck Lx Lz → ZMod 2)
              (0 : rowZ × RedXCheck Ly Lz → ZMod 2) =
            c • mkThree (uBSection (bluePart e.1)) 0 0 := by
          funext y
          rcases y with a | b | c'
          · exact congrFun (uBSection.map_smul c (bluePart e.1)) a
          · simp
          · simp
        change (c • e.1) x +
            (mkThree (uBSection (bluePart (c • e.1))) 0 0 ᵥ* (layerCode C coords).hX) x =
          c • (e.1 x + (mkThree (uBSection (bluePart e.1)) 0 0 ᵥ* (layerCode C coords).hX) x)
        rw [hmk, Matrix.smul_vecMul]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have hclean_B : ∀ e : (layerCode C coords).hZ.checkedBy, bluePart (clean e).1 = 0 := by
    intro e
    funext ⟨a, q⟩
    change e.1 (.blue (a, q)) +
      (mkThree (uBSection (bluePart e.1)) 0 0 ᵥ* (layerCode C coords).hX) (.blue (a, q)) = 0
    rw [huBSection_spec e.1 (Matrix.mem_checkedBy_iff.mp e.2) a q]
    exact zmod2_add_self'' _
  have hclean_Gker : ∀ e : (layerCode C coords).hZ.checkedBy, ∀ q : Q,
      (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ greyPart (clean e).1 (q, j)) = 0 := by
    intro e q
    ext p
    have h := congrFun (Matrix.mem_checkedBy_iff.mp (clean e).2) (.grey (q, p))
    rw [layerHZ_mulVec_grey, hclean_B e, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h
    exact h
  let φ : (layerCode C coords).hZ.checkedBy →ₗ[ZMod 2] C.hZ.checkedBy :=
    { toFun := fun e ↦
        ⟨fun q ↦ greyLogicalXParity (fun j ↦ greyPart (clean e).1 (q, j)), by
          rw [Matrix.mem_checkedBy_iff]
          ext b
          rw [← sum_layerBRG_mulVec_of_ker_hZ C coords (hclean_Gker e) b]
          have hred : ∀ p : RedZCheck Ly Lz,
              (layerBRG C coords *ᵥ greyPart (clean e).1) (b, p) =
                ((redLayerCode Ly Lz).hZ *ᵥ fun j ↦ redPart (clean e).1 (b, j)) p := by
            intro p
            have h := congrFun (Matrix.mem_checkedBy_iff.mp (clean e).2) (.red (b, p))
            rw [layerHZ_mulVec_red, hclean_B e, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h
            have hadd := congrArg (· + ((redLayerCode Ly Lz).hZ *ᵥ
              fun j ↦ redPart (clean e).1 (b, j)) p) h
            rw [add_assoc, zmod2_add_self'', add_zero, Pi.zero_apply, zero_add] at hadd
            exact hadd
          simp_rw [hred]
          exact redLayerCode_sum_hZ_mulVec Ly Lz _⟩
      map_add' := fun e₁ e₂ ↦ by
        ext q
        change greyLogicalXParity (fun j ↦ greyPart (clean (e₁ + e₂)).1 (q, j)) = _
        rw [clean.map_add]
        have : (fun j ↦ greyPart (clean e₁ + clean e₂).1 (q, j)) =
            (fun j ↦ greyPart (clean e₁).1 (q, j)) + (fun j ↦ greyPart (clean e₂).1 (q, j)) := rfl
        rw [this, greyLogicalXParity_add]; rfl
      map_smul' := fun c e ↦ by
        ext q
        change greyLogicalXParity (fun j ↦ greyPart (clean (c • e)).1 (q, j)) = _
        rw [clean.map_smul]
        simp only [greyLogicalXParity_eq, RingHom.id_apply, Submodule.coe_smul_of_tower,
          greyPart_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
  let ψ : (layerCode C coords).hZ.checkedBy →ₗ[ZMod 2] (C.hZ.checkedBy ⧸ W_in) :=
    W_in.mkQ.comp φ
  have hker_ψ : LinearMap.ker ψ = W_LC := by
    ext e
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (fun q ↦ greyLogicalXParity (fun j ↦ greyPart (clean e).1 (q, j))) ∈ C.hX.generatedBy ↔
      e.1 ∈ (layerCode C coords).hX.generatedBy
    rw [← layerCode_mem_generatedBy_hX_of_blue_zero C coords
      (Matrix.mem_checkedBy_iff.mp (clean e).2) (hclean_B e)]
    have hdiff_mem : mkThree (uBSection (bluePart e.1)) 0 0 ᵥ* (layerCode C coords).hX ∈
        (layerCode C coords).hX.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
    constructor
    · intro h
      have hsub := (layerCode C coords).hX.generatedBy.add_mem h hdiff_mem
      have heq : (clean e).1 +
          mkThree (uBSection (bluePart e.1)) 0 0 ᵥ* (layerCode C coords).hX = e.1 := by
        funext x
        change e.1 x + _ + _ = e.1 x
        rw [add_assoc, zmod2_add_self'', add_zero]
      rwa [heq] at hsub
    · intro h
      exact (layerCode C coords).hX.generatedBy.add_mem h hdiff_mem
  have hsurj_ψ : Function.Surjective ψ := by
    intro qx
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective W_in qx
    have hxZ : C.hZ *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx
    let eG : Q × GreyQubit Lx Lz → ZMod 2 := fun p ↦ x p.1 * greyLogicalXRep Lx Lz p.2
    have heG_ker : ∀ q : Q, (greyLayerCode Lx Lz).hZ *ᵥ (fun j ↦ eG (q, j)) = 0 := by
      intro q
      change (greyLayerCode Lx Lz).hZ *ᵥ (x q • greyLogicalXRep Lx Lz) = 0
      rw [Matrix.mulVec_smul, greyLayerCode_hZ_mulVec_logicalXRep, smul_zero]
    have heG_par : ∀ q : Q, greyLogicalXParity (fun j ↦ eG (q, j)) = x q := by
      intro q
      rw [greyLogicalXParity_eq]
      simp only [eG, ← Finset.mul_sum]
      have h1 : ∑ z : Fin (Lz + 1), greyLogicalXRep Lx Lz (.inl (0, z)) = 1 :=
        (greyLogicalXParity_eq _).symm.trans (greyLogicalXParity_logicalXRep Lx Lz)
      rw [h1, mul_one]
    have hred_even : ∀ b : rowZ,
        ∑ p : RedZCheck Ly Lz, (layerBRG C coords *ᵥ eG) (b, p) = 0 := by
      intro b
      rw [sum_layerBRG_mulVec_of_ker_hZ C coords heG_ker b]
      have hfun : (fun q ↦ greyLogicalXParity (fun j ↦ eG (q, j))) = x := funext heG_par
      rw [hfun]
      exact congrFun hxZ b
    choose eR heR using fun b ↦ (redLayerCode_hZ_mem_range_iff Ly Lz
      (fun p ↦ (layerBRG C coords *ᵥ eG) (b, p))).mpr (hred_even b)
    let e : LayerQubit rowX Q rowZ Lx Ly Lz → ZMod 2 := mkThree 0 eG (fun p ↦ eR p.1 p.2)
    have he_mem : e ∈ (layerCode C coords).hZ.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext idx
      rcases idx with ⟨a, p⟩ | ⟨q, p⟩ | ⟨b, p⟩
      · rw [layerHZ_mulVec_blue]
        have h0 : (fun j ↦ bluePart e (a, j)) = 0 := rfl
        rw [h0, Matrix.mulVec_zero, Pi.zero_apply]; rfl
      · rw [layerHZ_mulVec_grey]
        have hB0 : bluePart e = 0 := rfl
        rw [hB0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
        exact congrFun (heG_ker q) p
      · rw [layerHZ_mulVec_red]
        have hB0 : bluePart e = 0 := rfl
        rw [hB0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
        have hr := congrFun (heR b) p
        change (layerBRG C coords *ᵥ eG) (b, p) + ((redLayerCode Ly Lz).hZ *ᵥ eR b) p = 0
        rw [hr, zmod2_add_self'']
    refine ⟨⟨e, he_mem⟩, ?_⟩
    change W_in.mkQ (φ ⟨e, he_mem⟩) = W_in.mkQ ⟨x, hx⟩
    congr 1
    ext q
    have hu0 : uBSection (bluePart e) = 0 := by
      have hB0 : bluePart e = 0 := rfl
      rw [hB0, map_zero]
    have hcl : (clean ⟨e, he_mem⟩).1 = e := by
      change e + mkThree (uBSection (bluePart e)) 0 0 ᵥ* (layerCode C coords).hX = e
      have hmk : mkThree (uBSection (bluePart e)) (0 : Q × GreyXCheck Lx Lz → ZMod 2)
            (0 : rowZ × RedXCheck Ly Lz → ZMod 2) = 0 := by
        funext y
        rcases y with a | b | c
        · simp [hu0]
        · simp
        · simp
      rw [hmk, Matrix.zero_vecMul, add_zero]
    change greyLogicalXParity (fun j ↦ greyPart (clean ⟨e, he_mem⟩).1 (q, j)) = x q
    rw [hcl]
    exact heG_par q
  let iso : ((layerCode C coords).hZ.checkedBy ⧸ W_LC) ≃ₗ[ZMod 2] (C.hZ.checkedBy ⧸ W_in) :=
    (Submodule.quotEquivOfEq W_LC (LinearMap.ker ψ) hker_ψ.symm).trans
      (ψ.quotKerEquivOfSurjective hsurj_ψ)
  exact iso.finrank_eq

end Homology

/-! ### 2. Constant-Weight 3D Locality and Check-Count Bounds -/

section Locality

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  {Lx Ly Lz : ℕ}

private lemma hammingNorm_three_eq {B G R : Type*} [Fintype B] [Fintype G] [Fintype R]
    (v : ThreeSector B G R → ZMod 2) :
    hammingNorm v = hammingNorm (bluePart v) + hammingNorm (greyPart v) +
      hammingNorm (redPart v) := by
  simp only [hammingNorm, Finset.card_filter, sum_three, bluePart_apply, greyPart_apply,
    redPart_apply]
  omega

private lemma hammingNorm_hgpHX_row_le_four {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (h1 : ∀ a : A, hammingNorm (H.col a) ≤ 2) (h2 : ∀ b' : B', hammingNorm (H'.row b') ≤ 2)
    (a : A) (b' : B') :
    hammingNorm ((QuantumCoding.CSSCode.hgpHX H H').row (a, b')) ≤ 4 := by
  classical
  have hw := QuantumCoding.CSSCode.hgpCode_xCheckWeight H H' a b'
  rw [QuantumCoding.CSSCode.xCheckWeight_eq_hammingNorm] at hw
  change hammingNorm ((QuantumCoding.CSSCode.hgpHX H H').row (a, b')) =
    hammingNorm (H'.row b') + hammingNorm (H.col a) at hw
  have := h1 a
  have := h2 b'
  omega

private lemma hammingNorm_hgpHZ_row_le_four {A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (h1 : ∀ b : B, hammingNorm (H.row b) ≤ 2) (h2 : ∀ a' : A', hammingNorm (H'.col a') ≤ 2)
    (b : B) (a' : A') :
    hammingNorm ((QuantumCoding.CSSCode.hgpHZ H H').row (b, a')) ≤ 4 := by
  classical
  have hw := QuantumCoding.CSSCode.hgpCode_zCheckWeight H H' b a'
  rw [QuantumCoding.CSSCode.zCheckWeight_eq_hammingNorm] at hw
  change hammingNorm ((QuantumCoding.CSSCode.hgpHZ H H').row (b, a')) =
    hammingNorm (H.row b) + hammingNorm (H'.col a') at hw
  have := h1 b
  have := h2 a'
  omega

private lemma hammingNorm_hgpHX_col_le_two {A B A' B' : Type*}
    [Fintype A] [Fintype B'] [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (h1 : ∀ b : B, hammingNorm (H.row b) ≤ 2) (h2 : ∀ a' : A', hammingNorm (H'.col a') ≤ 2)
    [Finite B] [Finite A'] (q : (A × A') ⊕ (B × B')) :
    hammingNorm ((QuantumCoding.CSSCode.hgpHX H H').col q) ≤ 2 := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite A'
  classical
  rcases q with ⟨a, a'⟩ | ⟨b, b'⟩
  · have hw := QuantumCoding.CSSCode.hgpCode_xCheckDegree_inl H H' a a'
    rw [QuantumCoding.CSSCode.xCheckDegree_eq_hammingNorm] at hw
    exact hw ▸ h2 a'
  · have hw := QuantumCoding.CSSCode.hgpCode_xCheckDegree_inr H H' b b'
    rw [QuantumCoding.CSSCode.xCheckDegree_eq_hammingNorm] at hw
    exact hw ▸ h1 b

private lemma hammingNorm_hgpHZ_col_le_two {A B A' B' : Type*}
    [Fintype B] [Fintype A'] [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (h1 : ∀ a : A, hammingNorm (H.col a) ≤ 2) (h2 : ∀ b' : B', hammingNorm (H'.row b') ≤ 2)
    [Finite A] [Finite B'] (q : (A × A') ⊕ (B × B')) :
    hammingNorm ((QuantumCoding.CSSCode.hgpHZ H H').col q) ≤ 2 := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B'
  classical
  rcases q with ⟨a, a'⟩ | ⟨b, b'⟩
  · have hw := QuantumCoding.CSSCode.hgpCode_zCheckDegree_inl H H' a a'
    rw [QuantumCoding.CSSCode.zCheckDegree_eq_hammingNorm] at hw
    exact hw ▸ h1 a
  · have hw := QuantumCoding.CSSCode.hgpCode_zCheckDegree_inr H H' b b'
    rw [QuantumCoding.CSSCode.zCheckDegree_eq_hammingNorm] at hw
    exact hw ▸ h2 b'

private lemma hammingNorm_blockDiag_row {α r c : Type*} [Fintype α] [Fintype c] [DecidableEq α]
    (M : Matrix r c (ZMod 2)) (a : α) (i : r) :
    hammingNorm ((blockDiag (α := α) M).row (a, i)) = hammingNorm (M.row i) := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.row_apply, blockDiag_apply, ↓reduceIte]
      by_cases h : M i j = 0 <;> simp [h]
  · intro b _ hne
    exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.row_apply, blockDiag_apply, Ne.symm hne]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

private lemma hammingNorm_blockDiag_col {α r c : Type*} [Fintype α] [Fintype r] [DecidableEq α]
    (M : Matrix r c (ZMod 2)) (a : α) (j : c) :
    hammingNorm ((blockDiag (α := α) M).col (a, j)) = hammingNorm (M.col j) := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.col_apply, blockDiag_apply, ↓reduceIte]
      by_cases h : M i j = 0 <;> simp [h]
  · intro b _ hne
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.col_apply, blockDiag_apply, hne]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

private lemma repLower0_apply' (m : ℕ) (y : Fin (m + 1)) (y' : Fin m) :
    repLower0 m y y' = if y.1 = y'.1 then 1 else 0 := by
  have h := repLower0_mulVec_apply m (Pi.single y' (1 : ZMod 2)) y
  have hmul : (repLower0 m *ᵥ Pi.single y' (1 : ZMod 2)) y = repLower0 m y y' := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y']
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  rw [hmul] at h
  rw [h]
  by_cases hlt : y.1 < m
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : y.1 = y'.1
    · have hfin : (⟨y.1, hlt⟩ : Fin m) = y' := Fin.ext heq
      rw [hfin]; simp [heq]
    · have hfin : (⟨y.1, hlt⟩ : Fin m) ≠ y' := fun hf ↦ heq (congrArg Fin.val hf)
      simp [heq, Pi.single_eq_of_ne hfin]
  · have hne : y.1 ≠ y'.1 := by omega
    simp [hlt, hne]

private lemma repLower1_apply' (m : ℕ) (y : Fin (m + 1)) (y' : Fin m) :
    repLower1 m y y' = if y.1 = y'.1 + 1 then 1 else 0 := by
  have h := repLower1_mulVec_apply m (Pi.single y' (1 : ZMod 2)) y
  have hmul : (repLower1 m *ᵥ Pi.single y' (1 : ZMod 2)) y = repLower1 m y y' := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y']
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  rw [hmul] at h
  rw [h]
  by_cases hpos : 0 < y.1
  · simp only [hpos, ↓reduceDIte]
    by_cases heq : y.1 = y'.1 + 1
    · have hfin : (⟨y.1 - 1, by omega⟩ : Fin m) = y' := Fin.ext (by dsimp; omega)
      rw [hfin]; simp [heq]
    · have hfin : (⟨y.1 - 1, by omega⟩ : Fin m) ≠ y' := fun hf ↦ by
        have hv : y.1 - 1 = y'.1 := by simpa using congrArg Fin.val hf
        omega
      simp [heq, Pi.single_eq_of_ne hfin]
  · have hne : y.1 ≠ y'.1 + 1 := by omega
    simp [hpos, hne]

private lemma hammingNorm_repMat_transpose_row_le_two (m : ℕ) (c : Fin (m + 1)) :
    hammingNorm ((repetitionParityCheck m)ᵀ.row c) ≤ 2 := by
  change hammingNorm ((repetitionParityCheck m).col c) ≤ 2
  exact hammingNorm_repMat_col_le_two m c

private lemma hammingNorm_repMat_transpose_col_le_two (m : ℕ) (r : Fin m) :
    hammingNorm ((repetitionParityCheck m)ᵀ.col r) ≤ 2 := by
  change hammingNorm ((repetitionParityCheck m).row r) ≤ 2
  exact (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row m r).le

/-- Every $X$-check of `layerCode C coords` has Hamming weight at most `6`. -/
theorem layerCode_xCheckWeight_le_six [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : LayerXCheck rowX Q rowZ Lx Ly Lz) :
    hammingNorm ((layerCode C coords).hX.row i) ≤ 6 := by
  rw [layerCode_hX, hammingNorm_three_eq]
  rcases i with ⟨a, x, y⟩ | ⟨q, x, z⟩ | ⟨b, y, z⟩
  · have hB : hammingNorm (bluePart ((layerHX C coords).row (.blue (a, (x, y))))) ≤ 4 := by
      have heq : bluePart ((layerHX C coords).row (.blue (a, (x, y)))) =
          (blockDiag (α := rowX) (blueLayerCode Lx Ly).hX).row (a, (x, y)) :=
        funext fun p ↦ layerHX_blue_blue C coords _ p
      rw [heq, hammingNorm_blockDiag_row, blueLayerCode_hX]
      exact hammingNorm_hgpHX_row_le_four _ _ (hammingNorm_repMat_col_le_two Lx)
        (hammingNorm_repMat_transpose_row_le_two Ly) x y
    have hG : hammingNorm (greyPart ((layerHX C coords).row (.blue (a, (x, y))))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, greyPart_apply, Matrix.row_apply,
        layerHX_blue_grey] at hp₁ hp₂
      rcases p₁ with ⟨q₁, ⟨x₁, z₁⟩ | p₁'⟩ <;> rcases p₂ with ⟨q₂, ⟨x₂, z₂⟩ | p₂'⟩
      · rw [layerABG_apply_inl] at hp₁ hp₂
        have h1 : x = x₁ ∧ y = coords.yGrey q₁ ∧ z₁ = coords.zBlue a := by
          by_contra hc; simp [hc] at hp₁
        have h2 : x = x₂ ∧ y = coords.yGrey q₂ ∧ z₂ = coords.zBlue a := by
          by_contra hc; simp [hc] at hp₂
        have hq : q₁ = q₂ := coords.yGrey_inj (h1.2.1.symm.trans h2.2.1)
        exact Prod.ext hq (congrArg Sum.inl (Prod.ext (h1.1.symm.trans h2.1)
          (h1.2.2.trans h2.2.2.symm)))
      · simp [layerABG_apply_inr] at hp₂
      · simp [layerABG_apply_inr] at hp₁
      · simp [layerABG_apply_inr] at hp₁
    have hR : hammingNorm (redPart ((layerHX C coords).row (.blue (a, (x, y))))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, redPart_apply, Matrix.row_apply,
        layerHX_blue_red] at hp₁ hp₂
      rcases p₁ with ⟨b₁, ⟨y₁, z₁⟩ | p₁'⟩ <;> rcases p₂ with ⟨b₂, ⟨y₂, z₂⟩ | p₂'⟩
      · rw [layerABR_apply_inl] at hp₁ hp₂
        have h1 : x = coords.xRed b₁ ∧ z₁ = coords.zBlue a := by
          by_contra hc; simp [hc] at hp₁
        have h2 : x = coords.xRed b₂ ∧ z₂ = coords.zBlue a := by
          by_contra hc; simp [hc] at hp₂
        have hy1 : y.1 = y₁.1 + 1 := by
          by_contra hc; simp [h1, repLower1_apply', hc] at hp₁
        have hy2 : y.1 = y₂.1 + 1 := by
          by_contra hc; simp [h2, repLower1_apply', hc] at hp₂
        have hb : b₁ = b₂ := coords.xRed_inj (h1.1.symm.trans h2.1)
        have hy : y₁ = y₂ := Fin.ext (by omega)
        exact Prod.ext hb (congrArg Sum.inl (Prod.ext hy (h1.2.trans h2.2.symm)))
      · simp [layerABR_apply_inr] at hp₂
      · simp [layerABR_apply_inr] at hp₁
      · simp [layerABR_apply_inr] at hp₁
    omega
  · have hB : hammingNorm (bluePart ((layerHX C coords).row (.grey (q, (x, z))))) = 0 := by
      rw [hammingNorm_eq_zero]; funext p; simp [bluePart_apply]
    have hG : hammingNorm (greyPart ((layerHX C coords).row (.grey (q, (x, z))))) ≤ 4 := by
      have heq : greyPart ((layerHX C coords).row (.grey (q, (x, z)))) =
          (blockDiag (α := Q) (greyLayerCode Lx Lz).hX).row (q, (x, z)) :=
        funext fun p ↦ layerHX_grey_grey C coords _ p
      rw [heq, hammingNorm_blockDiag_row, greyLayerCode_hX]
      exact hammingNorm_hgpHX_row_le_four _ _ (hammingNorm_repMat_col_le_two Lx)
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lz r).le) x z
    have hR : hammingNorm (redPart ((layerHX C coords).row (.grey (q, (x, z))))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, redPart_apply, Matrix.row_apply,
        layerHX_grey_red] at hp₁ hp₂
      rcases p₁ with ⟨b₁, p₁' | ⟨y₁, z₁⟩⟩ <;> rcases p₂ with ⟨b₂, p₂' | ⟨y₂, z₂⟩⟩
      · simp [layerAGR_apply_inl] at hp₁
      · simp [layerAGR_apply_inl] at hp₁
      · simp [layerAGR_apply_inl] at hp₂
      · rw [layerAGR_apply_inr] at hp₁ hp₂
        have h1 : x = coords.xRed b₁ ∧ y₁ = coords.yGrey q ∧ z = z₁ := by
          by_contra hc; simp [hc] at hp₁
        have h2 : x = coords.xRed b₂ ∧ y₂ = coords.yGrey q ∧ z = z₂ := by
          by_contra hc; simp [hc] at hp₂
        have hb : b₁ = b₂ := coords.xRed_inj (h1.1.symm.trans h2.1)
        exact Prod.ext hb (congrArg Sum.inr (Prod.ext (h1.2.1.trans h2.2.1.symm)
          (h1.2.2.symm.trans h2.2.2)))
    omega
  · have hB : hammingNorm (bluePart ((layerHX C coords).row (.red (b, (y, z))))) = 0 := by
      rw [hammingNorm_eq_zero]; funext p; simp [bluePart_apply]
    have hG : hammingNorm (greyPart ((layerHX C coords).row (.red (b, (y, z))))) = 0 := by
      rw [hammingNorm_eq_zero]; funext p; simp [greyPart_apply]
    have hR : hammingNorm (redPart ((layerHX C coords).row (.red (b, (y, z))))) ≤ 4 := by
      have heq : redPart ((layerHX C coords).row (.red (b, (y, z)))) =
          (blockDiag (α := rowZ) (redLayerCode Ly Lz).hX).row (b, (y, z)) :=
        funext fun p ↦ layerHX_red_red C coords _ p
      rw [heq, hammingNorm_blockDiag_row, redLayerCode_hX]
      exact hammingNorm_hgpHX_row_le_four _ _ (hammingNorm_repMat_transpose_col_le_two Ly)
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lz r).le) y z
    omega

/-- Every $Z$-check of `layerCode C coords` has Hamming weight at most `6`. -/
theorem layerCode_zCheckWeight_le_six [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (i : LayerZCheck rowX Q rowZ Lx Ly Lz) :
    hammingNorm ((layerCode C coords).hZ.row i) ≤ 6 := by
  rw [layerCode_hZ, hammingNorm_three_eq]
  rcases i with ⟨a, x, y⟩ | ⟨q, x, z⟩ | ⟨b, y, z⟩
  · have hB : hammingNorm (bluePart ((layerHZ C coords).row (.blue (a, (x, y))))) ≤ 4 := by
      have heq : bluePart ((layerHZ C coords).row (.blue (a, (x, y)))) =
          (blockDiag (α := rowX) (blueLayerCode Lx Ly).hZ).row (a, (x, y)) :=
        funext fun p ↦ layerHZ_blue_blue C coords _ p
      rw [heq, hammingNorm_blockDiag_row, blueLayerCode_hZ]
      exact hammingNorm_hgpHZ_row_le_four _ _
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lx r).le)
        (hammingNorm_repMat_transpose_col_le_two Ly) x y
    have hG : hammingNorm (greyPart ((layerHZ C coords).row (.blue (a, (x, y))))) = 0 := by
      rw [hammingNorm_eq_zero]; funext p; simp [greyPart_apply]
    have hR : hammingNorm (redPart ((layerHZ C coords).row (.blue (a, (x, y))))) = 0 := by
      rw [hammingNorm_eq_zero]; funext p; simp [redPart_apply]
    omega
  · have hB : hammingNorm (bluePart ((layerHZ C coords).row (.grey (q, (x, z))))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bluePart_apply, Matrix.row_apply,
        layerHZ_grey_blue] at hp₁ hp₂
      rcases p₁ with ⟨a₁, p₁' | ⟨x₁, y₁⟩⟩ <;> rcases p₂ with ⟨a₂, p₂' | ⟨x₂, y₂⟩⟩
      · simp [layerBGB_apply_inl] at hp₁
      · simp [layerBGB_apply_inl] at hp₁
      · simp [layerBGB_apply_inl] at hp₂
      · rw [layerBGB_apply_inr] at hp₁ hp₂
        have h1 : x = x₁ ∧ y₁ = coords.yGrey q ∧ z = coords.zBlue a₁ := by
          by_contra hc; simp [hc] at hp₁
        have h2 : x = x₂ ∧ y₂ = coords.yGrey q ∧ z = coords.zBlue a₂ := by
          by_contra hc; simp [hc] at hp₂
        have ha : a₁ = a₂ := coords.zBlue_inj (h1.2.2.symm.trans h2.2.2)
        exact Prod.ext ha (congrArg Sum.inr (Prod.ext (h1.1.symm.trans h2.1)
          (h1.2.1.trans h2.2.1.symm)))
    have hG : hammingNorm (greyPart ((layerHZ C coords).row (.grey (q, (x, z))))) ≤ 4 := by
      have heq : greyPart ((layerHZ C coords).row (.grey (q, (x, z)))) =
          (blockDiag (α := Q) (greyLayerCode Lx Lz).hZ).row (q, (x, z)) :=
        funext fun p ↦ layerHZ_grey_grey C coords _ p
      rw [heq, hammingNorm_blockDiag_row, greyLayerCode_hZ]
      exact hammingNorm_hgpHZ_row_le_four _ _
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lx r).le)
        (hammingNorm_repMat_col_le_two Lz) x z
    have hR : hammingNorm (redPart ((layerHZ C coords).row (.grey (q, (x, z))))) = 0 := by
      rw [hammingNorm_eq_zero]; funext p; simp [redPart_apply]
    omega
  · have hB : hammingNorm (bluePart ((layerHZ C coords).row (.red (b, (y, z))))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bluePart_apply, Matrix.row_apply,
        layerHZ_red_blue] at hp₁ hp₂
      rcases p₁ with ⟨a₁, ⟨x₁, y₁⟩ | p₁'⟩ <;> rcases p₂ with ⟨a₂, ⟨x₂, y₂⟩ | p₂'⟩
      · rw [layerBRB_apply_inl] at hp₁ hp₂
        have h1 : x₁ = coords.xRed b ∧ z = coords.zBlue a₁ := by
          by_contra hc; simp [hc] at hp₁
        have h2 : x₂ = coords.xRed b ∧ z = coords.zBlue a₂ := by
          by_contra hc; simp [hc] at hp₂
        have hy1 : y.1 = y₁.1 := by by_contra hc; simp [h1, repLower0_apply', hc] at hp₁
        have hy2 : y.1 = y₂.1 := by by_contra hc; simp [h2, repLower0_apply', hc] at hp₂
        have ha : a₁ = a₂ := coords.zBlue_inj (h1.2.symm.trans h2.2)
        have hy : y₁ = y₂ := Fin.ext (by omega)
        exact Prod.ext ha (congrArg Sum.inl (Prod.ext (h1.1.trans h2.1.symm) hy))
      · simp [layerBRB_apply_inr] at hp₂
      · simp [layerBRB_apply_inr] at hp₁
      · simp [layerBRB_apply_inr] at hp₁
    have hG : hammingNorm (greyPart ((layerHZ C coords).row (.red (b, (y, z))))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, greyPart_apply, Matrix.row_apply,
        layerHZ_red_grey] at hp₁ hp₂
      rcases p₁ with ⟨q₁, ⟨x₁, z₁⟩ | p₁'⟩ <;> rcases p₂ with ⟨q₂, ⟨x₂, z₂⟩ | p₂'⟩
      · rw [layerBRG_apply_inl] at hp₁ hp₂
        have h1 : x₁ = coords.xRed b ∧ y = coords.yGrey q₁ ∧ z = z₁ := by
          by_contra hc; simp [hc] at hp₁
        have h2 : x₂ = coords.xRed b ∧ y = coords.yGrey q₂ ∧ z = z₂ := by
          by_contra hc; simp [hc] at hp₂
        have hq : q₁ = q₂ := coords.yGrey_inj (h1.2.1.symm.trans h2.2.1)
        exact Prod.ext hq (congrArg Sum.inl (Prod.ext (h1.1.trans h2.1.symm)
          (h1.2.2.symm.trans h2.2.2)))
      · simp [layerBRG_apply_inr] at hp₂
      · simp [layerBRG_apply_inr] at hp₁
      · simp [layerBRG_apply_inr] at hp₁
    have hR : hammingNorm (redPart ((layerHZ C coords).row (.red (b, (y, z))))) ≤ 4 := by
      have heq : redPart ((layerHZ C coords).row (.red (b, (y, z)))) =
          (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ).row (b, (y, z)) :=
        funext fun p ↦ layerHZ_red_red C coords _ p
      rw [heq, hammingNorm_blockDiag_row, redLayerCode_hZ]
      exact hammingNorm_hgpHZ_row_le_four _ _ (hammingNorm_repMat_transpose_row_le_two Ly)
        (hammingNorm_repMat_col_le_two Lz) y z
    omega

/-- Every qubit of `layerCode C coords` participates in at most `4` $X$-checks. -/
theorem layerCode_xCheckDegree_le_four [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (j : LayerQubit rowX Q rowZ Lx Ly Lz) :
    hammingNorm ((layerCode C coords).hX.col j) ≤ 4 := by
  rw [layerCode_hX, hammingNorm_three_eq]
  rcases j with ⟨a, p⟩ | ⟨q, p⟩ | ⟨b, p⟩
  · have hB : hammingNorm (bluePart ((layerHX C coords).col (.blue (a, p)))) ≤ 2 := by
      have heq : bluePart ((layerHX C coords).col (.blue (a, p))) =
          (blockDiag (α := rowX) (blueLayerCode Lx Ly).hX).col (a, p) :=
        funext fun i ↦ layerHX_blue_blue C coords i _
      rw [heq, hammingNorm_blockDiag_col, blueLayerCode_hX]
      exact hammingNorm_hgpHX_col_le_two _ _
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lx r).le)
        (hammingNorm_repMat_transpose_col_le_two Ly) p
    have hG : hammingNorm (greyPart ((layerHX C coords).col (.blue (a, p)))) = 0 := by
      rw [hammingNorm_eq_zero]; funext i; simp [greyPart_apply]
    have hR : hammingNorm (redPart ((layerHX C coords).col (.blue (a, p)))) = 0 := by
      rw [hammingNorm_eq_zero]; funext i; simp [redPart_apply]
    omega
  · have hB : hammingNorm (bluePart ((layerHX C coords).col (.grey (q, p)))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bluePart_apply, Matrix.col_apply,
        layerHX_blue_grey] at hi₁ hi₂
      rcases p with ⟨x, z⟩ | p'
      · rcases i₁ with ⟨a₁, x₁, y₁⟩; rcases i₂ with ⟨a₂, x₂, y₂⟩
        rw [layerABG_apply_inl] at hi₁ hi₂
        have h1 : x₁ = x ∧ y₁ = coords.yGrey q ∧ z = coords.zBlue a₁ := by
          by_contra hc; simp [hc] at hi₁
        have h2 : x₂ = x ∧ y₂ = coords.yGrey q ∧ z = coords.zBlue a₂ := by
          by_contra hc; simp [hc] at hi₂
        exact Prod.ext (coords.zBlue_inj (h1.2.2.symm.trans h2.2.2))
          (Prod.ext (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm))
      · simp [layerABG_apply_inr] at hi₁
    have hG : hammingNorm (greyPart ((layerHX C coords).col (.grey (q, p)))) ≤ 2 := by
      have heq : greyPart ((layerHX C coords).col (.grey (q, p))) =
          (blockDiag (α := Q) (greyLayerCode Lx Lz).hX).col (q, p) :=
        funext fun i ↦ layerHX_grey_grey C coords i _
      rw [heq, hammingNorm_blockDiag_col, greyLayerCode_hX]
      exact hammingNorm_hgpHX_col_le_two _ _
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lx r).le)
        (hammingNorm_repMat_col_le_two Lz) p
    have hR : hammingNorm (redPart ((layerHX C coords).col (.grey (q, p)))) = 0 := by
      rw [hammingNorm_eq_zero]; funext i; simp [redPart_apply]
    omega
  · have hB : hammingNorm (bluePart ((layerHX C coords).col (.red (b, p)))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bluePart_apply, Matrix.col_apply,
        layerHX_blue_red] at hi₁ hi₂
      rcases p with ⟨y', z⟩ | p'
      · rcases i₁ with ⟨a₁, x₁, y₁⟩; rcases i₂ with ⟨a₂, x₂, y₂⟩
        rw [layerABR_apply_inl] at hi₁ hi₂
        have h1 : x₁ = coords.xRed b ∧ z = coords.zBlue a₁ := by
          by_contra hc; simp [hc] at hi₁
        have h2 : x₂ = coords.xRed b ∧ z = coords.zBlue a₂ := by
          by_contra hc; simp [hc] at hi₂
        have hy1 : y₁.1 = y'.1 + 1 := by by_contra hc; simp [h1, repLower1_apply', hc] at hi₁
        have hy2 : y₂.1 = y'.1 + 1 := by by_contra hc; simp [h2, repLower1_apply', hc] at hi₂
        have hy : y₁ = y₂ := Fin.ext (by omega)
        exact Prod.ext (coords.zBlue_inj (h1.2.symm.trans h2.2))
          (Prod.ext (h1.1.trans h2.1.symm) hy)
      · simp [layerABR_apply_inr] at hi₁
    have hG : hammingNorm (greyPart ((layerHX C coords).col (.red (b, p)))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, greyPart_apply, Matrix.col_apply,
        layerHX_grey_red] at hi₁ hi₂
      rcases p with p' | ⟨y, z⟩
      · simp [layerAGR_apply_inl] at hi₁
      · rcases i₁ with ⟨q₁, x₁, z₁⟩; rcases i₂ with ⟨q₂, x₂, z₂⟩
        rw [layerAGR_apply_inr] at hi₁ hi₂
        have h1 : x₁ = coords.xRed b ∧ y = coords.yGrey q₁ ∧ z₁ = z := by
          by_contra hc; simp [hc] at hi₁
        have h2 : x₂ = coords.xRed b ∧ y = coords.yGrey q₂ ∧ z₂ = z := by
          by_contra hc; simp [hc] at hi₂
        exact Prod.ext (coords.yGrey_inj (h1.2.1.symm.trans h2.2.1))
          (Prod.ext (h1.1.trans h2.1.symm) (h1.2.2.trans h2.2.2.symm))
    have hR : hammingNorm (redPart ((layerHX C coords).col (.red (b, p)))) ≤ 2 := by
      have heq : redPart ((layerHX C coords).col (.red (b, p))) =
          (blockDiag (α := rowZ) (redLayerCode Ly Lz).hX).col (b, p) :=
        funext fun i ↦ layerHX_red_red C coords i _
      rw [heq, hammingNorm_blockDiag_col, redLayerCode_hX]
      exact hammingNorm_hgpHX_col_le_two _ _ (hammingNorm_repMat_transpose_row_le_two Ly)
        (hammingNorm_repMat_col_le_two Lz) p
    omega

/-- Every qubit of `layerCode C coords` participates in at most `4` $Z$-checks. -/
theorem layerCode_zCheckDegree_le_four [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]
    (C : CSSCode rowX rowZ Q) (coords : LayerCoords rowX Q rowZ Lx Ly Lz)
    (j : LayerQubit rowX Q rowZ Lx Ly Lz) :
    hammingNorm ((layerCode C coords).hZ.col j) ≤ 4 := by
  rw [layerCode_hZ, hammingNorm_three_eq]
  rcases j with ⟨a, p⟩ | ⟨q, p⟩ | ⟨b, p⟩
  · have hB : hammingNorm (bluePart ((layerHZ C coords).col (.blue (a, p)))) ≤ 2 := by
      have heq : bluePart ((layerHZ C coords).col (.blue (a, p))) =
          (blockDiag (α := rowX) (blueLayerCode Lx Ly).hZ).col (a, p) :=
        funext fun i ↦ layerHZ_blue_blue C coords i _
      rw [heq, hammingNorm_blockDiag_col, blueLayerCode_hZ]
      exact hammingNorm_hgpHZ_col_le_two _ _ (hammingNorm_repMat_col_le_two Lx)
        (hammingNorm_repMat_transpose_row_le_two Ly) p
    have hG : hammingNorm (greyPart ((layerHZ C coords).col (.blue (a, p)))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, greyPart_apply, Matrix.col_apply,
        layerHZ_grey_blue] at hi₁ hi₂
      rcases p with p' | ⟨x, y⟩
      · simp [layerBGB_apply_inl] at hi₁
      · rcases i₁ with ⟨q₁, x₁, z₁⟩; rcases i₂ with ⟨q₂, x₂, z₂⟩
        rw [layerBGB_apply_inr] at hi₁ hi₂
        have h1 : x₁ = x ∧ y = coords.yGrey q₁ ∧ z₁ = coords.zBlue a := by
          by_contra hc; simp [hc] at hi₁
        have h2 : x₂ = x ∧ y = coords.yGrey q₂ ∧ z₂ = coords.zBlue a := by
          by_contra hc; simp [hc] at hi₂
        exact Prod.ext (coords.yGrey_inj (h1.2.1.symm.trans h2.2.1))
          (Prod.ext (h1.1.trans h2.1.symm) (h1.2.2.trans h2.2.2.symm))
    have hR : hammingNorm (redPart ((layerHZ C coords).col (.blue (a, p)))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, redPart_apply, Matrix.col_apply,
        layerHZ_red_blue] at hi₁ hi₂
      rcases p with ⟨x, y'⟩ | p'
      · rcases i₁ with ⟨b₁, y₁, z₁⟩; rcases i₂ with ⟨b₂, y₂, z₂⟩
        rw [layerBRB_apply_inl] at hi₁ hi₂
        have h1 : x = coords.xRed b₁ ∧ z₁ = coords.zBlue a := by
          by_contra hc; simp [hc] at hi₁
        have h2 : x = coords.xRed b₂ ∧ z₂ = coords.zBlue a := by
          by_contra hc; simp [hc] at hi₂
        have hy1 : y₁.1 = y'.1 := by by_contra hc; simp [h1, repLower0_apply', hc] at hi₁
        have hy2 : y₂.1 = y'.1 := by by_contra hc; simp [h2, repLower0_apply', hc] at hi₂
        have hy : y₁ = y₂ := Fin.ext (by omega)
        exact Prod.ext (coords.xRed_inj (h1.1.symm.trans h2.1))
          (Prod.ext hy (h1.2.trans h2.2.symm))
      · simp [layerBRB_apply_inr] at hi₁
    omega
  · have hB : hammingNorm (bluePart ((layerHZ C coords).col (.grey (q, p)))) = 0 := by
      rw [hammingNorm_eq_zero]; funext i; simp [bluePart_apply]
    have hG : hammingNorm (greyPart ((layerHZ C coords).col (.grey (q, p)))) ≤ 2 := by
      have heq : greyPart ((layerHZ C coords).col (.grey (q, p))) =
          (blockDiag (α := Q) (greyLayerCode Lx Lz).hZ).col (q, p) :=
        funext fun i ↦ layerHZ_grey_grey C coords i _
      rw [heq, hammingNorm_blockDiag_col, greyLayerCode_hZ]
      exact hammingNorm_hgpHZ_col_le_two _ _ (hammingNorm_repMat_col_le_two Lx)
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lz r).le) p
    have hR : hammingNorm (redPart ((layerHZ C coords).col (.grey (q, p)))) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, redPart_apply, Matrix.col_apply,
        layerHZ_red_grey] at hi₁ hi₂
      rcases p with ⟨x, z⟩ | p'
      · rcases i₁ with ⟨b₁, y₁, z₁⟩; rcases i₂ with ⟨b₂, y₂, z₂⟩
        rw [layerBRG_apply_inl] at hi₁ hi₂
        have h1 : x = coords.xRed b₁ ∧ y₁ = coords.yGrey q ∧ z₁ = z := by
          by_contra hc; simp [hc] at hi₁
        have h2 : x = coords.xRed b₂ ∧ y₂ = coords.yGrey q ∧ z₂ = z := by
          by_contra hc; simp [hc] at hi₂
        exact Prod.ext (coords.xRed_inj (h1.1.symm.trans h2.1))
          (Prod.ext (h1.2.1.trans h2.2.1.symm) (h1.2.2.trans h2.2.2.symm))
      · simp [layerBRG_apply_inr] at hi₁
    omega
  · have hB : hammingNorm (bluePart ((layerHZ C coords).col (.red (b, p)))) = 0 := by
      rw [hammingNorm_eq_zero]; funext i; simp [bluePart_apply]
    have hG : hammingNorm (greyPart ((layerHZ C coords).col (.red (b, p)))) = 0 := by
      rw [hammingNorm_eq_zero]; funext i; simp [greyPart_apply]
    have hR : hammingNorm (redPart ((layerHZ C coords).col (.red (b, p)))) ≤ 2 := by
      have heq : redPart ((layerHZ C coords).col (.red (b, p))) =
          (blockDiag (α := rowZ) (redLayerCode Ly Lz).hZ).col (b, p) :=
        funext fun i ↦ layerHZ_red_red C coords i _
      rw [heq, hammingNorm_blockDiag_col, redLayerCode_hZ]
      exact hammingNorm_hgpHZ_col_le_two _ _ (hammingNorm_repMat_transpose_col_le_two Ly)
        (fun r ↦ (QuantumCoding.CSSCode.hammingNorm_repetitionParityCheck_row Lz r).le) p
    omega

/-- Exact count of $X$-checks and $Z$-checks of `layerCode C coords`. -/
theorem layerCode_card_checks_eq :
    Fintype.card (LayerXCheck rowX Q rowZ Lx Ly Lz) +
      Fintype.card (LayerZCheck rowX Q rowZ Lx Ly Lz) =
      Fintype.card rowX * ((Lx + 1) * (Ly + 1) + Lx * Ly) +
        Fintype.card Q * ((Lx + 1) * Lz + Lx * (Lz + 1)) +
        Fintype.card rowZ * (Ly * Lz + (Ly + 1) * (Lz + 1)) := by
  simp only [card_threeSector, Fintype.card_prod, Fintype.card_fin]
  ring

end Locality

end Papers.arxiv_2510_09218
