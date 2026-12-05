module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11869.AffineFormInterval

/-!
# Affine-Form Outer Length Billiard Stepper and Orbit Verification

This module implements computable affine-form stepping and orbit verification for convex integer
polygons on `EuclideanSpace ℝ (Fin 2)` using `AF` arithmetic from
`Papers/arxiv-2510.11869/AffineFormInterval.lean`, together with full soundness theorems connecting
computable `Bool` orbit certificates to `IsOneStepNonsingular`, `leftVertex`, `rightVertex`,
`outerLengthBilliard`, `IsSteady`, `IsUnsteady`, and `inScaledBox` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

/-! ### Section 1: Computable Affine-Form Billiard Stepper -/

section ComputableStepper

/-- Precompute vertex coordinates together with incoming and outgoing edge vectors for `Q`. -/
@[expose] def mkVerts {n : ℕ} (Q : Fin n → ℤ × ℤ) :
    List (Fin n × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  (List.finRange n).map fun k ↦
    let j := (finRotate n).symm k; let kp := finRotate n k
    let (q0, q1) := Q k; let (j0, j1) := Q j; let (p0, p1) := Q kp
    (k, q0, q1, q0 - j0, q1 - j1, p0 - q0, p1 - q1)

/-- Certify unique left and right visible vertices `(l, r)` for an affine-form point `(x0, x1)`
using the precomputed vertex-edge table `verts`. -/
@[expose] def findVertexWedgesFast {n : ℕ}
    (verts : List (Fin n × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (D : ℕ) (x0 x1 : AF) :
    Option (Fin n × Fin n) :=
  let res := verts.foldl
    (fun (acc : List (Fin n) × List (Fin n)) (k, q0, q1, u0, u1, v0, v1) ↦
      let dx0 := afSubInt D x0 q0; let dx1 := afSubInt D x1 q1
      let au := afAreaInt D u0 u1 dx0 dx1; let av := afAreaInt D v0 v1 dx0 dx1
      let rs := if au.hi < 0 && 0 < av.lo then k :: acc.1 else acc.1
      let ls := if 0 < au.lo && av.hi < 0 then k :: acc.2 else acc.2
      (rs, ls)) ([], [])
  match res.1, res.2 with
  | [r], [l] => some (l, r)
  | _, _ => none

/-- Certified one-step affine-form evaluation of `outerLengthBilliard` returning
`(leftIdx, rightIdx, y0, y1)`. -/
@[expose] def afBilliardStep {n : ℕ} (Q : Fin n → ℤ × ℤ)
    (verts : List (Fin n × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (D : ℕ) (x0 x1 : AF) :
    Option (Fin n × Fin n × AF × AF) :=
  match findVertexWedgesFast verts D x0 x1 with
  | none => none
  | some (lIdx, rIdx) =>
    let pr := Q rIdx; let pl := Q lIdx
    let dr0 := afSubFromInt D pr.1 x0; let dr1 := afSubFromInt D pr.2 x1
    let dl0 := afSubFromInt D pl.1 x0; let dl1 := afSubFromInt D pl.2 x1
    let e0 := pl.1 - pr.1; let e1 := pl.2 - pr.2
    match afSqrtPos D (afAdd (afMul D dr0 dr0) (afMul D dr1 dr1)),
        afSqrtPos D (afAdd (afMul D dl0 dl0) (afMul D dl1 dl1)) with
    | some L2, some L1 =>
      let dotRaw := afInner D dl0 dl1 dr0 dr1
      let aRaw := afNeg (afAreaInt D e0 e1 dr0 dr1)
      let denomRho := afMul D L2 (afAdd (afMul D L1 L2) dotRaw)
      match afDivPos D aRaw denomRho, afDivPos D denomRho aRaw,
          afDivPos D dr0 L2, afDivPos D dr1 L2 with
      | some invRho, some rho, some u20, some u21 =>
        let two := afInt D 2
        let twoRho := afMul D two rho
        let rho2 := afMul D rho rho
        let xyList := (List.finRange n).map fun k ↦
          let (qk0, qk1) := Q k
          let dz0 := qk0 - pr.1; let dz1 := qk1 - pr.2
          (k, afInnerInt dz0 dz1 u20 u21, afInnerInt dz1 (-dz0) u20 u21)
        if _hY : xyList.all fun (_, _, Y) ↦ 0 ≤ Y.lo then
          let estMax := xyList.foldl (fun (best : Option (ℤ × Fin n × AF × AF)) (k, X, Y) ↦
            if k == rIdx then best else
              let num := X.c + (fastSqrt (Int.toNat (2 * rho.c * Y.c + X.c * X.c + Y.c * Y.c)))
              let den := 2 * rho.c + Y.c
              match best with
              | none => some (num, k, X, Y)
              | some (bNum, _bk, _bX, bY) =>
                let bDen := 2 * rho.c + bY.c
                if bNum * den < num * bDen then some (num, k, X, Y) else best) none
          match estMax with
          | none => none
          | some (_, bk, bX, bY) =>
            match afSqrtPos D (afAdd (afAdd (afMul D twoRho bY) (afMul D bX bX))
                (afMul D bY bY)) with
            | none => none
            | some dRad =>
              match afDivPos D (afAdd bX dRad) (afAdd two (afMul D bY invRho)) with
              | none => none
              | some sk =>
                if 0 < sk.lo then
                  let s2 := afMul D sk sk
                  let okAll := xyList.all fun (k', X', Y') ↦
                    k' == bk || k' == rIdx ||
                      0 < (afSub (afSub (afMul D (afAdd twoRho Y') s2)
                        (afMul D twoRho (afMul D X' sk))) (afMul D rho2 Y')).lo
                  if okAll then
                    let y0 := afAdd (afInt D pr.1) (afMul D sk u20)
                    let y1 := afAdd (afInt D pr.2) (afMul D sk u21)
                    some (lIdx, rIdx, y0, y1)
                  else none
                else none
        else none
      | _, _, _, _ => none
    | _, _ => none

/-- Multi-step accumulator helper for `runAFOrbit`. -/
@[expose] def runAFOrbitAux {n : ℕ} (Q : Fin n → ℤ × ℤ)
    (verts : List (Fin n × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (D : ℕ)
    (acc : List (Fin n × Fin n × AF × AF)) (x0 x1 : AF) :
    ℕ → Option (List (Fin n × Fin n × AF × AF) × AF × AF)
  | 0 => some (acc.reverse, x0, x1)
  | m + 1 =>
    match afBilliardStep Q verts D x0 x1 with
    | none => none
    | some step => runAFOrbitAux Q verts D (step :: acc) step.2.2.1 step.2.2.2 m

/-- Run `steps` certified affine-form outer length billiard steps starting from `(x0, x1)`. -/
@[expose] def runAFOrbit {n : ℕ} (Q : Fin n → ℤ × ℤ) (D : ℕ) (x0 x1 : AF)
    (steps : ℕ) : Option (List (Fin n × Fin n × AF × AF) × AF × AF) :=
  runAFOrbitAux Q (mkVerts Q) D [] x0 x1 steps

/-- Run `runAFOrbit` from explicit `AF` components and evaluate a Boolean predicate `check` on
the resulting vertex-and-box trace `(lIdx, rIdx, y0.lo, y0.hi, y1.lo, y1.hi)`. -/
@[expose] def verifyAFOrbit {n : ℕ} (V : Fin n → ℤ × ℤ) (D : ℕ)
    (c0 a10 a20 : ℤ) (e0 : ℕ) (c1 a11 a21 : ℤ) (e1 : ℕ) (steps : ℕ)
    (check : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ) → Bool) : Bool :=
  match runAFOrbit V D ⟨c0, a10, a20, e0⟩ ⟨c1, a11, a21, e1⟩ steps with
  | none => false
  | some (res, _, _) =>
    check (res.map fun s ↦ (s.1, s.2.1, s.2.2.1.lo, s.2.2.1.hi, s.2.2.2.lo, s.2.2.2.hi))

/-- Extract the list of scaled coordinate boxes `[x_0, x_1, ..., x_steps]` from `init` and the
step trace `rows`. -/
@[expose] def orbitBoxes {n : ℕ} (init : ℤ × ℤ × ℤ × ℤ)
    (rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ × ℤ) :=
  init :: rows.map fun r ↦ (r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2)

/-- Decidable check that step `i` is unsteady (`l_i ≠ r_{i+1}`). -/
@[expose] def stepDiff {n : ℕ} (rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ)) (i : ℕ) : Bool :=
  match rows[i]?, rows[i + 1]? with | some a, some b => a.1 != b.2.1 | _, _ => false

/-- Decidable check that step `i` is steady (`l_i = r_{i+1}`). -/
@[expose] def stepSame {n : ℕ} (rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ)) (i : ℕ) : Bool :=
  match rows[i]?, rows[i + 1]? with | some a, some b => a.1 == b.2.1 | _, _ => false

end ComputableStepper

/-! ### Section 2: Soundness of Stepper, Orbit Trace, and Steady/Unsteady Checks -/

section Soundness

private lemma mkVerts_mem {n : ℕ} {V : Fin n → ℤ × ℤ} {Q : Polygon Plane n}
    (hQV : ∀ i : Fin n, Q i = !₂[((V i).1 : ℝ), (V i).2])
    {k : Fin n} {q0 q1 u0 u1 v0 v1 : ℤ}
    (hmem : (k, q0, q1, u0, u1, v0, v1) ∈ mkVerts V) :
    Q k = !₂[(q0 : ℝ), q1] ∧
      Q k - Q ((finRotate n).symm k) = !₂[(u0 : ℝ), u1] ∧
      Q (finRotate n k) - Q k = !₂[(v0 : ℝ), v1] := by
  rw [mkVerts, List.mem_map] at hmem
  obtain ⟨k', -, heq⟩ := hmem
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hQV k', ?_, ?_⟩ <;> ext c <;> fin_cases c <;>
    simp [hQV, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma foldl_wedges_inv {n : ℕ} {Q : Polygon Plane n}
    {D : ℕ} (hD : 0 < D) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {x : Plane}
    {x0 x1 : AF} (hx0 : x0.rep D u v (x 0)) (hx1 : x1.rep D u v (x 1))
    (verts : List (Fin n × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))
    (hverts : ∀ e ∈ verts,
      Q e.1 = !₂[(e.2.1 : ℝ), e.2.2.1] ∧
      Q e.1 - Q ((finRotate n).symm e.1) = !₂[(e.2.2.2.1 : ℝ), e.2.2.2.2.1] ∧
      Q (finRotate n e.1) - Q e.1 = !₂[(e.2.2.2.2.2.1 : ℝ), e.2.2.2.2.2.2])
    (acc : List (Fin n) × List (Fin n))
    (hacc : (∀ r ∈ acc.1, x ∈ rightVertexWedge Q r) ∧
      (∀ l ∈ acc.2, x ∈ leftVertexWedge Q l)) :
    let res := verts.foldl
      (fun (acc : List (Fin n) × List (Fin n)) (k, q0, q1, u0, u1, v0, v1) ↦
        let dx0 := afSubInt D x0 q0; let dx1 := afSubInt D x1 q1
        let au := afAreaInt D u0 u1 dx0 dx1; let av := afAreaInt D v0 v1 dx0 dx1
        let rs := if au.hi < 0 && 0 < av.lo then k :: acc.1 else acc.1
        let ls := if 0 < au.lo && av.hi < 0 then k :: acc.2 else acc.2
        (rs, ls)) acc
    (∀ r ∈ res.1, x ∈ rightVertexWedge Q r) ∧
      (∀ l ∈ res.2, x ∈ leftVertexWedge Q l) := by
  induction verts generalizing acc with
  | nil => exact hacc
  | cons e tl ih =>
    rcases e with ⟨k, q0, q1, u0, u1, v0, v1⟩
    have he := hverts _ List.mem_cons_self
    dsimp only at he
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hdx0 : (afSubInt D x0 q0).rep D u v ((x - Q k) 0) := by
      simpa [he.1, PiLp.sub_apply] using afSubInt_rep q0 hx0
    have hdx1 : (afSubInt D x1 q1).rep D u v ((x - Q k) 1) := by
      simpa [he.1, PiLp.sub_apply] using afSubInt_rep q1 hx1
    have hau : (afAreaInt D u0 u1 (afSubInt D x0 q0) (afSubInt D x1 q1)).rep D u v
        (areaForm (Q k - Q ((finRotate n).symm k)) (x - Q k)) := by
      simpa only [stdPlaneOrientation_areaForm_apply, he.2.1, Matrix.cons_val_zero,
        Matrix.cons_val_one] using afAreaInt_rep u0 u1 hdx0 hdx1
    have hav : (afAreaInt D v0 v1 (afSubInt D x0 q0) (afSubInt D x1 q1)).rep D u v
        (areaForm (Q (finRotate n k) - Q k) (x - Q k)) := by
      simpa only [stdPlaneOrientation_areaForm_apply, he.2.2, Matrix.cons_val_zero,
        Matrix.cons_val_one] using afAreaInt_rep v0 v1 hdx0 hdx1
    apply ih (fun e' he' ↦ hverts e' (List.mem_cons_of_mem _ he'))
    constructor
    · intro r hr
      dsimp only at hr
      split_ifs at hr with hcond
      · rcases List.mem_cons.mp hr with hrk | hr'
        · subst hrk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hhi : (D : ℝ) * areaForm (Q r - Q ((finRotate n).symm r)) (x - Q r) < 0 :=
            lt_of_le_of_lt (AF.mul_le_hi hu hv hau) (by exact_mod_cast hcond.1)
          have hlo : 0 < (D : ℝ) * areaForm (Q (finRotate n r) - Q r) (x - Q r) :=
            lt_of_lt_of_le (by exact_mod_cast hcond.2) (AF.lo_le_mul hu hv hav)
          exact mem_rightVertexWedge_iff.mpr
            ⟨((mul_neg_iff.mp hhi).resolve_right fun h ↦ lt_asymm hD_pos h.1).2,
              pos_of_mul_pos_right hlo hD_pos.le⟩
        · exact hacc.1 r hr'
      · exact hacc.1 r hr
    · intro l hl
      dsimp only at hl
      split_ifs at hl with hcond
      · rcases List.mem_cons.mp hl with hlk | hl'
        · subst hlk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlo : 0 < (D : ℝ) * areaForm (Q l - Q ((finRotate n).symm l)) (x - Q l) :=
            lt_of_lt_of_le (by exact_mod_cast hcond.1) (AF.lo_le_mul hu hv hau)
          have hhi : (D : ℝ) * areaForm (Q (finRotate n l) - Q l) (x - Q l) < 0 :=
            lt_of_le_of_lt (AF.mul_le_hi hu hv hav) (by exact_mod_cast hcond.2)
          exact mem_leftVertexWedge_iff.mpr
            ⟨(pos_of_mul_pos_right hlo hD_pos.le).le,
              ((mul_neg_iff.mp hhi).resolve_right fun h ↦ lt_asymm hD_pos h.1).2⟩
        · exact hacc.2 l hl'
      · exact hacc.2 l hl

/-- Soundness of `findVertexWedgesFast`: certifies `IsOneStepNonsingular`, `leftVertex`, and
`rightVertex`. -/
theorem findVertexWedgesFast_sound {n : ℕ} [NeZero n] {V : Fin n → ℤ × ℤ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hQV : ∀ i : Fin n, Q i = !₂[((V i).1 : ℝ), (V i).2])
    {D : ℕ} (hD : 0 < D) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {x : Plane}
    {x0 x1 : AF} (hx0 : x0.rep D u v (x 0)) (hx1 : x1.rep D u v (x 1))
    {l r : Fin n} (hres : findVertexWedgesFast (mkVerts V) D x0 x1 = some (l, r)) :
    IsOneStepNonsingular (Q.hull ℝ) x ∧ leftVertex Q x = l ∧ rightVertex Q x = r := by
  have hinv := foldl_wedges_inv (Q := Q) hD hu hv hx0 hx1 (mkVerts V)
    (fun _ he ↦ mkVerts_mem hQV he) ([], [])
    ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  dsimp only [findVertexWedgesFast] at hres
  set res := (mkVerts V).foldl _ ([], [])
  change (match res.1, res.2 with
    | [r], [l] => some (l, r) | _, _ => none) = some (l, r) at hres
  rcases hr1 : res.1 with _ | ⟨r', t1⟩ <;> rcases hr2 : res.2 with _ | ⟨l', t2⟩ <;>
    simp only [hr1, hr2] at hres
  · cases hres
  · cases hres
  · cases hres
  · cases t1 <;> cases t2 <;> simp only at hres
    · simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨hl_eq, hr_eq⟩ := hres
      rw [hr_eq] at hr1; rw [hl_eq] at hr2
      have hr_w : x ∈ rightVertexWedge Q r := hinv.1 r (hr1 ▸ List.mem_cons_self)
      have hl_w : x ∈ leftVertexWedge Q l := hinv.2 l (hr2 ▸ List.mem_cons_self)
      obtain ⟨hx_ns, hx_r⟩ := (mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hr_w
      obtain ⟨_, hx_l⟩ := (mem_leftVertexWedge_iff_leftVertex_eq hQ).mp hl_w
      exact ⟨hx_ns, hx_l, hx_r⟩
    · cases hres
    · cases hres
    · cases hres

private lemma estMax_mem_aux {n : ℕ} (rIdx : Fin n) (twoC : ℤ)
    (all xs : List (Fin n × AF × AF)) (hxs : List.Subset xs all)
    (best : Option (ℤ × Fin n × AF × AF))
    (hbest : ∀ n0 bk bX bY, best = some (n0, bk, bX, bY) →
      bk ≠ rIdx ∧ (bk, bX, bY) ∈ all) :
    ∀ n0 bk bX bY,
      xs.foldl (fun (best : Option (ℤ × Fin n × AF × AF)) (k, X, Y) ↦
        if k == rIdx then best else
          let num := X.c + (fastSqrt (Int.toNat (twoC * Y.c + X.c * X.c + Y.c * Y.c)))
          let den := twoC + Y.c
          match best with
          | none => some (num, k, X, Y)
          | some (bNum, _bk, _bX, bY) =>
            let bDen := twoC + bY.c
            if bNum * den < num * bDen then some (num, k, X, Y) else best) best =
        some (n0, bk, bX, bY) →
      bk ≠ rIdx ∧ (bk, bX, bY) ∈ all := by
  induction xs generalizing best with
  | nil => exact hbest
  | cons hd tl ih =>
    rcases hd with ⟨k, X, Y⟩
    dsimp only [List.foldl_cons]
    refine ih (fun e he ↦ hxs (List.mem_cons_of_mem _ he)) _ fun n1 bk1 bX1 bY1 h1 ↦ ?_
    split_ifs at h1 with hk
    · exact hbest n1 bk1 bX1 bY1 h1
    · have hne_k : k ≠ rIdx := by simpa [beq_iff_eq] using hk
      have hmem_k : (k, X, Y) ∈ all := hxs List.mem_cons_self
      cases hb : best with
      | none =>
        rw [hb] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, rfl, rfl, rfl⟩; exact ⟨hne_k, hmem_k⟩
      | some b =>
        rcases b with ⟨bNum, bk0, bX0, bY0⟩
        rw [hb] at h1; dsimp only at h1
        split_ifs at h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, rfl, rfl, rfl⟩; exact ⟨hne_k, hmem_k⟩
        · exact hbest n1 bk1 bX1 bY1 (hb.trans h1)

/-- Soundness of `afBilliardStep`: certifies non-singularity, visible vertices, and `AF.rep`
enclosure of `outerLengthBilliard (Q.hull ℝ) x`. -/
theorem afBilliardStep_sound {n : ℕ} [NeZero n] {V : Fin n → ℤ × ℤ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hQV : ∀ i : Fin n, Q i = !₂[((V i).1 : ℝ), (V i).2])
    {D : ℕ} (hD : 0 < D) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {x : Plane}
    {x0 x1 : AF} (hx0 : x0.rep D u v (x 0)) (hx1 : x1.rep D u v (x 1))
    {step : Fin n × Fin n × AF × AF}
    (hres : afBilliardStep V (mkVerts V) D x0 x1 = some step) :
    IsOneStepNonsingular (Q.hull ℝ) x ∧
      leftVertex Q x = step.1 ∧ rightVertex Q x = step.2.1 ∧
      step.2.2.1.rep D u v ((outerLengthBilliard (Q.hull ℝ) x) 0) ∧
      step.2.2.2.rep D u v ((outerLengthBilliard (Q.hull ℝ) x) 1) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  dsimp only [afBilliardStep] at hres
  cases hfw : findVertexWedgesFast (mkVerts V) D x0 x1 with
  | none => rw [hfw] at hres; cases hres
  | some lr =>
    rcases lr with ⟨lIdx, rIdx⟩
    rw [hfw] at hres; dsimp only at hres
    obtain ⟨hx_ns, hxl, hxr⟩ := findVertexWedgesFast_sound hQ hQV hD hu hv hx0 hx1 hfw
    set pr := V rIdx; set pl := V lIdx
    have hpr_eq : Q rIdx = !₂[(pr.1 : ℝ), pr.2] := hQV rIdx
    have hpl_eq : Q lIdx = !₂[(pl.1 : ℝ), pl.2] := hQV lIdx
    have hp_eq : rightTouchPoint (Q.hull ℝ) x = Q rIdx :=
      (apply_rightVertex_eq_rightTouchPoint hQ hx_ns).symm.trans (hxr ▸ rfl)
    have hxp_ne : x ≠ Q rIdx := fun h ↦ hx_ns.notMem (h ▸ Q.apply_mem_hull ℝ rIdx)
    have hxl_ne : x ≠ Q lIdx := fun h ↦ hx_ns.notMem (h ▸ Q.apply_mem_hull ℝ lIdx)
    have hL2_pos : 0 < dist x (Q rIdx) := dist_pos.mpr hxp_ne
    have hL1_pos : 0 < dist x (Q lIdx) := dist_pos.mpr hxl_ne
    set dr0 := afSubFromInt D pr.1 x0; set dr1 := afSubFromInt D pr.2 x1
    set dl0 := afSubFromInt D pl.1 x0; set dl1 := afSubFromInt D pl.2 x1
    have hdr0 : dr0.rep D u v ((Q rIdx - x) 0) := by
      simpa [hpr_eq, PiLp.sub_apply] using afSubFromInt_rep pr.1 hx0
    have hdr1 : dr1.rep D u v ((Q rIdx - x) 1) := by
      simpa [hpr_eq, PiLp.sub_apply] using afSubFromInt_rep pr.2 hx1
    have hdl0 : dl0.rep D u v ((Q lIdx - x) 0) := by
      simpa [hpl_eq, PiLp.sub_apply] using afSubFromInt_rep pl.1 hx0
    have hdl1 : dl1.rep D u v ((Q lIdx - x) 1) := by
      simpa [hpl_eq, PiLp.sub_apply] using afSubFromInt_rep pl.2 hx1
    have hr_sq : (afAdd (afMul D dr0 dr0) (afMul D dr1 dr1)).rep D u v
        (dist x (Q rIdx) ^ 2) := by
      rw [dist_comm, dist_eq_norm, norm_sq_fin2, sq ((Q rIdx - x) 0), sq ((Q rIdx - x) 1)]
      exact afAdd_rep (afMul_rep hD hu hv hdr0 hdr0) (afMul_rep hD hu hv hdr1 hdr1)
    have hl_sq : (afAdd (afMul D dl0 dl0) (afMul D dl1 dl1)).rep D u v
        (dist x (Q lIdx) ^ 2) := by
      rw [dist_comm, dist_eq_norm, norm_sq_fin2, sq ((Q lIdx - x) 0), sq ((Q lIdx - x) 1)]
      exact afAdd_rep (afMul_rep hD hu hv hdl0 hdl0) (afMul_rep hD hu hv hdl1 hdl1)
    cases hsL2 : afSqrtPos D (afAdd (afMul D dr0 dr0) (afMul D dr1 dr1)) with
    | none => rw [hsL2] at hres; cases hres
    | some L2 =>
      cases hsL1 : afSqrtPos D (afAdd (afMul D dl0 dl0) (afMul D dl1 dl1)) with
      | none => rw [hsL2, hsL1] at hres; cases hres
      | some L1 =>
        rw [hsL2, hsL1] at hres; dsimp only at hres
        have hL2 : L2.rep D u v (dist x (Q rIdx)) := by
          have := (afSqrtPos_rep hD hu hv hr_sq hsL2).2
          rwa [Real.sqrt_sq dist_nonneg] at this
        have hL1 : L1.rep D u v (dist x (Q lIdx)) := by
          have := (afSqrtPos_rep hD hu hv hl_sq hsL1).2
          rwa [Real.sqrt_sq dist_nonneg] at this
        set dotRaw := afInner D dl0 dl1 dr0 dr1
        set aRaw := afNeg (afAreaInt D (pl.1 - pr.1) (pl.2 - pr.2) dr0 dr1)
        set denomRho := afMul D L2 (afAdd (afMul D L1 L2) dotRaw)
        have hdot : dotRaw.rep D u v (inner ℝ (Q lIdx - x) (Q rIdx - x)) :=
          afInner_rep hD hu hv hdl0 hdl1 hdr0 hdr1
        have haRaw_eq : -((pl.1 - pr.1 : ℤ) * (Q rIdx - x) 1 -
            (pl.2 - pr.2 : ℤ) * (Q rIdx - x) 0) = areaForm (Q rIdx - x) (Q lIdx - x) := by
          simp only [Int.cast_sub, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, hpr_eq,
            hpl_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have haRaw : aRaw.rep D u v (areaForm (Q rIdx - x) (Q lIdx - x)) := by
          have h1 := afNeg_rep (afAreaInt_rep (pl.1 - pr.1) (pl.2 - pr.2) hdr0 hdr1)
          rwa [haRaw_eq] at h1
        have hdenomRho : denomRho.rep D u v (dist x (Q rIdx) *
            (dist x (Q lIdx) * dist x (Q rIdx) + inner ℝ (Q lIdx - x) (Q rIdx - x))) :=
          afMul_rep hD hu hv hL2 (afAdd_rep (afMul_rep hD hu hv hL1 hL2) hdot)
        cases hinvR : afDivPos D aRaw denomRho with
        | none => rw [hinvR] at hres; cases hres
        | some invRho =>
          cases hrho : afDivPos D denomRho aRaw with
          | none => rw [hinvR, hrho] at hres; cases hres
          | some rho =>
            cases hu20 : afDivPos D dr0 L2 with
            | none => rw [hinvR, hrho, hu20] at hres; cases hres
            | some u20 =>
              cases hu21 : afDivPos D dr1 L2 with
              | none => rw [hinvR, hrho, hu20, hu21] at hres; cases hres
              | some u21 =>
                rw [hinvR, hrho, hu20, hu21] at hres; dsimp only at hres
                obtain ⟨hdenom_pos, hinvR_rep⟩ := afDivPos_rep hD hu hv haRaw hdenomRho hinvR
                obtain ⟨haRaw_pos, hrho_rep⟩ := afDivPos_rep hD hu hv hdenomRho haRaw hrho
                have hu20_rep := (afDivPos_rep hD hu hv hdr0 hL2 hu20).2
                have hu21_rep := (afDivPos_rep hD hu hv hdr1 hL2 hu21).2
                set u₂ := (dist x (Q rIdx))⁻¹ • (Q rIdx - x)
                set u₁ := (dist x (Q lIdx))⁻¹ • (Q lIdx - x)
                have hu20_eq : u₂ 0 = (Q rIdx - x) 0 / dist x (Q rIdx) := by
                  simp [u₂, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
                have hu21_eq : u₂ 1 = (Q rIdx - x) 1 / dist x (Q rIdx) := by
                  simp [u₂, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
                rw [← hu20_eq] at hu20_rep; rw [← hu21_eq] at hu21_rep
                have hρ_eq : auxRadius (Q.hull ℝ) x = dist x (Q rIdx) *
                    (dist x (Q lIdx) * dist x (Q rIdx) + inner ℝ (Q lIdx - x) (Q rIdx - x)) /
                    areaForm (Q rIdx - x) (Q lIdx - x) := by
                  have hq₁ : Q lIdx ∈ Q.hull ℝ ∩ (leftSupportLine (Q.hull ℝ) x : Set Plane) :=
                    hxl ▸ apply_leftVertex_mem_inter hQ hx_ns.notMem
                  have haux := auxRadius_eq Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ)
                    hx_ns.notMem hq₁
                  rw [hp_eq] at haux
                  change auxRadius (Q.hull ℝ) x = dist x (Q rIdx) * (1 + inner ℝ u₁ u₂) /
                    areaForm u₂ u₁ at haux
                  have h_inn : inner ℝ u₁ u₂ =
                      inner ℝ (Q lIdx - x) (Q rIdx - x) /
                        (dist x (Q lIdx) * dist x (Q rIdx)) := by
                    dsimp [u₁, u₂]
                    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
                    ring
                  have h_area : areaForm u₂ u₁ =
                      areaForm (Q rIdx - x) (Q lIdx - x) /
                        (dist x (Q lIdx) * dist x (Q rIdx)) := by
                    dsimp [u₁, u₂]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
                  rw [haux, h_inn, h_area]
                  field_simp [hL1_pos.ne', hL2_pos.ne', haRaw_pos.ne']
                set ρ := auxRadius (Q.hull ℝ) x
                have hρ_pos : 0 < ρ := auxRadius_pos Q.isCompact_hull (Q.convex_hull ℝ)
                  (hull_nonempty hQ) hx_ns.notMem hx_ns.not_collinear
                rw [← hρ_eq] at hrho_rep
                have hinvρ_eq : ρ⁻¹ = areaForm (Q rIdx - x) (Q lIdx - x) / (dist x (Q rIdx) *
                    (dist x (Q lIdx) * dist x (Q rIdx) + inner ℝ (Q lIdx - x) (Q rIdx - x))) := by
                  rw [hρ_eq, inv_div]
                rw [← hinvρ_eq] at hinvR_rep
                set two := afInt D 2
                set twoRho := afMul D two rho
                set rho2 := afMul D rho rho
                set xyList := (List.finRange n).map fun k ↦
                  let (qk0, qk1) := V k
                  let dz0 := qk0 - pr.1; let dz1 := qk1 - pr.2
                  (k, afInnerInt dz0 dz1 u20 u21, afInnerInt dz1 (-dz0) u20 u21)
                have hxy_rep : ∀ k : Fin n,
                    let (qk0, qk1) := V k; let dz0 := qk0 - pr.1; let dz1 := qk1 - pr.2
                    (afInnerInt dz0 dz1 u20 u21).rep D u v (inner ℝ u₂ (Q k - Q rIdx)) ∧
                    (afInnerInt dz1 (-dz0) u20 u21).rep D u v (areaForm u₂ (Q k - Q rIdx)) := by
                  intro k
                  have hdz0 : ((V k).1 : ℝ) - pr.1 = (Q k - Q rIdx) 0 := by
                    simp [hQV k, hpr_eq, PiLp.sub_apply]
                  have hdz1 : ((V k).2 : ℝ) - pr.2 = (Q k - Q rIdx) 1 := by
                    simp [hQV k, hpr_eq, PiLp.sub_apply]
                  constructor
                  · have h1 := afInnerInt_rep ((V k).1 - pr.1) ((V k).2 - pr.2) hu20_rep hu21_rep
                    push_cast at h1; rwa [hdz0, hdz1, ← inner_fin2, real_inner_comm] at h1
                  · have h1 := afInnerInt_rep ((V k).2 - pr.2) (-((V k).1 - pr.1))
                      hu20_rep hu21_rep
                    have h2 : (((V k).2 - pr.2 : ℤ) : ℝ) * u₂ 0 +
                        ((-((V k).1 - pr.1) : ℤ) : ℝ) * u₂ 1 =
                        areaForm u₂ (Q k - Q rIdx) := by
                      push_cast; rw [hdz0, hdz1, stdPlaneOrientation_areaForm_apply]; ring
                    rwa [h2] at h1
                split_ifs at hres with hYall
                set estMax := xyList.foldl _ none
                cases hest : estMax with
                | none => rw [hest] at hres; cases hres
                | some best =>
                  rcases best with ⟨_, bk, bX, bY⟩
                  rw [hest] at hres; dsimp only at hres
                  obtain ⟨hbk_ne, hbk_mem⟩ := estMax_mem_aux rIdx (2 * rho.c) xyList xyList
                    (fun _ h ↦ h) none (fun _ _ _ _ h ↦ by cases h) _ bk bX bY hest
                  have hXY_bk : bX = afInnerInt ((V bk).1 - pr.1) ((V bk).2 - pr.2) u20 u21 ∧
                      bY = afInnerInt ((V bk).2 - pr.2) (-((V bk).1 - pr.1)) u20 u21 := by
                    rw [List.mem_map] at hbk_mem
                    obtain ⟨k', -, heq⟩ := hbk_mem
                    dsimp only at heq
                    simp only [Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
                  have hbX_rep := hXY_bk.1 ▸ (hxy_rep bk).1
                  have hbY_rep := hXY_bk.2 ▸ (hxy_rep bk).2
                  set Xbk := inner ℝ u₂ (Q bk - Q rIdx)
                  set Ybk := areaForm u₂ (Q bk - Q rIdx)
                  have htwo : two.rep D u v 2 := by simpa [two] using afInt_rep D 2 u v
                  have htwoRho : twoRho.rep D u v (2 * ρ) := afMul_rep hD hu hv htwo hrho_rep
                  have hrho2 : rho2.rep D u v (ρ ^ 2) := by
                    simpa [sq] using afMul_rep hD hu hv hrho_rep hrho_rep
                  have hdRad_arg : (afAdd (afAdd (afMul D twoRho bY) (afMul D bX bX))
                      (afMul D bY bY)).rep D u v (2 * ρ * Ybk + Xbk ^ 2 + Ybk ^ 2) := by
                    rw [sq Xbk, sq Ybk]
                    exact afAdd_rep (afAdd_rep (afMul_rep hD hu hv htwoRho hbY_rep)
                      (afMul_rep hD hu hv hbX_rep hbX_rep)) (afMul_rep hD hu hv hbY_rep hbY_rep)
                  cases hdR : afSqrtPos D (afAdd (afAdd (afMul D twoRho bY) (afMul D bX bX))
                      (afMul D bY bY)) with
                  | none => rw [hdR] at hres; cases hres
                  | some dRad =>
                    rw [hdR] at hres; dsimp only at hres
                    have hdRad_rep := (afSqrtPos_rep hD hu hv hdRad_arg hdR).2
                    set denSk := afAdd two (afMul D bY invRho)
                    have hdenSk_rep : denSk.rep D u v (2 + Ybk * ρ⁻¹) :=
                      afAdd_rep htwo (afMul_rep hD hu hv hbY_rep hinvR_rep)
                    cases hsk : afDivPos D (afAdd bX dRad) denSk with
                    | none => rw [hsk] at hres; cases hres
                    | some sk =>
                      rw [hsk] at hres; dsimp only at hres
                      obtain ⟨hdenSk_pos, hsk_div_rep⟩ := afDivPos_rep hD hu hv
                        (afAdd_rep hbX_rep hdRad_rep) hdenSk_rep hsk
                      have hY_nonneg : ∀ k : Fin n, 0 ≤ areaForm u₂ (Q k - Q rIdx) := fun k ↦ by
                        have hall := List.all_eq_true.mp hYall _
                          (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
                        dsimp only at hall
                        have hlo := (AF.lo_le_mul hu hv (hxy_rep k).2)
                        have h0 : (0 : ℝ) ≤ ((afInnerInt ((V k).2 - pr.2)
                            (-((V k).1 - pr.1)) u20 u21).lo : ℝ) := by
                          exact_mod_cast decide_eq_true_eq.mp hall
                        exact nonneg_of_mul_nonneg_right (h0.trans hlo) hD_pos
                      have hsk_val :
                          (Xbk + √(2 * ρ * Ybk + Xbk ^ 2 + Ybk ^ 2)) / (2 + Ybk * ρ⁻¹) =
                            supportHalfTanScale ρ Xbk Ybk := by
                        rw [supportHalfTanScale_def]
                        have hden2 : 2 * ρ + Ybk ≠ 0 := by linarith [hρ_pos, hY_nonneg bk]
                        field_simp [hρ_pos.ne', hden2]
                      have hsk_rep : sk.rep D u v (supportHalfTanScale ρ Xbk Ybk) := by
                        rwa [← hsk_val]
                      split_ifs at hres with hsk_pos okAll
                      injection hres with hstep_eq; subst hstep_eq
                      have hsk_lo_pos : (0 : ℝ) < (sk.lo : ℝ) := by exact_mod_cast hsk_pos
                      have hsbk_pos : 0 < supportHalfTanScale ρ Xbk Ybk :=
                        pos_of_mul_pos_right (lt_of_lt_of_le hsk_lo_pos
                          (AF.lo_le_mul hu hv hsk_rep)) hD_pos.le
                      have hk_max : ∀ k' : Fin n,
                          supportHalfTanScale ρ (inner ℝ u₂ (Q k' - Q rIdx))
                            (areaForm u₂ (Q k' - Q rIdx)) ≤
                          supportHalfTanScale ρ Xbk Ybk := by
                        intro k'
                        by_cases hkb : k' = bk
                        · subst hkb; exact le_rfl
                        · by_cases hkr : k' = rIdx
                          · rw [hkr]
                            have h00 : supportHalfTanScale ρ (inner ℝ u₂ (Q rIdx - Q rIdx))
                                (areaForm u₂ (Q rIdx - Q rIdx)) = 0 := by
                              rw [sub_self, inner_zero_right, map_zero, supportHalfTanScale_def]
                              simp
                            rw [h00]; exact hsbk_pos.le
                          · have hall := List.all_eq_true.mp okAll _
                              (List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩)
                            dsimp only at hall
                            simp only [Bool.or_eq_true, beq_iff_eq, hkb, hkr, false_or,
                              decide_eq_true_eq] at hall
                            set X' := afInnerInt ((V k').1 - pr.1) ((V k').2 - pr.2) u20 u21
                            set Y' := afInnerInt ((V k').2 - pr.2) (-((V k').1 - pr.1)) u20 u21
                            have hs2 : (afMul D sk sk).rep D u v
                                (supportHalfTanScale ρ Xbk Ybk ^ 2) := by
                              simpa [sq] using afMul_rep hD hu hv hsk_rep hsk_rep
                            have hpoly_rep : (afSub (afSub (afMul D (afAdd twoRho Y')
                                (afMul D sk sk)) (afMul D twoRho (afMul D X' sk)))
                                (afMul D rho2 Y')).rep D u v
                                ((2 * ρ + areaForm u₂ (Q k' - Q rIdx)) *
                                    supportHalfTanScale ρ Xbk Ybk ^ 2 -
                                  2 * ρ * inner ℝ u₂ (Q k' - Q rIdx) *
                                    supportHalfTanScale ρ Xbk Ybk -
                                  ρ ^ 2 * areaForm u₂ (Q k' - Q rIdx)) := by
                              have h1 := afMul_rep hD hu hv
                                (afAdd_rep htwoRho (hxy_rep k').2) hs2
                              have h2 := afMul_rep hD hu hv htwoRho
                                (afMul_rep hD hu hv (hxy_rep k').1 hsk_rep)
                              have h3 := afMul_rep hD hu hv hrho2 (hxy_rep k').2
                              simpa only [mul_assoc] using afSub_rep (afSub_rep h1 h2) h3
                            have hlo_pos : (0 : ℝ) <
                                ((afSub (afSub (afMul D (afAdd twoRho Y') (afMul D sk sk))
                                  (afMul D twoRho (afMul D X' sk))) (afMul D rho2 Y')).lo : ℝ) := by
                              exact_mod_cast hall
                            have hpoly_pos : 0 < (2 * ρ + areaForm u₂ (Q k' - Q rIdx)) *
                                  supportHalfTanScale ρ Xbk Ybk ^ 2 -
                                2 * ρ * inner ℝ u₂ (Q k' - Q rIdx) *
                                  supportHalfTanScale ρ Xbk Ybk -
                                ρ ^ 2 * areaForm u₂ (Q k' - Q rIdx) :=
                              pos_of_mul_pos_right (lt_of_lt_of_le hlo_pos
                                (AF.lo_le_mul hu hv hpoly_rep)) hD_pos.le
                            exact ((supportHalfTanScale_lt_iff hρ_pos (hY_nonneg k')
                              hsbk_pos).mpr hpoly_pos).le
                      have hstep_eq := outerLengthBilliard_eq_vertex_max hQ hx_ns bk
                        (by dsimp only; rw [hxr]; exact hsbk_pos)
                        (by intro k'; dsimp only; rw [hxr]; exact hk_max k')
                      dsimp only at hstep_eq
                      rw [hxr] at hstep_eq
                      refine ⟨hx_ns, hxl, hxr, ?_, ?_⟩
                      · have hq0 : Q rIdx 0 = (pr.1 : ℝ) := by rw [hpr_eq]; rfl
                        have hy0_eq : outerLengthBilliard (Q.hull ℝ) x 0 =
                            (pr.1 : ℝ) + supportHalfTanScale ρ Xbk Ybk * u₂ 0 := by
                          rw [hstep_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq0]
                        rw [hy0_eq]
                        exact afAdd_rep (afInt_rep D pr.1 u v)
                          (afMul_rep hD hu hv hsk_rep hu20_rep)
                      · have hq1 : Q rIdx 1 = (pr.2 : ℝ) := by rw [hpr_eq]; rfl
                        have hy1_eq : outerLengthBilliard (Q.hull ℝ) x 1 =
                            (pr.2 : ℝ) + supportHalfTanScale ρ Xbk Ybk * u₂ 1 := by
                          rw [hstep_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq1]
                        rw [hy1_eq]
                        exact afAdd_rep (afInt_rep D pr.2 u v)
                          (afMul_rep hD hu hv hsk_rep hu21_rep)

/-- Soundness of `runAFOrbitAux`. -/
theorem runAFOrbitAux_sound {n : ℕ} [NeZero n] {V : Fin n → ℤ × ℤ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hQV : ∀ i : Fin n, Q i = !₂[((V i).1 : ℝ), (V i).2])
    {D : ℕ} (hD : 0 < D) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (verts : List (Fin n × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (hverts : verts = mkVerts V)
    (steps : ℕ) (acc : List (Fin n × Fin n × AF × AF)) (x : Plane) (x0 x1 : AF)
    (hx0 : x0.rep D u v (x 0)) (hx1 : x1.rep D u v (x 1))
    {res : List (Fin n × Fin n × AF × AF)} {fx0 fx1 : AF}
    (hres : runAFOrbitAux V verts D acc x0 x1 steps = some (res, fx0, fx1)) :
    ∃ tail : List (Fin n × Fin n × AF × AF), res = acc.reverse ++ tail ∧ tail.length = steps ∧
      (∀ k (hk : k < tail.length),
        IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x) ∧
        leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = (tail[k]).1 ∧
        rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = (tail[k]).2.1 ∧
        (tail[k]).2.2.1.rep D u v ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 0) ∧
        (tail[k]).2.2.2.rep D u v ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 1)) ∧
      fx0.rep D u v ((outerLengthBilliard (Q.hull ℝ))^[steps] x 0) ∧
      fx1.rep D u v ((outerLengthBilliard (Q.hull ℝ))^[steps] x 1) := by
  subst hverts
  induction steps generalizing acc x x0 x1 with
  | zero =>
    dsimp only [runAFOrbitAux] at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl⟩
    exact ⟨[], (List.append_nil _).symm, rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim, hx0, hx1⟩
  | succ m ih =>
    dsimp only [runAFOrbitAux] at hres
    cases hs : afBilliardStep V (mkVerts V) D x0 x1 with
    | none => rw [hs] at hres; cases hres
    | some step =>
      rw [hs] at hres
      obtain ⟨hx_ns, hxl, hxr, hy0, hy1⟩ := afBilliardStep_sound hQ hQV hD hu hv hx0 hx1 hs
      obtain ⟨tail, hres_eq, hlen, htail, hfx0, hfx1⟩ :=
        ih (step :: acc) (outerLengthBilliard (Q.hull ℝ) x) step.2.2.1 step.2.2.2 hy0 hy1 hres
      refine ⟨step :: tail, ?_, by simp [hlen], ?_, ?_, ?_⟩
      · rw [hres_eq, List.reverse_cons, List.append_assoc, List.singleton_append]
      · intro k hk
        cases k with
        | zero =>
          simpa only [Function.iterate_zero, id_eq, Function.iterate_one, List.getElem_cons_zero]
            using ⟨hx_ns, hxl, hxr, hy0, hy1⟩
        | succ k' =>
          have hk' : k' < tail.length := Nat.lt_of_succ_lt_succ hk
          have ht := htail k' hk'
          simpa only [Function.iterate_succ_apply, List.getElem_cons_succ] using ht
      · simpa only [Function.iterate_succ_apply] using hfx0
      · simpa only [Function.iterate_succ_apply] using hfx1

/-- Soundness of `verifyAFOrbit`: extracts the checked row table with non-singularity, visible
vertices, and interval bounds along the `steps`-step orbit of `x`. -/
theorem verifyAFOrbit_sound {n : ℕ} [NeZero n] {V : Fin n → ℤ × ℤ} {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hQV : ∀ i : Fin n, Q i = !₂[((V i).1 : ℝ), (V i).2])
    {D : ℕ} (hD : 0 < D) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {x : Plane}
    {c0 a10 a20 : ℤ} {e0 : ℕ} {c1 a11 a21 : ℤ} {e1 : ℕ}
    (hx0 : |(D : ℝ) * x 0 - (c0 + a10 * u + a20 * v)| ≤ e0)
    (hx1 : |(D : ℝ) * x 1 - (c1 + a11 * u + a21 * v)| ≤ e1)
    {steps : ℕ} {check : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ) → Bool}
    (hver : verifyAFOrbit V D c0 a10 a20 e0 c1 a11 a21 e1 steps check = true) :
    ∃ rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ),
      rows.length = steps ∧ check rows = true ∧
      ∀ k (hk : k < rows.length),
        let row := rows[k]
        IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x) ∧
        leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = row.1 ∧
        rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = row.2.1 ∧
        (row.2.2.1 : ℝ) ≤ (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 0) ∧
        (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 0) ≤ row.2.2.2.1 ∧
        (row.2.2.2.2.1 : ℝ) ≤ (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 1) ∧
        (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 1) ≤ row.2.2.2.2.2 := by
  dsimp only [verifyAFOrbit] at hver
  cases hrun : runAFOrbit V D ⟨c0, a10, a20, e0⟩ ⟨c1, a11, a21, e1⟩ steps with
  | none => rw [hrun] at hver; cases hver
  | some out =>
    rcases out with ⟨res, fx0, fx1⟩
    rw [hrun] at hver
    obtain ⟨tail, hres_eq, hlen, htail, -, -⟩ := runAFOrbitAux_sound hQ hQV hD hu hv
      (mkVerts V) rfl steps [] x ⟨c0, a10, a20, e0⟩ ⟨c1, a11, a21, e1⟩
      (AF.rep_iff.mpr hx0) (AF.rep_iff.mpr hx1) hrun
    rw [List.reverse_nil, List.nil_append] at hres_eq
    subst hres_eq
    refine ⟨res.map fun s ↦ (s.1, s.2.1, s.2.2.1.lo, s.2.2.1.hi, s.2.2.2.lo, s.2.2.2.hi),
      by simp [hlen], hver, fun k hk ↦ ?_⟩
    have hk' : k < res.length := by simpa using hk
    obtain ⟨hx_ns, hxl, hxr, hy0, hy1⟩ := htail k hk'
    simpa only [List.getElem_map] using ⟨hx_ns, hxl, hxr, AF.lo_le_mul hu hv hy0,
      AF.mul_le_hi hu hv hy0, AF.lo_le_mul hu hv hy1, AF.mul_le_hi hu hv hy1⟩

/-- Soundness of `orbitBoxes`: every box `(orbitBoxes init rows)[k]?` encloses `T^[k] x`. -/
theorem orbitBoxes_sound {n : ℕ} [NeZero n] {Q : Polygon Plane n} {D : ℕ}
    (init : ℤ × ℤ × ℤ × ℤ) {x : Plane} (hx_init : inScaledBox D init x)
    {rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ)}
    (hrows : ∀ k (hk : k < rows.length),
      let row := rows[k]
      IsOneStepNonsingular (Q.hull ℝ) ((outerLengthBilliard (Q.hull ℝ))^[k] x) ∧
      leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = row.1 ∧
      rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = row.2.1 ∧
      (row.2.2.1 : ℝ) ≤ (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 0) ∧
      (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 0) ≤ row.2.2.2.1 ∧
      (row.2.2.2.2.1 : ℝ) ≤ (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 1) ∧
      (D : ℝ) * ((outerLengthBilliard (Q.hull ℝ))^[k + 1] x 1) ≤ row.2.2.2.2.2) :
    ∀ k ≤ rows.length, ∃ b, (orbitBoxes init rows)[k]? = some b ∧
      inScaledBox D b ((outerLengthBilliard (Q.hull ℝ))^[k] x) := by
  intro k hk
  cases k with
  | zero => exact ⟨init, rfl, hx_init⟩
  | succ j =>
    have hj : j < rows.length := Nat.lt_of_succ_le hk
    have hrow := hrows j hj
    refine ⟨(rows[j].2.2.1, rows[j].2.2.2.1, rows[j].2.2.2.2.1, rows[j].2.2.2.2.2), ?_,
      inScaledBox_iff.mpr hrow.2.2.2⟩
    simp [orbitBoxes, List.getElem?_map, List.getElem?_eq_getElem hj]

/-- Soundness of `stepDiff`. -/
theorem stepDiff_sound {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
    {rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ)}
    (hrows : ∀ k (hk : k < rows.length),
      leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = rows[k].1 ∧
      rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = rows[k].2.1)
    {i : ℕ} (hi1 : i + 1 < rows.length) (h : stepDiff rows i = true) :
    IsUnsteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x) := by
  dsimp only [stepDiff] at h
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi1] at h
  have hne : rows[i].1 ≠ rows[i + 1].2.1 := by simpa using h
  rw [isUnsteady_iff, (hrows i (by omega)).1, ← Function.iterate_succ_apply'
    (outerLengthBilliard (Q.hull ℝ)) i x, (hrows (i + 1) hi1).2]
  exact hne

/-- Soundness of `stepSame`. -/
theorem stepSame_sound {n : ℕ} [NeZero n] {Q : Polygon Plane n} {x : Plane}
    {rows : List (Fin n × Fin n × ℤ × ℤ × ℤ × ℤ)}
    (hrows : ∀ k (hk : k < rows.length),
      leftVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = rows[k].1 ∧
      rightVertex Q ((outerLengthBilliard (Q.hull ℝ))^[k] x) = rows[k].2.1)
    {i : ℕ} (hi1 : i + 1 < rows.length) (h : stepSame rows i = true) :
    IsSteady Q ((outerLengthBilliard (Q.hull ℝ))^[i] x) := by
  dsimp only [stepSame] at h
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi1] at h
  have heq : rows[i].1 = rows[i + 1].2.1 := by simpa using h
  rw [isSteady_iff, (hrows i (by omega)).1, ← Function.iterate_succ_apply'
    (outerLengthBilliard (Q.hull ℝ)) i x, (hrows (i + 1) hi1).2]
  exact heq

end Soundness

end Papers.arxiv_2510_11869
