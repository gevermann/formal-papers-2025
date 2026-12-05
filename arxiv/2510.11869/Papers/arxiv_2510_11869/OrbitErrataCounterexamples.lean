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

public import Papers.arxiv_2510_11869.AffineFormBilliard
public import Papers.arxiv_2510_11869.SquarePieces

/-!
# Verified Open-Box Certificates for Orbit Errata Counterexamples

This module establishes the verified open-box outer length billiard orbit certificates for the
counterexamples to literal statements in Lael Edwards-Costa, *Outer length billiards on polygons*
(`arXiv:2510.11869v1`), proved under standard Lean axioms using the affine-form stepper in
`Papers/arxiv-2510.11869/AffineFormBilliard.lean`:

* `stdSquare_cross_cert`: open box around `(-100, -4)` on `stdSquare` (steady at step `0`, with
  `x₂` crossing the clockwise bottom side extension).
* `stdSquare_unsteady_count_cert`: open box around `(-24, -3/2)` on `stdSquare` (`10` distinct
  unsteady points in a single once-around orbit of `2N = 62` steps).
* `smallTri_steady_runs_cert`: open box around `(18, 1/5)` on `smallTri` (`6` unsteady cuts
  yielding `7 > 2 * 3` maximal steady runs in a single once-around orbit of `2N = 60` steps).
* `smallTri_unsteady_cert`: open box around `(-17, -10)` on `smallTri` (steady at `x`, bounding
  `T x` and `T (T x)` for the `lem:unsteady` counterexample).
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Section 1: Decidable Kernel Certificates -/

section KernelCertificates

private def sqVerts : Fin 4 → ℤ × ℤ := ![(1, 1), (-1, 1), (-1, -1), (1, -1)]
private def triVerts : Fin 3 → ℤ × ℤ := ![(1, 0), (-1, 1), (-1, -1)]

private lemma sqQV : ∀ i : Fin 4, stdSquare i = !₂[((sqVerts i).1 : ℝ), (sqVerts i).2] := by
  intro i; fin_cases i <;> ext c <;> fin_cases c <;> simp [sqVerts]

private lemma triQV : ∀ i : Fin 3, smallTri i = !₂[((triVerts i).1 : ℝ), (triVerts i).2] := by
  intro i; fin_cases i <;> ext c <;> fin_cases c <;> simp [triVerts]

private def sqCrossCheck (D : ℕ) (rows : List (Fin 4 × Fin 4 × ℤ × ℤ × ℤ × ℤ)) : Bool :=
  rows.length == 2 && stepSame rows 0 &&
    match rows[1]? with
    | some r => r.2.2.2.1 < -(D : ℤ) && -(D : ℤ) < r.2.2.2.2.1
    | none => false

private theorem sqCrossCheck_ok :
    verifyAFOrbit sqVerts (Nat.shiftLeft 1 128)
      (-100 * (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 118) 0 0
      (-4 * (Nat.shiftLeft 1 128)) 0 (Nat.shiftLeft 1 118) 0 2
      (sqCrossCheck (Nat.shiftLeft 1 128)) = true := by
  decide

private def sqUnstIdx : List ℕ := [0, 1, 15, 16, 30, 31, 45, 46, 60, 61]

private def sqUnstCheck (D : ℕ) (init : ℤ × ℤ × ℤ × ℤ)
    (rows : List (Fin 4 × Fin 4 × ℤ × ℤ × ℤ × ℤ)) : Bool :=
  let boxes := orbitBoxes init rows
  rows.length == 63 &&
    (List.range 63).all (fun k ↦
      match boxes[k]? with | some b => afBoxNormSqGt D 512 b | none => false) &&
    (List.range 15).all (fun i ↦
      match boxes[2 * (i + 1)]? with | some b => afBoxAreaNeg init b | none => false) &&
    (List.range 15).all (fun i ↦
      match boxes[2 * (i + 16)]? with | some b => afBoxAreaPos init b | none => false) &&
    (match boxes[62]? with | some b => afBoxAreaNeg init b | none => false) &&
    sqUnstIdx.all (stepDiff rows) &&
    sqUnstIdx.all (fun i ↦ sqUnstIdx.all (fun j ↦
      i == j || match boxes[i]?, boxes[j]? with
        | some a, some b => afBoxDisjoint a b
        | _, _ => false))

private theorem sqUnstCheck_ok :
    let D := Nat.shiftLeft 1 160
    let c0 : ℤ := -24 * D; let c1 : ℤ := -3 * (Nat.shiftLeft 1 159)
    verifyAFOrbit sqVerts D c0 1 0 0 c1 0 1 0 63
      (sqUnstCheck D (c0 - 1, c0 + 1, c1 - 1, c1 + 1)) = true := by
  decide

private def triUnstIdx : List ℕ := [5, 14, 25, 34, 45, 54]

private def triRunsCheck (D : ℕ) (init : ℤ × ℤ × ℤ × ℤ)
    (rows : List (Fin 3 × Fin 3 × ℤ × ℤ × ℤ × ℤ)) : Bool :=
  let boxes := orbitBoxes init rows
  rows.length == 61 &&
    (List.range 61).all (fun k ↦
      match boxes[k]? with | some b => afBoxNormSqGt D 320 b | none => false) &&
    (List.range 14).all (fun i ↦
      match boxes[2 * (i + 1)]? with | some b => afBoxAreaNeg init b | none => false) &&
    (List.range 15).all (fun i ↦
      match boxes[2 * (i + 15)]? with | some b => afBoxAreaPos init b | none => false) &&
    (match boxes[60]? with | some b => afBoxAreaNeg init b | none => false) &&
    (List.range 60).all (fun i ↦
      if triUnstIdx.contains i then stepDiff rows i else stepSame rows i)

private theorem triRunsCheck_ok :
    let D := Nat.shiftLeft 1 160
    let c0 : ℤ := 18 * D; let c1 : ℤ := (D : ℤ) / 5
    verifyAFOrbit triVerts D c0 1 0 0 c1 0 0 1 61
      (triRunsCheck D (c0 - 1, c0 + 1, c1 - 1, c1 + 1)) = true := by
  decide

private def triUnstCheck (D : ℕ) (rows : List (Fin 3 × Fin 3 × ℤ × ℤ × ℤ × ℤ)) : Bool :=
  rows.length == 2 && stepSame rows 0 &&
    match rows[0]?, rows[1]? with
    | some r0, some r1 =>
      r0.1 == 1 && r0.2.1 == 0 &&
        0 < r0.2.2.1 && r0.2.2.2.1 * 10 < 179 * (D : ℤ) &&
        (D : ℤ) < r0.2.2.2.2.1 && r0.2.2.2.2.2 * 5 < 47 * (D : ℤ) &&
        r1.2.2.2.1 * 10 < -201 * (D : ℤ)
    | _, _ => false

private theorem triUnstCheck_ok :
    verifyAFOrbit triVerts (Nat.shiftLeft 1 128)
      (-17 * (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 118) 0 0
      (-10 * (Nat.shiftLeft 1 128)) 0 (Nat.shiftLeft 1 118) 0 2
      (triUnstCheck (Nat.shiftLeft 1 128)) = true := by
  decide

end KernelCertificates

/-! ### Section 2: Public Open-Box Certificates -/

section PublicCertificates

/-- Open-box orbit certificate around `(-100, -4)` on `stdSquare` for the literal
`lem:crossings` counterexample (`IsSteady`, `x₂ 0 < -1`, `-1 < x₂ 1`). -/
theorem stdSquare_cross_cert {x : Plane}
    (hx : x ∈ openBox (-100 - 1 / (2 ^ 10 : ℝ)) (-100 + 1 / (2 ^ 10 : ℝ))
      (-4 - 1 / (2 ^ 10 : ℝ)) (-4 + 1 / (2 ^ 10 : ℝ))) :
    IsOneStepNonsingular (stdSquare.hull ℝ) x ∧
    IsOneStepNonsingular (stdSquare.hull ℝ) (outerLengthBilliard (stdSquare.hull ℝ) x) ∧
    IsSteady stdSquare x ∧
    (outerLengthBilliard (stdSquare.hull ℝ)
      (outerLengthBilliard (stdSquare.hull ℝ) x)) 0 < -1 ∧
    -1 < (outerLengthBilliard (stdSquare.hull ℝ)
      (outerLengthBilliard (stdSquare.hull ℝ) x)) 1 := by
  set D := Nat.shiftLeft 1 128; set r := Nat.shiftLeft 1 118
  have hD_eq : D = 2 ^ 128 := by decide
  have hr_eq : r = 2 ^ 118 := by decide
  have hD : 0 < D := hD_eq ▸ by positivity
  have hr : (0 : ℤ) < r := by exact_mod_cast (show 0 < r from hr_eq ▸ by positivity)
  have hD_val : (D : ℝ) = 2 ^ 128 := by rw [hD_eq]; norm_num
  have hr_val : (r : ℝ) = 2 ^ 118 := by rw [hr_eq]; norm_num
  rw [mem_openBox_iff] at hx
  obtain ⟨u, hu, hu_eq⟩ := openBox_sym_rep hD (-100 * D) r hr (x 0)
    (by push_cast; rw [hD_val, hr_val]; linarith) (by push_cast; rw [hD_val, hr_val]; linarith)
  obtain ⟨v, hv, hv_eq⟩ := openBox_sym_rep hD (-4 * D) r hr (x 1)
    (by push_cast; rw [hD_val, hr_val]; linarith) (by push_cast; rw [hD_val, hr_val]; linarith)
  have hx0 : |(D : ℝ) * x 0 - ((-100 * D : ℤ) + (r : ℤ) * u + (0 : ℤ) * v)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 0 - ((-100 * D : ℤ) + (r : ℤ) * u + (0 : ℤ) * v) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hu_eq
    rw [heq]; simp
  have hx1 : |(D : ℝ) * x 1 - ((-4 * D : ℤ) + (0 : ℤ) * u + (r : ℤ) * v)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 1 - ((-4 * D : ℤ) + (0 : ℤ) * u + (r : ℤ) * v) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hv_eq
    rw [heq]; simp
  obtain ⟨rows, -, hchk, hrows⟩ := verifyAFOrbit_sound isStrictlyPosConvex_stdSquare sqQV hD
    hu hv hx0 hx1 sqCrossCheck_ok
  dsimp only [sqCrossCheck] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hsame⟩, hmatch⟩
  have hx0_ns := (hrows 0 (by omega)).1
  have hx1_ns :
      IsOneStepNonsingular (stdSquare.hull ℝ) (outerLengthBilliard (stdSquare.hull ℝ) x) := by
    simpa using (hrows 1 (by omega)).1
  have hst := stepSame_sound (fun k hk ↦ ⟨(hrows k hk).2.1, (hrows k hk).2.2.1⟩) (by omega) hsame
  rw [List.getElem?_eq_getElem (by omega)] at hmatch
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
  have hrow1 := hrows 1 (by omega)
  dsimp only at hrow1
  rw [Function.iterate_one, Function.iterate_succ_apply', Function.iterate_one] at hrow1
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hx2_0 : (outerLengthBilliard (stdSquare.hull ℝ)
      (outerLengthBilliard (stdSquare.hull ℝ) x)) 0 < -1 := by
    have hlo : (rows[1].2.2.2.1 : ℝ) < -(D : ℝ) := by exact_mod_cast hmatch.1
    nlinarith [hrow1.2.2.2.2.1]
  have hx2_1 : -1 < (outerLengthBilliard (stdSquare.hull ℝ)
      (outerLengthBilliard (stdSquare.hull ℝ) x)) 1 := by
    have hhi : -(D : ℝ) < (rows[1].2.2.2.2.1 : ℝ) := by exact_mod_cast hmatch.2
    nlinarith [hrow1.2.2.2.2.2.1]
  exact ⟨hx0_ns, hx1_ns, by simpa using hst, hx2_0, hx2_1⟩

/-- Open-box orbit certificate around `(-24, -3/2)` on `stdSquare` for `cor:unsteady_count`
(unsteady points) and the `L780-786` jump-sum counterexamples. -/
theorem stdSquare_unsteady_count_cert {x : Plane}
    (hx : x ∈ openBox (-24 - 1 / (2 ^ 160 : ℝ)) (-24 + 1 / (2 ^ 160 : ℝ))
      (-3 / 2 - 1 / (2 ^ 160 : ℝ)) (-3 / 2 + 1 / (2 ^ 160 : ℝ))) :
    let T := outerLengthBilliard (stdSquare.hull ℝ)
    (∀ k ≤ 62, IsOneStepNonsingular (stdSquare.hull ℝ) (T^[k] x)) ∧
    (∀ k ≤ 62, (512 : ℝ) < ‖T^[k] x‖ ^ 2) ∧
    (∀ m ∈ Finset.Icc 1 15, areaForm x (T^[2 * m] x) < 0) ∧
    (∀ m ∈ Finset.Icc 16 30, 0 < areaForm x (T^[2 * m] x)) ∧
    areaForm x (T^[62] x) < 0 ∧
    (∀ i ∈ ({0, 1, 15, 16, 30, 31, 45, 46, 60, 61} : Finset ℕ),
      IsUnsteady stdSquare (T^[i] x)) ∧
    (({0, 1, 15, 16, 30, 31, 45, 46, 60, 61} : Finset ℕ) : Set ℕ).InjOn (fun i ↦ T^[i] x) := by
  set D := Nat.shiftLeft 1 160
  set c0 : ℤ := -24 * D; set c1 : ℤ := -3 * (Nat.shiftLeft 1 159)
  have hD_eq : D = 2 ^ 160 := by decide
  have hc1_eq : c1 = -3 * 2 ^ 159 := by decide
  have hD : 0 < D := hD_eq ▸ by positivity
  have hD_val : (D : ℝ) = 2 ^ 160 := by rw [hD_eq]; norm_num
  have hc0_val : (c0 : ℝ) = -24 * 2 ^ 160 := by dsimp [c0]; push_cast; rw [hD_val]
  have hc1_val : (c1 : ℝ) = -(3 / 2 : ℝ) * 2 ^ 160 := by rw [hc1_eq]; norm_num
  rw [mem_openBox_iff] at hx
  obtain ⟨u, hu, hu_eq⟩ := openBox_sym_rep hD c0 1 one_pos (x 0)
    (by rw [hD_val, hc0_val]; linarith) (by rw [hD_val, hc0_val]; linarith)
  obtain ⟨v, hv, hv_eq⟩ := openBox_sym_rep hD c1 1 one_pos (x 1)
    (by rw [hD_val, hc1_val]; linarith) (by rw [hD_val, hc1_val]; linarith)
  have hx0 : |(D : ℝ) * x 0 - (c0 + (1 : ℤ) * u + (0 : ℤ) * v)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 0 - (c0 + (1 : ℤ) * u + (0 : ℤ) * v) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hu_eq
    rw [heq]; simp
  have hx1 : |(D : ℝ) * x 1 - (c1 + (0 : ℤ) * u + (1 : ℤ) * v)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 1 - (c1 + (0 : ℤ) * u + (1 : ℤ) * v) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hv_eq
    rw [heq]; simp
  obtain ⟨rows, -, hchk, hrows⟩ := verifyAFOrbit_sound isStrictlyPosConvex_stdSquare sqQV hD
    hu hv hx0 hx1 sqUnstCheck_ok
  dsimp only [sqUnstCheck] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hlen, hnorm⟩, hneg1⟩, hpos2⟩, hneg3⟩, hunst⟩, hdisj⟩
  set init : ℤ × ℤ × ℤ × ℤ := (c0 - 1, c0 + 1, c1 - 1, c1 + 1)
  have hx_init : inScaledBox D init x := inScaledBox_iff.mpr
    ⟨by dsimp [init]; push_cast; rw [hD_val, hc0_val]; linarith,
     by dsimp [init]; push_cast; rw [hD_val, hc0_val]; linarith,
     by dsimp [init]; push_cast; rw [hD_val, hc1_val]; linarith,
     by dsimp [init]; push_cast; rw [hD_val, hc1_val]; linarith⟩
  have hboxes := orbitBoxes_sound init hx_init hrows
  obtain ⟨b0, hb0_eq, hb0⟩ := hboxes 0 (by omega)
  have hb0_init : b0 = init := by
    have : (orbitBoxes init rows)[0]? = some init := rfl
    simpa [hb0_eq] using this
  subst hb0_init
  have hidx : ∀ i ∈ ({0, 1, 15, 16, 30, 31, 45, 46, 60, 61} : Finset ℕ), i ∈ sqUnstIdx := by
    intro i hi; simp [sqUnstIdx]; simpa using hi
  refine ⟨fun k hk ↦ (hrows k (by omega)).1, fun k hk ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, ?_,
    fun i hi ↦ ?_, fun i hi j hj heq ↦ ?_⟩
  · obtain ⟨b, hb_eq, hb⟩ := hboxes k (by omega)
    have ha := List.all_eq_true.mp hnorm k (List.mem_range.mpr (by omega))
    rw [hb_eq] at ha; exact afBoxNormSqGt_sound hD hb ha
  · rw [Finset.mem_Icc] at hm
    obtain ⟨b, hb_eq, hb⟩ := hboxes (2 * m) (by omega)
    have ha := List.all_eq_true.mp hneg1 (m - 1) (List.mem_range.mpr (by omega))
    rw [show 2 * (m - 1 + 1) = 2 * m by omega, hb_eq] at ha
    exact afBoxAreaNeg_sound hD hx_init hb ha
  · rw [Finset.mem_Icc] at hm
    obtain ⟨b, hb_eq, hb⟩ := hboxes (2 * m) (by omega)
    have ha := List.all_eq_true.mp hpos2 (m - 16) (List.mem_range.mpr (by omega))
    rw [show 2 * (m - 16 + 16) = 2 * m by omega, hb_eq] at ha
    exact afBoxAreaPos_sound hD hx_init hb ha
  · obtain ⟨b, hb_eq, hb⟩ := hboxes 62 (by omega)
    rw [hb_eq] at hneg3; exact afBoxAreaNeg_sound hD hx_init hb hneg3
  · have hm : i ∈ sqUnstIdx := hidx i hi
    have hi61 : i ≤ 61 := by simp [sqUnstIdx] at hm; omega
    exact stepDiff_sound (fun k hk ↦ ⟨(hrows k hk).2.1, (hrows k hk).2.2.1⟩) (by omega)
      (List.all_eq_true.mp hunst i hm)
  · by_contra hij
    have hmi : i ∈ sqUnstIdx := hidx i (Finset.mem_coe.mp hi)
    have hmj : j ∈ sqUnstIdx := hidx j (Finset.mem_coe.mp hj)
    have hi62 : i ≤ 62 := by simp [sqUnstIdx] at hmi; omega
    have hj62 : j ≤ 62 := by simp [sqUnstIdx] at hmj; omega
    obtain ⟨bi, hbi_eq, hbi⟩ := hboxes i (by omega)
    obtain ⟨bj, hbj_eq, hbj⟩ := hboxes j (by omega)
    have ha := List.all_eq_true.mp (List.all_eq_true.mp hdisj i hmi) j hmj
    simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or] at ha
    rw [hbi_eq, hbj_eq] at ha
    exact afBoxDisjoint_sound hbi hbj ha heq

/-- Open-box orbit certificate around `(18, 1/5)` on `smallTri` for `cor:unsteady_count`
(maximal steady runs). -/
theorem smallTri_steady_runs_cert {x : Plane}
    (hx : x ∈ openBox (18 - 1 / (2 ^ 160 : ℝ)) (18 + 1 / (2 ^ 160 : ℝ))
      (1 / 5 - 1 / (2 ^ 161 : ℝ)) (1 / 5 + 1 / (2 ^ 161 : ℝ))) :
    let T := outerLengthBilliard (smallTri.hull ℝ)
    (∀ k ≤ 60, IsOneStepNonsingular (smallTri.hull ℝ) (T^[k] x)) ∧
    (∀ k ≤ 60, (320 : ℝ) < ‖T^[k] x‖ ^ 2) ∧
    (∀ m ∈ Finset.Icc 1 14, areaForm x (T^[2 * m] x) < 0) ∧
    (∀ m ∈ Finset.Icc 15 29, 0 < areaForm x (T^[2 * m] x)) ∧
    areaForm x (T^[60] x) < 0 ∧
    (∀ i ∈ ({5, 14, 25, 34, 45, 54} : Finset ℕ), IsUnsteady smallTri (T^[i] x)) ∧
    (∀ i < 60, i ∉ ({5, 14, 25, 34, 45, 54} : Finset ℕ) → IsSteady smallTri (T^[i] x)) := by
  set D := Nat.shiftLeft 1 160
  set c0 : ℤ := 18 * D; set c1 : ℤ := (D : ℤ) / 5
  have hD_eq : D = 2 ^ 160 := by decide
  have hc1_eq : 5 * c1 + 1 = D := by decide
  have hD : 0 < D := hD_eq ▸ by positivity
  have hD_val : (D : ℝ) = 2 ^ 160 := by rw [hD_eq]; norm_num
  have hc0_val : (c0 : ℝ) = 18 * 2 ^ 160 := by dsimp [c0]; push_cast; rw [hD_val]
  have hc1_val : (c1 : ℝ) = (2 ^ 160 - 1) / 5 := by
    have : (5 : ℝ) * c1 + 1 = 2 ^ 160 := by rw [← hD_val]; exact_mod_cast hc1_eq
    linarith
  rw [mem_openBox_iff] at hx
  obtain ⟨u, hu, hu_eq⟩ := openBox_sym_rep hD c0 1 one_pos (x 0)
    (by rw [hD_val, hc0_val]; linarith) (by rw [hD_val, hc0_val]; linarith)
  have hx1_bd : |(D : ℝ) * x 1 - c1| ≤ 1 := by
    rw [abs_le, hD_val, hc1_val]; constructor <;> linarith
  have hx0 : |(D : ℝ) * x 0 - (c0 + (1 : ℤ) * u + (0 : ℤ) * 0)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 0 - (c0 + (1 : ℤ) * u + (0 : ℤ) * 0) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hu_eq
    rw [heq]; simp
  have hx1 : |(D : ℝ) * x 1 - (c1 + (0 : ℤ) * u + (0 : ℤ) * 0)| ≤ (1 : ℕ) := by simpa using hx1_bd
  obtain ⟨rows, -, hchk, hrows⟩ := verifyAFOrbit_sound isStrictlyPosConvex_smallTri triQV hD
    hu (by simp) hx0 hx1 triRunsCheck_ok
  dsimp only [triRunsCheck] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hlen, hnorm⟩, hneg1⟩, hpos2⟩, hneg3⟩, hruns⟩
  set init : ℤ × ℤ × ℤ × ℤ := (c0 - 1, c0 + 1, c1 - 1, c1 + 1)
  have hx_init : inScaledBox D init x := inScaledBox_iff.mpr
    ⟨by dsimp [init]; push_cast; rw [hD_val, hc0_val]; linarith,
     by dsimp [init]; push_cast; rw [hD_val, hc0_val]; linarith,
     by dsimp [init]; push_cast; linarith [(abs_le.mp hx1_bd).1],
     by dsimp [init]; push_cast; linarith [(abs_le.mp hx1_bd).2]⟩
  have hboxes := orbitBoxes_sound init hx_init hrows
  have hmem_idx : ∀ i : ℕ, triUnstIdx.contains i = true ↔
      i ∈ ({5, 14, 25, 34, 45, 54} : Finset ℕ) := fun i ↦ by simp [triUnstIdx]
  refine ⟨fun k hk ↦ (hrows k (by omega)).1, fun k hk ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, ?_,
    fun i hi ↦ ?_, fun i hi hni ↦ ?_⟩
  · obtain ⟨b, hb_eq, hb⟩ := hboxes k (by omega)
    have ha := List.all_eq_true.mp hnorm k (List.mem_range.mpr (by omega))
    rw [hb_eq] at ha; exact afBoxNormSqGt_sound hD hb ha
  · rw [Finset.mem_Icc] at hm
    obtain ⟨b, hb_eq, hb⟩ := hboxes (2 * m) (by omega)
    have ha := List.all_eq_true.mp hneg1 (m - 1) (List.mem_range.mpr (by omega))
    rw [show 2 * (m - 1 + 1) = 2 * m by omega, hb_eq] at ha
    exact afBoxAreaNeg_sound hD hx_init hb ha
  · rw [Finset.mem_Icc] at hm
    obtain ⟨b, hb_eq, hb⟩ := hboxes (2 * m) (by omega)
    have ha := List.all_eq_true.mp hpos2 (m - 15) (List.mem_range.mpr (by omega))
    rw [show 2 * (m - 15 + 15) = 2 * m by omega, hb_eq] at ha
    exact afBoxAreaPos_sound hD hx_init hb ha
  · obtain ⟨b, hb_eq, hb⟩ := hboxes 60 (by omega)
    rw [hb_eq] at hneg3; exact afBoxAreaNeg_sound hD hx_init hb hneg3
  · have hi60 : i < 60 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have ha := List.all_eq_true.mp hruns i (List.mem_range.mpr hi60)
    rw [(hmem_idx i).mpr hi] at ha
    exact stepDiff_sound (fun k hk ↦ ⟨(hrows k hk).2.1, (hrows k hk).2.2.1⟩) (by omega) ha
  · have ha := List.all_eq_true.mp hruns i (List.mem_range.mpr hi)
    have hf : triUnstIdx.contains i = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hni ((hmem_idx i).mp ht)
    rw [hf] at ha
    exact stepSame_sound (fun k hk ↦ ⟨(hrows k hk).2.1, (hrows k hk).2.2.1⟩) (by omega) ha

private lemma step_gt_zero {D : ℕ} {r : ℤ} {a : ℝ} (hD : (0 : ℝ) < D)
    (hr : 0 < r) (hle : (r : ℝ) ≤ D * a) : 0 < a :=
  pos_of_mul_pos_right (lt_of_lt_of_le (Int.cast_pos.mpr hr) hle) hD.le

private lemma step_gt_one {D : ℕ} {r : ℤ} {a : ℝ} (hD : (0 : ℝ) < D)
    (hr : (D : ℤ) < r) (hle : (r : ℝ) ≤ D * a) : 1 < a := by
  have hr' : (D : ℝ) < r := by exact_mod_cast hr
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le (by simpa using hr') hle) hD.le

private lemma step_lt_div {D : ℕ} {r c p : ℤ} {a : ℝ} (hD : (0 : ℝ) < D)
    (hc : (0 : ℝ) < c) (hlt : r * c < p * (D : ℤ)) (hle : (D : ℝ) * a ≤ r) :
    a < (p : ℝ) / c := by
  have hlt' : (r : ℝ) * c < p * D := by exact_mod_cast hlt
  have h1 : (D : ℝ) * (a * c) < D * p := by
    calc
      (D : ℝ) * (a * c) = (D * a) * c := by ring
      _ ≤ (r : ℝ) * c := mul_le_mul_of_nonneg_right hle hc.le
      _ < (p : ℝ) * D := hlt'
      _ = (D : ℝ) * p := by ring
  exact (lt_div_iff₀ hc).mpr (lt_of_mul_lt_mul_left h1 hD.le)

/-- Open-box orbit certificate around `(-17, -10)` on `smallTri` for the literal `lem:unsteady`
counterexample. -/
theorem smallTri_unsteady_cert {x : Plane}
    (hx : x ∈ openBox (-17 - 1 / (2 ^ 10 : ℝ)) (-17 + 1 / (2 ^ 10 : ℝ))
      (-10 - 1 / (2 ^ 10 : ℝ)) (-10 + 1 / (2 ^ 10 : ℝ))) :
    let T := outerLengthBilliard (smallTri.hull ℝ)
    IsOneStepNonsingular (smallTri.hull ℝ) x ∧
    IsOneStepNonsingular (smallTri.hull ℝ) (T x) ∧
    IsSteady smallTri x ∧
    leftVertex smallTri x = 1 ∧
    rightVertex smallTri x = 0 ∧
    0 < T x 0 ∧ T x 0 < 179 / 10 ∧
    1 < T x 1 ∧ T x 1 < 47 / 5 ∧
    T (T x) 0 < -201 / 10 := by
  set D := Nat.shiftLeft 1 128; set r := Nat.shiftLeft 1 118
  have hD_eq : D = 2 ^ 128 := by decide
  have hr_eq : r = 2 ^ 118 := by decide
  have hD : 0 < D := hD_eq ▸ by positivity
  have hr : (0 : ℤ) < r := by exact_mod_cast (show 0 < r from hr_eq ▸ by positivity)
  have hD_val : (D : ℝ) = 2 ^ 128 := by rw [hD_eq]; norm_num
  have hr_val : (r : ℝ) = 2 ^ 118 := by rw [hr_eq]; norm_num
  rw [mem_openBox_iff] at hx
  obtain ⟨u, hu, hu_eq⟩ := openBox_sym_rep hD (-17 * D) r hr (x 0)
    (by push_cast; rw [hD_val, hr_val]; linarith) (by push_cast; rw [hD_val, hr_val]; linarith)
  obtain ⟨v, hv, hv_eq⟩ := openBox_sym_rep hD (-10 * D) r hr (x 1)
    (by push_cast; rw [hD_val, hr_val]; linarith) (by push_cast; rw [hD_val, hr_val]; linarith)
  have hx0 : |(D : ℝ) * x 0 - ((-17 * D : ℤ) + (r : ℤ) * u + (0 : ℤ) * v)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 0 - ((-17 * D : ℤ) + (r : ℤ) * u + (0 : ℤ) * v) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hu_eq
    rw [heq]; simp
  have hx1 : |(D : ℝ) * x 1 - ((-10 * D : ℤ) + (0 : ℤ) * u + (r : ℤ) * v)| ≤ (0 : ℕ) := by
    have heq : (D : ℝ) * x 1 - ((-10 * D : ℤ) + (0 : ℤ) * u + (r : ℤ) * v) = 0 := by
      simp only [Int.cast_zero, zero_mul, add_zero]; exact hv_eq
    rw [heq]; simp
  obtain ⟨rows, -, hchk, hrows⟩ := verifyAFOrbit_sound isStrictlyPosConvex_smallTri triQV hD
    hu hv hx0 hx1 triUnstCheck_ok
  dsimp only [triUnstCheck] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hsame⟩, hmatch⟩
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨hl0, hr0⟩, hx1_0lo⟩, hx1_0hi⟩, hx1_1lo⟩, hx1_1hi⟩, hx2_0⟩
  have hrow0 := hrows 0 (by omega); have hrow1 := hrows 1 (by omega)
  dsimp only at hrow0 hrow1
  rw [Function.iterate_zero, id_eq, zero_add, Function.iterate_one] at hrow0
  rw [Function.iterate_one, Function.iterate_succ_apply', Function.iterate_one] at hrow1
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hst := stepSame_sound (fun k hk ↦ ⟨(hrows k hk).2.1, (hrows k hk).2.2.1⟩) (by omega) hsame
  refine ⟨hrow0.1, by simpa using hrow1.1, by simpa using hst, hrow0.2.1.trans hl0,
    hrow0.2.2.1.trans hr0,
    step_gt_zero hD_pos hx1_0lo hrow0.2.2.2.1,
    ?_,
    step_gt_one hD_pos hx1_1lo hrow0.2.2.2.2.2.1,
    ?_,
    ?_⟩
  · simpa only [Int.cast_ofNat] using
      step_lt_div (c := (10 : ℤ)) (p := (179 : ℤ)) hD_pos (by norm_num) hx1_0hi hrow0.2.2.2.2.1
  · simpa only [Int.cast_ofNat] using
      step_lt_div (c := (5 : ℤ)) (p := (47 : ℤ)) hD_pos (by norm_num) hx1_1hi hrow0.2.2.2.2.2.2
  · simpa only [Int.cast_neg, Int.cast_ofNat] using
      step_lt_div (c := (10 : ℤ)) (p := (-201 : ℤ)) hD_pos (by norm_num) hx2_0 hrow1.2.2.2.2.1

end PublicCertificates

end Papers.arxiv_2510_11869
