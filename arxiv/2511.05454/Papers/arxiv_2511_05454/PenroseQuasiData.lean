module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.PenroseHalf

/-!
# Computable Matrix and Incidence Data for the Quasi-Penrose and Double-Penrose Configurations

Explicit `EisensteinInt` parameter vectors, 24-element matrix tables for
$\mathrm{Aut}_{\widetilde{X}}(\mathbb{P}^1_{\mathbb{C}})$ and
$\mathrm{Aut}_{\widetilde{Y}}(\mathbb{P}^1_{\mathbb{C}})$, exhaustive 336-triple stabilizer
classification, antipodal-pair $S_4$ equivariance, projection signature invariance across all ten
Penrose spread lines, and ideal vanishing data for Sections 4.2–4.3 of Kettinger
(arXiv:2511.05454) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped Matrix LinearAlgebra.Projectivization OnePoint

/-! ### 1. Computable `EisensteinInt` Arithmetic Helpers -/

section EisensteinComputable

private def ePair (x : EisensteinInt) : ℤ × ℤ := (x.re, x.im)
private def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def eNeg (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)
private def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
private def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private lemma ePair_add (x y : EisensteinInt) : ePair (x + y) = eAdd (ePair x) (ePair y) := rfl
private lemma ePair_neg (x : EisensteinInt) : ePair (-x) = eNeg (ePair x) := rfl
private lemma ePair_sub (x y : EisensteinInt) : ePair (x - y) = eSub (ePair x) (ePair y) := rfl
private lemma ePair_mul (x y : EisensteinInt) : ePair (x * y) = eMul (ePair x) (ePair y) := by
  simp only [ePair, eMul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ext <;> ring
private lemma ePair_zero : ePair 0 = (0, 0) := rfl
private lemma ePair_one : ePair 1 = (1, 0) := rfl
private lemma ePair_omega : ePair (QuadraticAlgebra.omega : EisensteinInt) = (0, 1) := rfl
private lemma ePair_omega_sq :
    ePair ((QuadraticAlgebra.omega : EisensteinInt) ^ 2) = (-1, -1) := by
  rw [sq, ePair_mul, ePair_omega]; decide
private lemma ePair_two : ePair (2 : EisensteinInt) = (2, 0) := by
  ext <;> simp [ePair, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
private lemma ePair_three : ePair (3 : EisensteinInt) = (3, 0) := by
  ext <;> simp [ePair, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
private lemma ePair_six : ePair (6 : EisensteinInt) = (6, 0) := by
  ext <;> simp [ePair, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
private lemma ePair_nine : ePair (9 : EisensteinInt) = (9, 0) := by
  ext <;> simp [ePair, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

private lemma ePair_injective : Function.Injective ePair := fun _ _ h ↦
  QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
private lemma ePair_eq_zero_iff (x : EisensteinInt) : x = 0 ↔ ePair x = (0, 0) :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ ePair_injective h⟩

private def eDet2 (M : Fin 2 → Fin 2 → ℤ × ℤ) : ℤ × ℤ :=
  eSub (eMul (M 0 0) (M 1 1)) (eMul (M 0 1) (M 1 0))
private lemma ePair_det_fin_two (M : Matrix (Fin 2) (Fin 2) EisensteinInt) :
    ePair M.det = eDet2 (fun i j ↦ ePair (M i j)) := by
  rw [Matrix.det_fin_two]; simp only [eDet2, ePair_sub, ePair_mul]

private def eMatApply (M : Fin 2 → Fin 2 → ℤ × ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    (ℤ × ℤ) × (ℤ × ℤ) :=
  (eAdd (eMul (M 0 0) p.1) (eMul (M 0 1) p.2),
    eAdd (eMul (M 1 0) p.1) (eMul (M 1 1) p.2))

private def eProjEq (p q : (ℤ × ℤ) × (ℤ × ℤ)) : Bool :=
  eMul p.1 q.2 == eMul q.1 p.2

private def eMatProp (M N : Fin 2 → Fin 2 → ℤ × ℤ) : Bool :=
  (List.finRange 2).all fun a ↦
    (List.finRange 2).all fun b ↦
      (List.finRange 2).all fun c ↦
        (List.finRange 2).all fun d ↦
          eMul (M a b) (N c d) == eMul (M c d) (N a b)

private def eMatMul2 (M N : Fin 2 → Fin 2 → ℤ × ℤ) : Fin 2 → Fin 2 → ℤ × ℤ := fun i j ↦
  eAdd (eMul (M i 0) (N 0 j)) (eMul (M i 1) (N 1 j))

private lemma ePair_mat_mul_apply (M N : Matrix (Fin 2) (Fin 2) EisensteinInt) (i j : Fin 2) :
    ePair ((M * N) i j) =
      eAdd (eMul (ePair (M i 0)) (ePair (N 0 j)))
        (eMul (ePair (M i 1)) (ePair (N 1 j))) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, ePair_add, ePair_mul, ePair_mul]

private lemma ePair_mat_mul {M N : Matrix (Fin 2) (Fin 2) EisensteinInt}
    {m n : Fin 2 → Fin 2 → ℤ × ℤ}
    (hM : ∀ i j, ePair (M i j) = m i j) (hN : ∀ i j, ePair (N i j) = n i j) (i j : Fin 2) :
    ePair ((M * N) i j) = eMatMul2 m n i j := by
  rw [ePair_mat_mul_apply, hM, hM, hN, hN]; rfl

private def eDet4 (a b c d : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  let m12 := eSub (eMul (c 2) (d 3)) (eMul (c 3) (d 2))
  let m13 := eSub (eMul (c 1) (d 3)) (eMul (c 3) (d 1))
  let m23 := eSub (eMul (c 1) (d 2)) (eMul (c 2) (d 1))
  let n12 := eSub (eMul (c 0) (d 3)) (eMul (c 3) (d 0))
  let n23 := eSub (eMul (c 0) (d 2)) (eMul (c 2) (d 0))
  let p12 := eSub (eMul (c 0) (d 1)) (eMul (c 1) (d 0))
  let c0 := eAdd (eSub (eMul (b 1) m12) (eMul (b 2) m13)) (eMul (b 3) m23)
  let c1 := eAdd (eSub (eMul (b 0) m12) (eMul (b 2) n12)) (eMul (b 3) n23)
  let c2 := eAdd (eSub (eMul (b 0) m13) (eMul (b 1) n12)) (eMul (b 3) p12)
  let c3 := eAdd (eSub (eMul (b 0) m23) (eMul (b 1) n23)) (eMul (b 2) p12)
  eSub (eAdd (eSub (eMul (a 0) c0) (eMul (a 1) c1)) (eMul (a 2) c2)) (eMul (a 3) c3)

private lemma ePair_det4 (a b c d : Fin 4 → EisensteinInt) :
    ePair (det4 a b c d) =
      eDet4 (fun i ↦ ePair (a i)) (fun i ↦ ePair (b i))
        (fun i ↦ ePair (c i)) (fun i ↦ ePair (d i)) := by
  rw [det4_eq]; simp only [eDet4, ePair_add, ePair_sub, ePair_mul]

private def eMatVec4 (M : Fin 4 → Fin 4 → ℤ × ℤ) (v : Fin 4 → ℤ × ℤ) : Fin 4 → ℤ × ℤ := fun i ↦
  eAdd (eAdd (eMul (M i 0) (v 0)) (eMul (M i 1) (v 1)))
    (eAdd (eMul (M i 2) (v 2)) (eMul (M i 3) (v 3)))

private lemma ePair_mulVec4 (M : Matrix (Fin 4) (Fin 4) EisensteinInt)
    (v : Fin 4 → EisensteinInt) (i : Fin 4) :
    ePair ((M *ᵥ v) i) = eMatVec4 (fun r c ↦ ePair (M r c)) (fun c ↦ ePair (v c)) i := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [eMatVec4, ePair_add, ePair_mul, add_assoc, eAdd]

private def eVecProp4 (u v : Fin 4 → ℤ × ℤ) : Bool :=
  (List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦ eMul (u a) (v b) == eMul (u b) (v a)

private def ePow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => eMul (ePow x n) x

private lemma ePair_pow (x : EisensteinInt) (n : ℕ) : ePair (x ^ n) = ePow (ePair x) n := by
  induction n with
  | zero => simp [ePair_one, ePow]
  | succ n ih => rw [pow_succ, ePair_mul, ih, ePow]

end EisensteinComputable

/-! ### 2. Quasi-Penrose and Wilde Parameter Pairs (Section 4.2) -/

section QuasiWildeParameters

/-- Homogeneous parameter pairs over `EisensteinInt` for the 4 quasi-Penrose points on
$L_0, \dots, L_7$: `(1, 1), (-1, 1), (2t+1, 1), (-1, 2t+1)`. -/
def penroseQuasiXE : Fin 4 → EisensteinInt × EisensteinInt :=
  let a : EisensteinInt := 2 * QuadraticAlgebra.omega + 1
  ![(1, 1), (-1, 1), (a, 1), (-1, a)]

/-- Unapplied definitional equality for `penroseQuasiXE`. -/
theorem penroseQuasiXE_def : penroseQuasiXE =
    let a : EisensteinInt := 2 * QuadraticAlgebra.omega + 1
    ![(1, 1), (-1, 1), (a, 1), (-1, a)] := by rfl

/-- Homogeneous parameter pairs over `EisensteinInt` for the 4 quasi-Penrose points on
$L_8, L_9$: `(t, 1), (-t, 1), (1, t-1), (3, t-1)`. -/
def penroseQuasiYE : Fin 4 → EisensteinInt × EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  ![(w, 1), (-w, 1), (1, w - 1), (3, w - 1)]

/-- Unapplied definitional equality for `penroseQuasiYE`. -/
theorem penroseQuasiYE_def : penroseQuasiYE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    ![(w, 1), (-w, 1), (1, w - 1), (3, w - 1)] := by rfl

/-- Homogeneous parameter pairs over `EisensteinInt` for $\widetilde{X} = X \cup X'$. -/
def penroseWildeXE : Fin 8 → EisensteinInt × EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  let a := 2 * w + 1
  ![(1, 0), (0, 1), (w, 1), (-w ^ 2, 1), (1, 1), (-1, 1), (a, 1), (-1, a)]

/-- Unapplied definitional equality for `penroseWildeXE`. -/
theorem penroseWildeXE_def : penroseWildeXE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    let a := 2 * w + 1
    ![(1, 0), (0, 1), (w, 1), (-w ^ 2, 1), (1, 1), (-1, 1), (a, 1), (-1, a)] := by rfl

/-- Homogeneous parameter pairs over `EisensteinInt` for $\widetilde{Y} = Y \cup Y'$. -/
def penroseWildeYE : Fin 8 → EisensteinInt × EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  ![(1, 0), (0, 1), (-1, 1), (w ^ 2, 1), (w, 1), (-w, 1), (1, w - 1), (3, w - 1)]

/-- Unapplied definitional equality for `penroseWildeYE`. -/
theorem penroseWildeYE_def : penroseWildeYE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    ![(1, 0), (0, 1), (-1, 1), (w ^ 2, 1), (w, 1), (-w, 1), (1, w - 1), (3, w - 1)] := by rfl

/-- `penroseWildeXE` agrees with `penroseXE` on indices `0..3`. -/
@[simp]
theorem penroseWildeXE_castAdd (j : Fin 4) : penroseWildeXE (Fin.castAdd 4 j) = penroseXE j := by
  fin_cases j <;> simp [penroseWildeXE_def, penroseXE_def]

/-- `penroseWildeXE` agrees with `penroseQuasiXE` on indices `4..7`. -/
theorem penroseWildeXE_natAdd (j : Fin 4) :
    penroseWildeXE (Fin.natAdd 4 j) = penroseQuasiXE j := by
  fin_cases j <;> simp [penroseWildeXE_def, penroseQuasiXE_def]

/-- `penroseWildeXE` agrees with `penroseQuasiXE` on indices `j.addNat 4`. -/
@[simp]
theorem penroseWildeXE_addNat (j : Fin 4) :
    penroseWildeXE (j.addNat 4) = penroseQuasiXE j := by
  fin_cases j <;> simp [penroseWildeXE_def, penroseQuasiXE_def]

/-- `penroseWildeYE` agrees with `penroseYE` on indices `0..3`. -/
@[simp]
theorem penroseWildeYE_castAdd (j : Fin 4) : penroseWildeYE (Fin.castAdd 4 j) = penroseYE j := by
  fin_cases j <;> simp [penroseWildeYE_def, penroseYE_def]

/-- `penroseWildeYE` agrees with `penroseQuasiYE` on indices `4..7`. -/
theorem penroseWildeYE_natAdd (j : Fin 4) :
    penroseWildeYE (Fin.natAdd 4 j) = penroseQuasiYE j := by
  fin_cases j <;> simp [penroseWildeYE_def, penroseQuasiYE_def]

/-- `penroseWildeYE` agrees with `penroseQuasiYE` on indices `j.addNat 4`. -/
@[simp]
theorem penroseWildeYE_addNat (j : Fin 4) :
    penroseWildeYE (j.addNat 4) = penroseQuasiYE j := by
  fin_cases j <;> simp [penroseWildeYE_def, penroseQuasiYE_def]

private def penroseWildeXPair : Fin 8 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 1), (1, 0)), ((1, 1), (1, 0)),
    ((1, 0), (1, 0)), ((-1, 0), (1, 0)), ((1, 2), (1, 0)), ((-1, 0), (1, 2))]

private def penroseWildeYPair : Fin 8 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((-1, 0), (1, 0)), ((-1, -1), (1, 0)),
    ((0, 1), (1, 0)), ((0, -1), (1, 0)), ((1, 0), (-1, 1)), ((3, 0), (-1, 1))]

private lemma ePair_penroseWildeX_fst (j : Fin 8) :
    ePair (penroseWildeXE j).1 = (penroseWildeXPair j).1 := by
  fin_cases j <;> simp [penroseWildeXE_def, penroseWildeXPair, ePair_zero, ePair_one, ePair_neg,
    ePair_add, ePair_mul, ePair_omega, ePair_omega_sq, ePair_two, eAdd, eMul, eNeg]

private lemma ePair_penroseWildeX_snd (j : Fin 8) :
    ePair (penroseWildeXE j).2 = (penroseWildeXPair j).2 := by
  fin_cases j <;> simp [penroseWildeXE_def, penroseWildeXPair, ePair_zero, ePair_one,
    ePair_add, ePair_mul, ePair_omega, ePair_two, eAdd, eMul]

private lemma ePair_penroseWildeY_fst (j : Fin 8) :
    ePair (penroseWildeYE j).1 = (penroseWildeYPair j).1 := by
  fin_cases j <;> simp [penroseWildeYE_def, penroseWildeYPair, ePair_zero, ePair_one, ePair_neg,
    ePair_omega, ePair_omega_sq, ePair_three, eNeg]

private lemma ePair_penroseWildeY_snd (j : Fin 8) :
    ePair (penroseWildeYE j).2 = (penroseWildeYPair j).2 := by
  fin_cases j <;> simp [penroseWildeYE_def, penroseWildeYPair, ePair_zero, ePair_one, ePair_sub,
    ePair_omega, eSub]

/-- Every homogeneous pair in `penroseWildeXE` is nonzero. -/
theorem penroseWildeXE_ne_zero (j : Fin 8) :
    (penroseWildeXE j).1 ≠ 0 ∨ (penroseWildeXE j).2 ≠ 0 := by
  fin_cases j <;> simp [penroseWildeXE_def]

/-- Every homogeneous pair in `penroseWildeYE` is nonzero. -/
theorem penroseWildeYE_ne_zero (j : Fin 8) :
    (penroseWildeYE j).1 ≠ 0 ∨ (penroseWildeYE j).2 ≠ 0 := by
  have hdec : ∀ m : Fin 8,
      (penroseWildeYPair m).1 ≠ (0, 0) ∨ (penroseWildeYPair m).2 ≠ (0, 0) := by decide
  rcases hdec j with h1 | h2
  · exact Or.inl fun h ↦ h1 (by rw [← ePair_penroseWildeY_fst, h, ePair_zero])
  · exact Or.inr fun h ↦ h2 (by rw [← ePair_penroseWildeY_snd, h, ePair_zero])

/-- Every homogeneous pair in `penroseQuasiXE` is nonzero. -/
theorem penroseQuasiXE_ne_zero (j : Fin 4) :
    (penroseQuasiXE j).1 ≠ 0 ∨ (penroseQuasiXE j).2 ≠ 0 := by
  rw [← penroseWildeXE_natAdd j]; exact penroseWildeXE_ne_zero _

/-- Every homogeneous pair in `penroseQuasiYE` is nonzero. -/
theorem penroseQuasiYE_ne_zero (j : Fin 4) :
    (penroseQuasiYE j).1 ≠ 0 ∨ (penroseQuasiYE j).2 ≠ 0 := by
  rw [← penroseWildeYE_natAdd j]; exact penroseWildeYE_ne_zero _

/-- All 8 pairs in `penroseWildeXE` are pairwise projectively distinct. -/
theorem penroseWildeXE_pair_ne {j k : Fin 8} (hjk : j ≠ k) :
    (penroseWildeXE j).1 * (penroseWildeXE k).2 ≠
      (penroseWildeXE k).1 * (penroseWildeXE j).2 := by
  intro h
  have h' := congrArg ePair h
  rw [ePair_mul, ePair_mul, ePair_penroseWildeX_fst, ePair_penroseWildeX_snd,
    ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at h'
  exact (by decide : ∀ a b : Fin 8, a ≠ b →
    eMul (penroseWildeXPair a).1 (penroseWildeXPair b).2 ≠
      eMul (penroseWildeXPair b).1 (penroseWildeXPair a).2) j k hjk h'

/-- All 8 pairs in `penroseWildeYE` are pairwise projectively distinct. -/
theorem penroseWildeYE_pair_ne {j k : Fin 8} (hjk : j ≠ k) :
    (penroseWildeYE j).1 * (penroseWildeYE k).2 ≠
      (penroseWildeYE k).1 * (penroseWildeYE j).2 := by
  intro h
  have h' := congrArg ePair h
  rw [ePair_mul, ePair_mul, ePair_penroseWildeY_fst, ePair_penroseWildeY_snd,
    ePair_penroseWildeY_fst, ePair_penroseWildeY_snd] at h'
  exact (by decide : ∀ a b : Fin 8, a ≠ b →
    eMul (penroseWildeYPair a).1 (penroseWildeYPair b).2 ≠
      eMul (penroseWildeYPair b).1 (penroseWildeYPair a).2) j k hjk h'

/-- Antipodal cube-pair partition of $\widetilde{X}$: pairs `(0,7), (1,6), (2,4), (3,5)`. -/
def penroseWildeXBlock : Fin 8 → Fin 4 := ![0, 1, 2, 3, 2, 3, 1, 0]

/-- Unapplied definitional equality for `penroseWildeXBlock`. -/
theorem penroseWildeXBlock_def :
    penroseWildeXBlock = ![0, 1, 2, 3, 2, 3, 1, 0] := by rfl

/-- Antipodal cube-pair partition of $\widetilde{Y}$: pairs `(0,6), (1,7), (2,5), (3,4)`. -/
def penroseWildeYBlock : Fin 8 → Fin 4 := ![0, 1, 2, 3, 3, 2, 0, 1]

/-- Unapplied definitional equality for `penroseWildeYBlock`. -/
theorem penroseWildeYBlock_def :
    penroseWildeYBlock = ![0, 1, 2, 3, 3, 2, 0, 1] := by rfl

/-- `penroseWildeXBlock` is the identity on indices `0..3`. -/
@[simp]
theorem penroseWildeXBlock_castAdd (j : Fin 4) :
    penroseWildeXBlock (Fin.castAdd 4 j) = j := by
  fin_cases j <;> rfl

/-- `penroseWildeYBlock` is the identity on indices `0..3`. -/
@[simp]
theorem penroseWildeYBlock_castAdd (j : Fin 4) :
    penroseWildeYBlock (Fin.castAdd 4 j) = j := by
  fin_cases j <;> rfl

end QuasiWildeParameters

/-! ### 3. Explicit 24-Matrix Tables for $G_{\widetilde{X}}$ and $G_{\widetilde{Y}}$ -/

section MatrixTablesWildeXY

/-- The 24 explicit matrices over `EisensteinInt` generating
$\mathrm{Aut}_{\widetilde{X}}(\mathbb{P}^1_{\mathbb{C}})$ (Section 4.2). -/
def penroseGWXMatE : Fin 24 → Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
  let a := 2 * w + 1
  ![Matrix.of ![![1, 0], ![0, 1]],
    Matrix.of ![![0, -1], ![1, 0]],
    Matrix.of ![![w, 1], ![1, -w]],
    Matrix.of ![![-1, w], ![w, 1]],
    Matrix.of ![![0, -1], ![w, -w2]],
    Matrix.of ![![w, -w2], ![1, 0]],
    Matrix.of ![![0, -w], ![1, w2]],
    Matrix.of ![![w2, w], ![-1, 0]],
    Matrix.of ![![w, 0], ![1, w2]],
    Matrix.of ![![w2, 0], ![-1, w]],
    Matrix.of ![![w2, w], ![0, 1]],
    Matrix.of ![![w, -w2], ![0, 1]],
    Matrix.of ![![-1, a], ![1, 1]],
    Matrix.of ![![-1, -1], ![-1, a]],
    Matrix.of ![![a, 1], ![1, -1]],
    Matrix.of ![![-1, 1], ![a, 1]],
    Matrix.of ![![-1, -1], ![1, -1]],
    Matrix.of ![![1, -1], ![-1, a]],
    Matrix.of ![![-1, -1], ![a, 1]],
    Matrix.of ![![a, 1], ![1, -a]],
    Matrix.of ![![-1, a], ![a, 1]],
    Matrix.of ![![-1, a], ![-1, 1]],
    Matrix.of ![![a, 1], ![1, 1]],
    Matrix.of ![![1, -1], ![1, 1]]]

/-- Unapplied definitional equality for `penroseGWXMatE`. -/
theorem penroseGWXMatE_def : penroseGWXMatE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
    let a := 2 * w + 1
    ![Matrix.of ![![1, 0], ![0, 1]],
      Matrix.of ![![0, -1], ![1, 0]],
      Matrix.of ![![w, 1], ![1, -w]],
      Matrix.of ![![-1, w], ![w, 1]],
      Matrix.of ![![0, -1], ![w, -w2]],
      Matrix.of ![![w, -w2], ![1, 0]],
      Matrix.of ![![0, -w], ![1, w2]],
      Matrix.of ![![w2, w], ![-1, 0]],
      Matrix.of ![![w, 0], ![1, w2]],
      Matrix.of ![![w2, 0], ![-1, w]],
      Matrix.of ![![w2, w], ![0, 1]],
      Matrix.of ![![w, -w2], ![0, 1]],
      Matrix.of ![![-1, a], ![1, 1]],
      Matrix.of ![![-1, -1], ![-1, a]],
      Matrix.of ![![a, 1], ![1, -1]],
      Matrix.of ![![-1, 1], ![a, 1]],
      Matrix.of ![![-1, -1], ![1, -1]],
      Matrix.of ![![1, -1], ![-1, a]],
      Matrix.of ![![-1, -1], ![a, 1]],
      Matrix.of ![![a, 1], ![1, -a]],
      Matrix.of ![![-1, a], ![a, 1]],
      Matrix.of ![![-1, a], ![-1, 1]],
      Matrix.of ![![a, 1], ![1, 1]],
      Matrix.of ![![1, -1], ![1, 1]]] := by rfl

/-- The first 12 matrices of `penroseGWXMatE` equal `penroseGXMatE`. -/
theorem penroseGWXMatE_castAdd (k : Fin 12) :
    penroseGWXMatE (Fin.castAdd 12 k) = penroseGXMatE k := by
  fin_cases k <;> simp [penroseGWXMatE_def, penroseGXMatE_def]

private def penroseGWXMatPair : Fin 24 → Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![![(1, 0), (0, 0)], ![(0, 0), (1, 0)]],
    ![![(0, 0), (-1, 0)], ![(1, 0), (0, 0)]],
    ![![(0, 1), (1, 0)], ![(1, 0), (0, -1)]],
    ![![(-1, 0), (0, 1)], ![(0, 1), (1, 0)]],
    ![![(0, 0), (-1, 0)], ![(0, 1), (1, 1)]],
    ![![(0, 1), (1, 1)], ![(1, 0), (0, 0)]],
    ![![(0, 0), (0, -1)], ![(1, 0), (-1, -1)]],
    ![![(-1, -1), (0, 1)], ![(-1, 0), (0, 0)]],
    ![![(0, 1), (0, 0)], ![(1, 0), (-1, -1)]],
    ![![(-1, -1), (0, 0)], ![(-1, 0), (0, 1)]],
    ![![(-1, -1), (0, 1)], ![(0, 0), (1, 0)]],
    ![![(0, 1), (1, 1)], ![(0, 0), (1, 0)]],
    ![![(-1, 0), (1, 2)], ![(1, 0), (1, 0)]],
    ![![(-1, 0), (-1, 0)], ![(-1, 0), (1, 2)]],
    ![![(1, 2), (1, 0)], ![(1, 0), (-1, 0)]],
    ![![(-1, 0), (1, 0)], ![(1, 2), (1, 0)]],
    ![![(-1, 0), (-1, 0)], ![(1, 0), (-1, 0)]],
    ![![(1, 0), (-1, 0)], ![(-1, 0), (1, 2)]],
    ![![(-1, 0), (-1, 0)], ![(1, 2), (1, 0)]],
    ![![(1, 2), (1, 0)], ![(1, 0), (-1, -2)]],
    ![![(-1, 0), (1, 2)], ![(1, 2), (1, 0)]],
    ![![(-1, 0), (1, 2)], ![(-1, 0), (1, 0)]],
    ![![(1, 2), (1, 0)], ![(1, 0), (1, 0)]],
    ![![(1, 0), (-1, 0)], ![(1, 0), (1, 0)]]]

private lemma ePair_penroseGWXMatE (k : Fin 24) (i j : Fin 2) :
    ePair (penroseGWXMatE k i j) = penroseGWXMatPair k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [penroseGWXMatE_def, penroseGWXMatPair, ePair_zero, ePair_one, ePair_neg, ePair_add,
      ePair_mul, ePair_omega, ePair_omega_sq, ePair_two, eAdd, eMul, eNeg]

/-- Every matrix in `penroseGWXMatE` has nonzero determinant in `EisensteinInt`. -/
theorem penroseGWXMatE_det_ne_zero (k : Fin 24) : (penroseGWXMatE k).det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_penroseGWXMatE]
  exact (by decide : ∀ m : Fin 24, eDet2 (penroseGWXMatPair m) ≠ (0, 0)) k

private def wXFindImg (M : Fin 2 → Fin 2 → ℤ × ℤ) (j : Fin 8) : Fin 8 :=
  ((List.finRange 8).find?
    fun m ↦ eProjEq (eMatApply M (penroseWildeXPair j)) (penroseWildeXPair m)).getD 0

private lemma penroseGWXMatPair_preserves_bool :
    ∀ k : Fin 24, ∀ j : Fin 8,
      eProjEq (eMatApply (penroseGWXMatPair k) (penroseWildeXPair j))
        (penroseWildeXPair (wXFindImg (penroseGWXMatPair k) j)) = true := by decide

/-- Every matrix in `penroseGWXMatE` maps `penroseWildeXE` into `penroseWildeXE`. -/
theorem penroseGWXMatE_preserves (k : Fin 24) (j : Fin 8) :
    ∃ m : Fin 8,
      (penroseGWXMatE k 0 0 * (penroseWildeXE j).1 +
          penroseGWXMatE k 0 1 * (penroseWildeXE j).2) * (penroseWildeXE m).2 =
        (penroseWildeXE m).1 *
          (penroseGWXMatE k 1 0 * (penroseWildeXE j).1 +
            penroseGWXMatE k 1 1 * (penroseWildeXE j).2) := by
  refine ⟨wXFindImg (penroseGWXMatPair k) j, ePair_injective ?_⟩
  have h := penroseGWXMatPair_preserves_bool k j
  simp only [eProjEq, beq_iff_eq, eMatApply] at h
  simpa only [ePair_mul, ePair_add, ePair_penroseGWXMatE, ePair_penroseWildeX_fst,
    ePair_penroseWildeX_snd] using h

private lemma wX_block_compat_bool :
    (List.finRange 24).all (fun k ↦
      (List.finRange 8).all fun j₁ ↦
        (List.finRange 8).all fun j₂ ↦
          if penroseWildeXBlock j₁ == penroseWildeXBlock j₂ then
            penroseWildeXBlock (wXFindImg (penroseGWXMatPair k) j₁) ==
              penroseWildeXBlock (wXFindImg (penroseGWXMatPair k) j₂)
          else true) = true := by decide

private lemma wX_unique_proj_match :
    ∀ k : Fin 24, ∀ j m : Fin 8,
      eProjEq (eMatApply (penroseGWXMatPair k) (penroseWildeXPair j))
        (penroseWildeXPair m) = true →
      m = wXFindImg (penroseGWXMatPair k) j := by decide

/-- Action of `penroseGWXMatE k` preserves the antipodal-pair partition `penroseWildeXBlock`. -/
theorem penroseGWXMatE_block_compat (k : Fin 24) {j₁ j₂ m₁ m₂ : Fin 8}
    (h₁ : (penroseGWXMatE k 0 0 * (penroseWildeXE j₁).1 +
        penroseGWXMatE k 0 1 * (penroseWildeXE j₁).2) * (penroseWildeXE m₁).2 =
      (penroseWildeXE m₁).1 * (penroseGWXMatE k 1 0 * (penroseWildeXE j₁).1 +
        penroseGWXMatE k 1 1 * (penroseWildeXE j₁).2))
    (h₂ : (penroseGWXMatE k 0 0 * (penroseWildeXE j₂).1 +
        penroseGWXMatE k 0 1 * (penroseWildeXE j₂).2) * (penroseWildeXE m₂).2 =
      (penroseWildeXE m₂).1 * (penroseGWXMatE k 1 0 * (penroseWildeXE j₂).1 +
        penroseGWXMatE k 1 1 * (penroseWildeXE j₂).2))
    (hb : penroseWildeXBlock j₁ = penroseWildeXBlock j₂) :
    penroseWildeXBlock m₁ = penroseWildeXBlock m₂ := by
  have hm₁ : m₁ = wXFindImg (penroseGWXMatPair k) j₁ := wX_unique_proj_match k j₁ m₁ <| by
    have hp := congrArg ePair h₁
    simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWXMatE,
      ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
    exact hp
  have hm₂ : m₂ = wXFindImg (penroseGWXMatPair k) j₂ := wX_unique_proj_match k j₂ m₂ <| by
    have hp := congrArg ePair h₂
    simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWXMatE,
      ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
    exact hp
  subst hm₁; subst hm₂
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp wX_block_compat_bool
    k (List.mem_finRange k)) j₁ (List.mem_finRange j₁)) j₂ (List.mem_finRange j₂)
  simpa [hb] using hchk

private lemma wX_block_inj_bool :
    (List.finRange 24).all (fun k₁ ↦
      (List.finRange 24).all fun k₂ ↦
        if k₁ != k₂ then
          (List.finRange 4).any fun j ↦
            penroseWildeXBlock (wXFindImg (penroseGWXMatPair k₁) (Fin.castAdd 4 j)) !=
              penroseWildeXBlock (wXFindImg (penroseGWXMatPair k₂) (Fin.castAdd 4 j))
        else true) = true := by decide

/-- Distinct matrices in `penroseGWXMatE` induce distinct permutations of the 4 antipodal pairs. -/
theorem penroseGWXMatE_block_inj {k₁ k₂ : Fin 24} (hne : k₁ ≠ k₂) :
    ∃ j : Fin 4, ∀ m₁ m₂ : Fin 8,
      ((penroseGWXMatE k₁ 0 0 * (penroseWildeXE (Fin.castAdd 4 j)).1 +
          penroseGWXMatE k₁ 0 1 * (penroseWildeXE (Fin.castAdd 4 j)).2) *
          (penroseWildeXE m₁).2 =
        (penroseWildeXE m₁).1 * (penroseGWXMatE k₁ 1 0 * (penroseWildeXE (Fin.castAdd 4 j)).1 +
          penroseGWXMatE k₁ 1 1 * (penroseWildeXE (Fin.castAdd 4 j)).2)) →
      ((penroseGWXMatE k₂ 0 0 * (penroseWildeXE (Fin.castAdd 4 j)).1 +
          penroseGWXMatE k₂ 0 1 * (penroseWildeXE (Fin.castAdd 4 j)).2) *
          (penroseWildeXE m₂).2 =
        (penroseWildeXE m₂).1 * (penroseGWXMatE k₂ 1 0 * (penroseWildeXE (Fin.castAdd 4 j)).1 +
          penroseGWXMatE k₂ 1 1 * (penroseWildeXE (Fin.castAdd 4 j)).2)) →
      penroseWildeXBlock m₁ ≠ penroseWildeXBlock m₂ := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp wX_block_inj_bool k₁ (List.mem_finRange k₁))
    k₂ (List.mem_finRange k₂)
  simp only [show (k₁ != k₂) = true by simp [hne], ↓reduceIte] at hchk
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hchk
  refine ⟨j, fun m₁ m₂ h₁ h₂ ↦ ?_⟩
  have hm₁ : m₁ = wXFindImg (penroseGWXMatPair k₁) (Fin.castAdd 4 j) :=
    wX_unique_proj_match k₁ (Fin.castAdd 4 j) m₁ <| by
      have hp := congrArg ePair h₁
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWXMatE,
        ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
      exact hp
  have hm₂ : m₂ = wXFindImg (penroseGWXMatPair k₂) (Fin.castAdd 4 j) :=
    wX_unique_proj_match k₂ (Fin.castAdd 4 j) m₂ <| by
      have hp := congrArg ePair h₂
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWXMatE,
        ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
      exact hp
  subst hm₁; subst hm₂
  exact bne_iff_ne.mp hj

/-- The first 12 matrices in `penroseGWXMatE` act on `penroseWildeXBlock` via `penroseEvenPerm`. -/
theorem penroseGWXMatE_castAdd_block (k : Fin 12) (j : Fin 4) {m : Fin 8}
    (hm : (penroseGWXMatE (Fin.castAdd 12 k) 0 0 * (penroseWildeXE (Fin.castAdd 4 j)).1 +
        penroseGWXMatE (Fin.castAdd 12 k) 0 1 * (penroseWildeXE (Fin.castAdd 4 j)).2) *
        (penroseWildeXE m).2 =
      (penroseWildeXE m).1 * (penroseGWXMatE (Fin.castAdd 12 k) 1 0 *
        (penroseWildeXE (Fin.castAdd 4 j)).1 + penroseGWXMatE (Fin.castAdd 12 k) 1 1 *
          (penroseWildeXE (Fin.castAdd 4 j)).2)) :
    penroseWildeXBlock m = penroseEvenPerm k j := by
  have heq : m = Fin.castAdd 4 (penroseEvenPerm k j) := by
    have hact := penroseGXMatE_act k j
    rw [← penroseGWXMatE_castAdd, ← penroseWildeXE_castAdd j,
      ← penroseWildeXE_castAdd (penroseEvenPerm k j)] at hact
    have h1 := wX_unique_proj_match (Fin.castAdd 12 k) (Fin.castAdd 4 j) m <| by
      have hp := congrArg ePair hm
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWXMatE,
        ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
      exact hp
    have h2 := wX_unique_proj_match (Fin.castAdd 12 k) (Fin.castAdd 4 j)
        (Fin.castAdd 4 (penroseEvenPerm k j)) <| by
      have hp := congrArg ePair hact
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWXMatE,
        ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
      exact hp
    exact h1.trans h2.symm
  rw [heq, penroseWildeXBlock_castAdd]

/-- The 24 explicit matrices over `EisensteinInt` generating
$\mathrm{Aut}_{\widetilde{Y}}(\mathbb{P}^1_{\mathbb{C}})$ (Section 4.2). -/
def penroseGWYMatE : Fin 24 → Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
  ![Matrix.of ![![1, 0], ![0, 1]],
    Matrix.of ![![0, -1], ![w, 0]],
    Matrix.of ![![-1, w2], ![1, 1]],
    Matrix.of ![![1, 1], ![w, -1]],
    Matrix.of ![![0, -1], ![1, 1]],
    Matrix.of ![![1, 1], ![-1, 0]],
    Matrix.of ![![0, w], ![-1, w2]],
    Matrix.of ![![w2, -w], ![1, 0]],
    Matrix.of ![![w, 0], ![-w, 1]],
    Matrix.of ![![1, 0], ![w, w]],
    Matrix.of ![![w, -1], ![0, 1]],
    Matrix.of ![![1, 1], ![0, w]],
    Matrix.of ![![1, w], ![w - 1, -1]],
    Matrix.of ![![w - 1, -1], ![-w, w + 1]],
    Matrix.of ![![w + 1, 1], ![w, w - 1]],
    Matrix.of ![![w, w - 1], ![1, -w]],
    Matrix.of ![![-w + 1, 1], ![w, w - 1]],
    Matrix.of ![![w, w - 1], ![-1, -w]],
    Matrix.of ![![-2 * w - 1, -w], ![w + 1, 1]],
    Matrix.of ![![w, w + 1], ![1, w]],
    Matrix.of ![![w, -w - 1], ![-1, w]],
    Matrix.of ![![1, w], ![-w - 1, -2 * w - 1]],
    Matrix.of ![![-w - 1, -1], ![w + 2, w + 1]],
    Matrix.of ![![w, w - 1], ![-2 * w - 1, -w]]]

/-- Unapplied definitional equality for `penroseGWYMatE`. -/
theorem penroseGWYMatE_def : penroseGWYMatE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
    ![Matrix.of ![![1, 0], ![0, 1]],
      Matrix.of ![![0, -1], ![w, 0]],
      Matrix.of ![![-1, w2], ![1, 1]],
      Matrix.of ![![1, 1], ![w, -1]],
      Matrix.of ![![0, -1], ![1, 1]],
      Matrix.of ![![1, 1], ![-1, 0]],
      Matrix.of ![![0, w], ![-1, w2]],
      Matrix.of ![![w2, -w], ![1, 0]],
      Matrix.of ![![w, 0], ![-w, 1]],
      Matrix.of ![![1, 0], ![w, w]],
      Matrix.of ![![w, -1], ![0, 1]],
      Matrix.of ![![1, 1], ![0, w]],
      Matrix.of ![![1, w], ![w - 1, -1]],
      Matrix.of ![![w - 1, -1], ![-w, w + 1]],
      Matrix.of ![![w + 1, 1], ![w, w - 1]],
      Matrix.of ![![w, w - 1], ![1, -w]],
      Matrix.of ![![-w + 1, 1], ![w, w - 1]],
      Matrix.of ![![w, w - 1], ![-1, -w]],
      Matrix.of ![![-2 * w - 1, -w], ![w + 1, 1]],
      Matrix.of ![![w, w + 1], ![1, w]],
      Matrix.of ![![w, -w - 1], ![-1, w]],
      Matrix.of ![![1, w], ![-w - 1, -2 * w - 1]],
      Matrix.of ![![-w - 1, -1], ![w + 2, w + 1]],
      Matrix.of ![![w, w - 1], ![-2 * w - 1, -w]]] := by rfl

/-- The first 12 matrices of `penroseGWYMatE` equal `penroseGYMatE`. -/
theorem penroseGWYMatE_castAdd (k : Fin 12) :
    penroseGWYMatE (Fin.castAdd 12 k) = penroseGYMatE k := by
  fin_cases k <;> simp [penroseGWYMatE_def, penroseGYMatE_def]

private def penroseGWYMatPair : Fin 24 → Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![![(1, 0), (0, 0)], ![(0, 0), (1, 0)]],
    ![![(0, 0), (-1, 0)], ![(0, 1), (0, 0)]],
    ![![(-1, 0), (-1, -1)], ![(1, 0), (1, 0)]],
    ![![(1, 0), (1, 0)], ![(0, 1), (-1, 0)]],
    ![![(0, 0), (-1, 0)], ![(1, 0), (1, 0)]],
    ![![(1, 0), (1, 0)], ![(-1, 0), (0, 0)]],
    ![![(0, 0), (0, 1)], ![(-1, 0), (-1, -1)]],
    ![![(-1, -1), (0, -1)], ![(1, 0), (0, 0)]],
    ![![(0, 1), (0, 0)], ![(0, -1), (1, 0)]],
    ![![(1, 0), (0, 0)], ![(0, 1), (0, 1)]],
    ![![(0, 1), (-1, 0)], ![(0, 0), (1, 0)]],
    ![![(1, 0), (1, 0)], ![(0, 0), (0, 1)]],
    ![![(1, 0), (0, 1)], ![(-1, 1), (-1, 0)]],
    ![![(-1, 1), (-1, 0)], ![(0, -1), (1, 1)]],
    ![![(1, 1), (1, 0)], ![(0, 1), (-1, 1)]],
    ![![(0, 1), (-1, 1)], ![(1, 0), (0, -1)]],
    ![![(1, -1), (1, 0)], ![(0, 1), (-1, 1)]],
    ![![(0, 1), (-1, 1)], ![(-1, 0), (0, -1)]],
    ![![(-1, -2), (0, -1)], ![(1, 1), (1, 0)]],
    ![![(0, 1), (1, 1)], ![(1, 0), (0, 1)]],
    ![![(0, 1), (-1, -1)], ![(-1, 0), (0, 1)]],
    ![![(1, 0), (0, 1)], ![(-1, -1), (-1, -2)]],
    ![![(-1, -1), (-1, 0)], ![(2, 1), (1, 1)]],
    ![![(0, 1), (-1, 1)], ![(-1, -2), (0, -1)]]]

private lemma ePair_penroseGWYMatE (k : Fin 24) (i j : Fin 2) :
    ePair (penroseGWYMatE k i j) = penroseGWYMatPair k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [penroseGWYMatE_def, penroseGWYMatPair, ePair_zero, ePair_one, ePair_neg, ePair_sub,
      ePair_add, ePair_mul, ePair_omega, ePair_omega_sq, ePair_two, eAdd, eSub, eMul, eNeg]

/-- Every matrix in `penroseGWYMatE` has nonzero determinant in `EisensteinInt`. -/
theorem penroseGWYMatE_det_ne_zero (k : Fin 24) : (penroseGWYMatE k).det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_penroseGWYMatE]
  exact (by decide : ∀ m : Fin 24, eDet2 (penroseGWYMatPair m) ≠ (0, 0)) k

private def wYFindImg (M : Fin 2 → Fin 2 → ℤ × ℤ) (j : Fin 8) : Fin 8 :=
  ((List.finRange 8).find?
    fun m ↦ eProjEq (eMatApply M (penroseWildeYPair j)) (penroseWildeYPair m)).getD 0

private lemma penroseGWYMatPair_preserves_bool :
    ∀ k : Fin 24, ∀ j : Fin 8,
      eProjEq (eMatApply (penroseGWYMatPair k) (penroseWildeYPair j))
        (penroseWildeYPair (wYFindImg (penroseGWYMatPair k) j)) = true := by decide

/-- Every matrix in `penroseGWYMatE` maps `penroseWildeYE` into `penroseWildeYE`. -/
theorem penroseGWYMatE_preserves (k : Fin 24) (j : Fin 8) :
    ∃ m : Fin 8,
      (penroseGWYMatE k 0 0 * (penroseWildeYE j).1 +
          penroseGWYMatE k 0 1 * (penroseWildeYE j).2) * (penroseWildeYE m).2 =
        (penroseWildeYE m).1 *
          (penroseGWYMatE k 1 0 * (penroseWildeYE j).1 +
            penroseGWYMatE k 1 1 * (penroseWildeYE j).2) := by
  refine ⟨wYFindImg (penroseGWYMatPair k) j, ePair_injective ?_⟩
  have h := penroseGWYMatPair_preserves_bool k j
  simp only [eProjEq, beq_iff_eq, eMatApply] at h
  simpa only [ePair_mul, ePair_add, ePair_penroseGWYMatE, ePair_penroseWildeY_fst,
    ePair_penroseWildeY_snd] using h

private lemma wY_block_compat_bool :
    (List.finRange 24).all (fun k ↦
      (List.finRange 8).all fun j₁ ↦
        (List.finRange 8).all fun j₂ ↦
          if penroseWildeYBlock j₁ == penroseWildeYBlock j₂ then
            penroseWildeYBlock (wYFindImg (penroseGWYMatPair k) j₁) ==
              penroseWildeYBlock (wYFindImg (penroseGWYMatPair k) j₂)
          else true) = true := by decide

private lemma wY_unique_proj_match :
    ∀ k : Fin 24, ∀ j m : Fin 8,
      eProjEq (eMatApply (penroseGWYMatPair k) (penroseWildeYPair j))
        (penroseWildeYPair m) = true →
      m = wYFindImg (penroseGWYMatPair k) j := by decide

/-- Action of `penroseGWYMatE k` preserves the antipodal-pair partition `penroseWildeYBlock`. -/
theorem penroseGWYMatE_block_compat (k : Fin 24) {j₁ j₂ m₁ m₂ : Fin 8}
    (h₁ : (penroseGWYMatE k 0 0 * (penroseWildeYE j₁).1 +
        penroseGWYMatE k 0 1 * (penroseWildeYE j₁).2) * (penroseWildeYE m₁).2 =
      (penroseWildeYE m₁).1 * (penroseGWYMatE k 1 0 * (penroseWildeYE j₁).1 +
        penroseGWYMatE k 1 1 * (penroseWildeYE j₁).2))
    (h₂ : (penroseGWYMatE k 0 0 * (penroseWildeYE j₂).1 +
        penroseGWYMatE k 0 1 * (penroseWildeYE j₂).2) * (penroseWildeYE m₂).2 =
      (penroseWildeYE m₂).1 * (penroseGWYMatE k 1 0 * (penroseWildeYE j₂).1 +
        penroseGWYMatE k 1 1 * (penroseWildeYE j₂).2))
    (hb : penroseWildeYBlock j₁ = penroseWildeYBlock j₂) :
    penroseWildeYBlock m₁ = penroseWildeYBlock m₂ := by
  have hm₁ : m₁ = wYFindImg (penroseGWYMatPair k) j₁ := wY_unique_proj_match k j₁ m₁ <| by
    have hp := congrArg ePair h₁
    simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWYMatE,
      ePair_penroseWildeY_fst, ePair_penroseWildeY_snd] at hp ⊢
    exact hp
  have hm₂ : m₂ = wYFindImg (penroseGWYMatPair k) j₂ := wY_unique_proj_match k j₂ m₂ <| by
    have hp := congrArg ePair h₂
    simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWYMatE,
      ePair_penroseWildeY_fst, ePair_penroseWildeY_snd] at hp ⊢
    exact hp
  subst hm₁; subst hm₂
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp wY_block_compat_bool
    k (List.mem_finRange k)) j₁ (List.mem_finRange j₁)) j₂ (List.mem_finRange j₂)
  simpa [hb] using hchk

private lemma wY_block_inj_bool :
    (List.finRange 24).all (fun k₁ ↦
      (List.finRange 24).all fun k₂ ↦
        if k₁ != k₂ then
          (List.finRange 4).any fun j ↦
            penroseWildeYBlock (wYFindImg (penroseGWYMatPair k₁) (Fin.castAdd 4 j)) !=
              penroseWildeYBlock (wYFindImg (penroseGWYMatPair k₂) (Fin.castAdd 4 j))
        else true) = true := by decide

/-- Distinct matrices in `penroseGWYMatE` induce distinct permutations of the 4 antipodal pairs. -/
theorem penroseGWYMatE_block_inj {k₁ k₂ : Fin 24} (hne : k₁ ≠ k₂) :
    ∃ j : Fin 4, ∀ m₁ m₂ : Fin 8,
      ((penroseGWYMatE k₁ 0 0 * (penroseWildeYE (Fin.castAdd 4 j)).1 +
          penroseGWYMatE k₁ 0 1 * (penroseWildeYE (Fin.castAdd 4 j)).2) *
          (penroseWildeYE m₁).2 =
        (penroseWildeYE m₁).1 * (penroseGWYMatE k₁ 1 0 * (penroseWildeYE (Fin.castAdd 4 j)).1 +
          penroseGWYMatE k₁ 1 1 * (penroseWildeYE (Fin.castAdd 4 j)).2)) →
      ((penroseGWYMatE k₂ 0 0 * (penroseWildeYE (Fin.castAdd 4 j)).1 +
          penroseGWYMatE k₂ 0 1 * (penroseWildeYE (Fin.castAdd 4 j)).2) *
          (penroseWildeYE m₂).2 =
        (penroseWildeYE m₂).1 * (penroseGWYMatE k₂ 1 0 * (penroseWildeYE (Fin.castAdd 4 j)).1 +
          penroseGWYMatE k₂ 1 1 * (penroseWildeYE (Fin.castAdd 4 j)).2)) →
      penroseWildeYBlock m₁ ≠ penroseWildeYBlock m₂ := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp wY_block_inj_bool k₁ (List.mem_finRange k₁))
    k₂ (List.mem_finRange k₂)
  simp only [show (k₁ != k₂) = true by simp [hne], ↓reduceIte] at hchk
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hchk
  refine ⟨j, fun m₁ m₂ h₁ h₂ ↦ ?_⟩
  have hm₁ : m₁ = wYFindImg (penroseGWYMatPair k₁) (Fin.castAdd 4 j) :=
    wY_unique_proj_match k₁ (Fin.castAdd 4 j) m₁ <| by
      have hp := congrArg ePair h₁
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWYMatE,
        ePair_penroseWildeY_fst, ePair_penroseWildeY_snd] at hp ⊢
      exact hp
  have hm₂ : m₂ = wYFindImg (penroseGWYMatPair k₂) (Fin.castAdd 4 j) :=
    wY_unique_proj_match k₂ (Fin.castAdd 4 j) m₂ <| by
      have hp := congrArg ePair h₂
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_penroseGWYMatE,
        ePair_penroseWildeY_fst, ePair_penroseWildeY_snd] at hp ⊢
      exact hp
  subst hm₁; subst hm₂
  exact bne_iff_ne.mp hj

end MatrixTablesWildeXY

/-! ### 4. Exhaustive 336-Triple Classification for $G_{\widetilde{X}}$ and $G_{\widetilde{Y}}$ -/

section TripleClassification

/-- Explicit $2 \times 2$ matrix over `EisensteinInt` mapping `(1, 0) ↦ p₀`, `(0, 1) ↦ p₁`, and
`(1, 1) ↦ p₂`. -/
def tripleMatXE (p₀ p₁ p₂ : EisensteinInt × EisensteinInt) : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let lam := p₂.1 * p₁.2 - p₂.2 * p₁.1
  let mu := p₀.1 * p₂.2 - p₀.2 * p₂.1
  Matrix.of ![![lam * p₀.1, mu * p₁.1], ![lam * p₀.2, mu * p₁.2]]

/-- Unapplied definitional equality for `tripleMatXE`. -/
theorem tripleMatXE_def (p₀ p₁ p₂ : EisensteinInt × EisensteinInt) :
    tripleMatXE p₀ p₁ p₂ =
      let lam := p₂.1 * p₁.2 - p₂.2 * p₁.1
      let mu := p₀.1 * p₂.2 - p₀.2 * p₂.1
      Matrix.of ![![lam * p₀.1, mu * p₁.1], ![lam * p₀.2, mu * p₁.2]] := by rfl

private def tripleMatXPair (p₀ p₁ p₂ : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 2 → Fin 2 → ℤ × ℤ :=
  let lam := eSub (eMul p₂.1 p₁.2) (eMul p₂.2 p₁.1)
  let mu := eSub (eMul p₀.1 p₂.2) (eMul p₀.2 p₂.1)
  ![![eMul lam p₀.1, eMul mu p₁.1], ![eMul lam p₀.2, eMul mu p₁.2]]

private lemma ePair_tripleMatXE (i₀ i₁ i₂ : Fin 8) (a b : Fin 2) :
    ePair (tripleMatXE (penroseWildeXE i₀) (penroseWildeXE i₁) (penroseWildeXE i₂) a b) =
      tripleMatXPair (penroseWildeXPair i₀) (penroseWildeXPair i₁)
        (penroseWildeXPair i₂) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [tripleMatXE_def, tripleMatXPair, ePair_sub, ePair_mul, ePair_penroseWildeX_fst,
      ePair_penroseWildeX_snd]

private def checkTripleXRow (i₀ : Fin 8) : Bool :=
  (List.finRange 8).all fun i₁ ↦
    (List.finRange 8).all fun i₂ ↦
      if i₀ != i₁ && i₀ != i₂ && i₁ != i₂ then
        let M := tripleMatXPair (penroseWildeXPair i₀) (penroseWildeXPair i₁) (penroseWildeXPair i₂)
        eDet2 M != (0, 0) &&
          eProjEq (eMatApply M (penroseWildeXPair 0)) (penroseWildeXPair i₀) &&
          eProjEq (eMatApply M (penroseWildeXPair 1)) (penroseWildeXPair i₁) &&
          eProjEq (eMatApply M (penroseWildeXPair 4)) (penroseWildeXPair i₂) &&
          (!(List.finRange 8).all (fun j ↦ (List.finRange 8).any fun m ↦
              eProjEq (eMatApply M (penroseWildeXPair j)) (penroseWildeXPair m)) ||
            (List.finRange 24).any fun k ↦ eMatProp M (penroseGWXMatPair k))
      else true

private lemma checkTripleXRow_0 : checkTripleXRow 0 = true := by decide
private lemma checkTripleXRow_1 : checkTripleXRow 1 = true := by decide
private lemma checkTripleXRow_2 : checkTripleXRow 2 = true := by decide
private lemma checkTripleXRow_3 : checkTripleXRow 3 = true := by decide
private lemma checkTripleXRow_4 : checkTripleXRow 4 = true := by decide
private lemma checkTripleXRow_5 : checkTripleXRow 5 = true := by decide
private lemma checkTripleXRow_6 : checkTripleXRow 6 = true := by decide
private lemma checkTripleXRow_7 : checkTripleXRow 7 = true := by decide

/-- Exhaustive 336-triple check for $\widetilde{X}$: any triple `(i₀, i₁, i₂)` of distinct indices
produces an invertible `tripleMatXE` mapping `(0, 1, 4) ↦ (i₀, i₁, i₂)`, and if it preserves
`penroseWildeXE` then it is scalar-proportional to `penroseGWXMatE k` for some `k : Fin 24`. -/
theorem penroseWildeX_triple_classify {i₀ i₁ i₂ : Fin 8}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    let M := tripleMatXE (penroseWildeXE i₀) (penroseWildeXE i₁) (penroseWildeXE i₂)
    M.det ≠ 0 ∧
      ((M 0 0 * (penroseWildeXE 0).1 + M 0 1 * (penroseWildeXE 0).2) * (penroseWildeXE i₀).2 =
        (penroseWildeXE i₀).1 * (M 1 0 * (penroseWildeXE 0).1 +
          M 1 1 * (penroseWildeXE 0).2)) ∧
      ((M 0 0 * (penroseWildeXE 1).1 + M 0 1 * (penroseWildeXE 1).2) * (penroseWildeXE i₁).2 =
        (penroseWildeXE i₁).1 * (M 1 0 * (penroseWildeXE 1).1 +
          M 1 1 * (penroseWildeXE 1).2)) ∧
      ((M 0 0 * (penroseWildeXE 4).1 + M 0 1 * (penroseWildeXE 4).2) * (penroseWildeXE i₂).2 =
        (penroseWildeXE i₂).1 * (M 1 0 * (penroseWildeXE 4).1 +
          M 1 1 * (penroseWildeXE 4).2)) ∧
      ((∀ j : Fin 8, ∃ m : Fin 8,
        (M 0 0 * (penroseWildeXE j).1 + M 0 1 * (penroseWildeXE j).2) * (penroseWildeXE m).2 =
          (penroseWildeXE m).1 * (M 1 0 * (penroseWildeXE j).1 +
            M 1 1 * (penroseWildeXE j).2)) →
        ∃ k : Fin 24, ∀ a b c d : Fin 2,
          M a b * penroseGWXMatE k c d = M c d * penroseGWXMatE k a b) := by
  dsimp only
  have hrow : checkTripleXRow i₀ = true := by
    fin_cases i₀
    exacts [checkTripleXRow_0, checkTripleXRow_1, checkTripleXRow_2, checkTripleXRow_3,
      checkTripleXRow_4, checkTripleXRow_5, checkTripleXRow_6, checkTripleXRow_7]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hrow i₁ (List.mem_finRange i₁)) i₂
    (List.mem_finRange i₂)
  simp only [show (i₀ != i₁ && i₀ != i₂ && i₁ != i₂) = true by simp [h01, h02, h12], ↓reduceIte,
    Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hdet, h0⟩, h1⟩, h4⟩, hor⟩
  refine ⟨?_, ePair_injective ?_, ePair_injective ?_, ePair_injective ?_, fun hpres ↦ ?_⟩
  · rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
    simpa only [ePair_tripleMatXE, ne_eq, bne_iff_ne] using hdet
  · simp only [eProjEq, beq_iff_eq, eMatApply] at h0
    simpa only [ePair_mul, ePair_add, ePair_tripleMatXE, ePair_penroseWildeX_fst,
      ePair_penroseWildeX_snd] using h0
  · simp only [eProjEq, beq_iff_eq, eMatApply] at h1
    simpa only [ePair_mul, ePair_add, ePair_tripleMatXE, ePair_penroseWildeX_fst,
      ePair_penroseWildeX_snd] using h1
  · simp only [eProjEq, beq_iff_eq, eMatApply] at h4
    simpa only [ePair_mul, ePair_add, ePair_tripleMatXE, ePair_penroseWildeX_fst,
      ePair_penroseWildeX_snd] using h4
  · have hall : (List.finRange 8).all (fun j ↦ (List.finRange 8).any fun m ↦
        eProjEq (eMatApply (tripleMatXPair (penroseWildeXPair i₀) (penroseWildeXPair i₁)
          (penroseWildeXPair i₂)) (penroseWildeXPair j)) (penroseWildeXPair m)) = true := by
      rw [List.all_eq_true]; intro j _
      rw [List.any_eq_true]; obtain ⟨m, hm⟩ := hpres j
      refine ⟨m, List.mem_finRange m, ?_⟩
      have hp := congrArg ePair hm
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_tripleMatXE,
        ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at hp ⊢
      exact hp
    simp only [Bool.or_eq_true, Bool.not_eq_true', hall, Bool.true_eq_false, false_or] at hor
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hor
    refine ⟨k, fun a b c d ↦ ePair_injective ?_⟩
    have hprop := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hk a (List.mem_finRange a)) b (List.mem_finRange b))
      c (List.mem_finRange c)) d (List.mem_finRange d)
    simp only [beq_iff_eq] at hprop
    simpa only [ePair_mul, ePair_tripleMatXE, ePair_penroseGWXMatE] using hprop

/-- Explicit $2 \times 2$ matrix over `EisensteinInt` mapping `(1, 0) ↦ p₀`, `(0, 1) ↦ p₁`, and
`(-1, 1) ↦ p₂`. -/
def tripleMatYE (p₀ p₁ p₂ : EisensteinInt × EisensteinInt) : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let lam := p₁.1 * p₂.2 - p₁.2 * p₂.1
  let mu := p₀.1 * p₂.2 - p₀.2 * p₂.1
  Matrix.of ![![lam * p₀.1, mu * p₁.1], ![lam * p₀.2, mu * p₁.2]]

/-- Unapplied definitional equality for `tripleMatYE`. -/
theorem tripleMatYE_def (p₀ p₁ p₂ : EisensteinInt × EisensteinInt) :
    tripleMatYE p₀ p₁ p₂ =
      let lam := p₁.1 * p₂.2 - p₁.2 * p₂.1
      let mu := p₀.1 * p₂.2 - p₀.2 * p₂.1
      Matrix.of ![![lam * p₀.1, mu * p₁.1], ![lam * p₀.2, mu * p₁.2]] := by rfl

private def tripleMatYPair (p₀ p₁ p₂ : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 2 → Fin 2 → ℤ × ℤ :=
  let lam := eSub (eMul p₁.1 p₂.2) (eMul p₁.2 p₂.1)
  let mu := eSub (eMul p₀.1 p₂.2) (eMul p₀.2 p₂.1)
  ![![eMul lam p₀.1, eMul mu p₁.1], ![eMul lam p₀.2, eMul mu p₁.2]]

private lemma ePair_tripleMatYE (i₀ i₁ i₂ : Fin 8) (a b : Fin 2) :
    ePair (tripleMatYE (penroseWildeYE i₀) (penroseWildeYE i₁) (penroseWildeYE i₂) a b) =
      tripleMatYPair (penroseWildeYPair i₀) (penroseWildeYPair i₁)
        (penroseWildeYPair i₂) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [tripleMatYE_def, tripleMatYPair, ePair_sub, ePair_mul, ePair_penroseWildeY_fst,
      ePair_penroseWildeY_snd]

private def checkTripleYRow (i₀ : Fin 8) : Bool :=
  (List.finRange 8).all fun i₁ ↦
    (List.finRange 8).all fun i₂ ↦
      if i₀ != i₁ && i₀ != i₂ && i₁ != i₂ then
        let M := tripleMatYPair (penroseWildeYPair i₀) (penroseWildeYPair i₁) (penroseWildeYPair i₂)
        eDet2 M != (0, 0) &&
          eProjEq (eMatApply M (penroseWildeYPair 0)) (penroseWildeYPair i₀) &&
          eProjEq (eMatApply M (penroseWildeYPair 1)) (penroseWildeYPair i₁) &&
          eProjEq (eMatApply M (penroseWildeYPair 2)) (penroseWildeYPair i₂) &&
          (!(List.finRange 8).all (fun j ↦ (List.finRange 8).any fun m ↦
              eProjEq (eMatApply M (penroseWildeYPair j)) (penroseWildeYPair m)) ||
            (List.finRange 24).any fun k ↦ eMatProp M (penroseGWYMatPair k))
      else true

private lemma checkTripleYRow_0 : checkTripleYRow 0 = true := by decide
private lemma checkTripleYRow_1 : checkTripleYRow 1 = true := by decide
private lemma checkTripleYRow_2 : checkTripleYRow 2 = true := by decide
private lemma checkTripleYRow_3 : checkTripleYRow 3 = true := by decide
private lemma checkTripleYRow_4 : checkTripleYRow 4 = true := by decide
private lemma checkTripleYRow_5 : checkTripleYRow 5 = true := by decide
private lemma checkTripleYRow_6 : checkTripleYRow 6 = true := by decide
private lemma checkTripleYRow_7 : checkTripleYRow 7 = true := by decide

/-- Exhaustive 336-triple check for $\widetilde{Y}$: any triple `(i₀, i₁, i₂)` of distinct indices
produces an invertible `tripleMatYE` mapping `(0, 1, 2) ↦ (i₀, i₁, i₂)`, and if it preserves
`penroseWildeYE` then it is scalar-proportional to `penroseGWYMatE k` for some `k : Fin 24`. -/
theorem penroseWildeY_triple_classify {i₀ i₁ i₂ : Fin 8}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    let M := tripleMatYE (penroseWildeYE i₀) (penroseWildeYE i₁) (penroseWildeYE i₂)
    M.det ≠ 0 ∧
      ((M 0 0 * (penroseWildeYE 0).1 + M 0 1 * (penroseWildeYE 0).2) * (penroseWildeYE i₀).2 =
        (penroseWildeYE i₀).1 * (M 1 0 * (penroseWildeYE 0).1 +
          M 1 1 * (penroseWildeYE 0).2)) ∧
      ((M 0 0 * (penroseWildeYE 1).1 + M 0 1 * (penroseWildeYE 1).2) * (penroseWildeYE i₁).2 =
        (penroseWildeYE i₁).1 * (M 1 0 * (penroseWildeYE 1).1 +
          M 1 1 * (penroseWildeYE 1).2)) ∧
      ((M 0 0 * (penroseWildeYE 2).1 + M 0 1 * (penroseWildeYE 2).2) * (penroseWildeYE i₂).2 =
        (penroseWildeYE i₂).1 * (M 1 0 * (penroseWildeYE 2).1 +
          M 1 1 * (penroseWildeYE 2).2)) ∧
      ((∀ j : Fin 8, ∃ m : Fin 8,
        (M 0 0 * (penroseWildeYE j).1 + M 0 1 * (penroseWildeYE j).2) * (penroseWildeYE m).2 =
          (penroseWildeYE m).1 * (M 1 0 * (penroseWildeYE j).1 +
            M 1 1 * (penroseWildeYE j).2)) →
        ∃ k : Fin 24, ∀ a b c d : Fin 2,
          M a b * penroseGWYMatE k c d = M c d * penroseGWYMatE k a b) := by
  dsimp only
  have hrow : checkTripleYRow i₀ = true := by
    fin_cases i₀
    exacts [checkTripleYRow_0, checkTripleYRow_1, checkTripleYRow_2, checkTripleYRow_3,
      checkTripleYRow_4, checkTripleYRow_5, checkTripleYRow_6, checkTripleYRow_7]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hrow i₁ (List.mem_finRange i₁)) i₂
    (List.mem_finRange i₂)
  simp only [show (i₀ != i₁ && i₀ != i₂ && i₁ != i₂) = true by simp [h01, h02, h12], ↓reduceIte,
    Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hdet, h0⟩, h1⟩, h2⟩, hor⟩
  refine ⟨?_, ePair_injective ?_, ePair_injective ?_, ePair_injective ?_, fun hpres ↦ ?_⟩
  · rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
    simpa only [ePair_tripleMatYE, ne_eq, bne_iff_ne] using hdet
  · simp only [eProjEq, beq_iff_eq, eMatApply] at h0
    simpa only [ePair_mul, ePair_add, ePair_tripleMatYE, ePair_penroseWildeY_fst,
      ePair_penroseWildeY_snd] using h0
  · simp only [eProjEq, beq_iff_eq, eMatApply] at h1
    simpa only [ePair_mul, ePair_add, ePair_tripleMatYE, ePair_penroseWildeY_fst,
      ePair_penroseWildeY_snd] using h1
  · simp only [eProjEq, beq_iff_eq, eMatApply] at h2
    simpa only [ePair_mul, ePair_add, ePair_tripleMatYE, ePair_penroseWildeY_fst,
      ePair_penroseWildeY_snd] using h2
  · have hall : (List.finRange 8).all (fun j ↦ (List.finRange 8).any fun m ↦
        eProjEq (eMatApply (tripleMatYPair (penroseWildeYPair i₀) (penroseWildeYPair i₁)
          (penroseWildeYPair i₂)) (penroseWildeYPair j)) (penroseWildeYPair m)) = true := by
      rw [List.all_eq_true]; intro j _
      rw [List.any_eq_true]; obtain ⟨m, hm⟩ := hpres j
      refine ⟨m, List.mem_finRange m, ?_⟩
      have hp := congrArg ePair hm
      simp only [eProjEq, beq_iff_eq, eMatApply, ePair_mul, ePair_add, ePair_tripleMatYE,
        ePair_penroseWildeY_fst, ePair_penroseWildeY_snd] at hp ⊢
      exact hp
    simp only [Bool.or_eq_true, Bool.not_eq_true', hall, Bool.true_eq_false, false_or] at hor
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hor
    refine ⟨k, fun a b c d ↦ ePair_injective ?_⟩
    have hprop := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hk a (List.mem_finRange a)) b (List.mem_finRange b))
      c (List.mem_finRange c)) d (List.mem_finRange d)
    simp only [beq_iff_eq] at hprop
    simpa only [ePair_mul, ePair_tripleMatYE, ePair_penroseGWYMatE] using hprop

end TripleClassification

/-! ### 5. Simple-Morphism Invariance and `PS4` Witness Generator (Section 4.2) -/

section PenroseSignaturesAndWitness

private def penroseFullMatPair : Fin 10 → Fin 2 → Fin 4 → ℤ × ℤ :=
  ![![![(1, 0), (0, 0), (1, 1), (1, 1)], ![(1, 0), (0, 0), (0, -1), (0, -1)]],
    ![![(0, 0), (1, 0), (1, 1), (-1, -1)], ![(0, 0), (1, 0), (0, -1), (0, 1)]],
    ![![(1, 0), (0, 0), (1, 1), (0, -1)], ![(0, 0), (1, 0), (0, -1), (-1, -1)]],
    ![![(0, 0), (1, 0), (1, 1), (0, 1)], ![(1, 0), (0, 0), (0, -1), (1, 1)]],
    ![![(0, 0), (1, 0), (0, -1), (1, 0)], ![(1, 0), (0, 0), (-1, 0), (0, -1)]],
    ![![(1, 0), (0, 0), (0, -1), (-1, 0)], ![(0, 0), (1, 0), (-1, 0), (0, 1)]],
    ![![(1, 0), (0, 0), (-1, 0), (1, 1)], ![(0, 0), (1, 0), (1, 1), (1, 0)]],
    ![![(0, 0), (1, 0), (-1, 0), (-1, -1)], ![(1, 0), (0, 0), (1, 1), (-1, 0)]],
    ![![(1, 0), (1, 0), (0, 1), (0, 0)], ![(1, 0), (1, 0), (-1, -1), (0, 0)]],
    ![![(1, 0), (-1, 0), (0, 0), (0, 1)], ![(1, 0), (-1, 0), (0, 0), (-1, -1)]]]

private lemma ePair_penroseFullMatE (i : Fin 10) (r : Fin 2) (k : Fin 4) :
    ePair (penroseMatE i r k) = penroseFullMatPair i r k := by
  fin_cases i <;> fin_cases r <;> fin_cases k <;>
    simp [penroseMatE_def, penroseFullMatPair, ePair_zero, ePair_one, ePair_neg, ePair_omega,
      ePair_omega_sq, eNeg]

private def fullSigPair (a b c : Fin 10) : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![eNeg (eDet4 (penroseFullMatPair a 0) (penroseFullMatPair b 0)
        (penroseFullMatPair b 1) (penroseFullMatPair c 1)),
      eNeg (eDet4 (penroseFullMatPair a 1) (penroseFullMatPair b 0)
        (penroseFullMatPair b 1) (penroseFullMatPair c 1))],
    ![eDet4 (penroseFullMatPair a 0) (penroseFullMatPair b 0)
        (penroseFullMatPair b 1) (penroseFullMatPair c 0),
      eDet4 (penroseFullMatPair a 1) (penroseFullMatPair b 0)
        (penroseFullMatPair b 1) (penroseFullMatPair c 0)]]

private lemma ePair_penroseSigMatE_full (a b c : Fin 10) (i j : Fin 2) :
    ePair (penroseSigMatE a b c i j) = fullSigPair a b c i j := by
  fin_cases i <;> fin_cases j <;>
    simp [penroseSigMatE_def, projSignatureMatrix_def, fullSigPair, ePair_neg, ePair_det4,
      ePair_penroseFullMatE]

private def wildePtsPair (i : Fin 10) : Fin 8 → (ℤ × ℤ) × (ℤ × ℤ) :=
  if i.1 < 8 then penroseWildeXPair else penroseWildeYPair

private lemma ePair_wildePtsE_fst (i : Fin 10) (j : Fin 8) :
    ePair ((if i.1 < 8 then penroseWildeXE else penroseWildeYE) j).1 = (wildePtsPair i j).1 := by
  by_cases hi : i.1 < 8
  · simp only [hi, ↓reduceIte, wildePtsPair]; exact ePair_penroseWildeX_fst j
  · simp only [hi, ↓reduceIte, wildePtsPair]; exact ePair_penroseWildeY_fst j

private lemma ePair_wildePtsE_snd (i : Fin 10) (j : Fin 8) :
    ePair ((if i.1 < 8 then penroseWildeXE else penroseWildeYE) j).2 = (wildePtsPair i j).2 := by
  by_cases hi : i.1 < 8
  · simp only [hi, ↓reduceIte, wildePtsPair]; exact ePair_penroseWildeX_snd j
  · simp only [hi, ↓reduceIte, wildePtsPair]; exact ePair_penroseWildeY_snd j

private def checkWildeTriple (a b c : Fin 10) : Bool :=
  (List.finRange 8).all fun j ↦
    (List.finRange 8).any fun k ↦
      eProjEq (eMatApply (fullSigPair a b c) (wildePtsPair a j)) (wildePtsPair c k)

private def checkWildeRow (a : Fin 10) : Bool :=
  (List.finRange 10).all fun b ↦
    (List.finRange 10).all fun c ↦
      if a != b && b != c && a < c then checkWildeTriple a b c else true

private lemma checkWildeRow_0 : checkWildeRow 0 = true := by decide
private lemma checkWildeRow_1 : checkWildeRow 1 = true := by decide
private lemma checkWildeRow_2 : checkWildeRow 2 = true := by decide
private lemma checkWildeRow_3 : checkWildeRow 3 = true := by decide
private lemma checkWildeRow_4 : checkWildeRow 4 = true := by decide
private lemma checkWildeRow_5 : checkWildeRow 5 = true := by decide
private lemma checkWildeRow_6 : checkWildeRow 6 = true := by decide
private lemma checkWildeRow_7 : checkWildeRow 7 = true := by decide
private lemma checkWildeRow_8 : checkWildeRow 8 = true := by decide
private lemma checkWildeRow_9 : checkWildeRow 9 = true := by decide

/-- For every ordered triple `a < c` with `a ≠ b, b ≠ c` in the full 10-line Penrose spread, the
$2 \times 2$ signature matrix sends each $\widetilde{X}/\widetilde{Y}$ parameter point of $L_a$
into that of $L_c$. -/
theorem penrose_sig_invariant_lt_E {a b c : Fin 10} (hab : a ≠ b) (hbc : b ≠ c) (hac : a < c)
    (j : Fin 8) :
    let ptsa := if a.1 < 8 then penroseWildeXE else penroseWildeYE
    let ptsc := if c.1 < 8 then penroseWildeXE else penroseWildeYE
    let M := penroseSigMatE a b c
    ∃ k : Fin 8,
      (M 0 0 * (ptsa j).1 + M 0 1 * (ptsa j).2) * (ptsc k).2 =
        (ptsc k).1 * (M 1 0 * (ptsa j).1 + M 1 1 * (ptsa j).2) := by
  dsimp only
  have hrow : checkWildeRow a = true := by
    fin_cases a; exacts [checkWildeRow_0, checkWildeRow_1, checkWildeRow_2, checkWildeRow_3,
      checkWildeRow_4, checkWildeRow_5, checkWildeRow_6, checkWildeRow_7, checkWildeRow_8,
      checkWildeRow_9]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hrow b (List.mem_finRange b))
    c (List.mem_finRange c)
  simp only [show (a != b && b != c && decide (a < c)) = true by simp [hab, hbc, hac],
    ↓reduceIte, checkWildeTriple] at hchk
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hchk j (List.mem_finRange j))
  refine ⟨k, ePair_injective ?_⟩
  simp only [eProjEq, beq_iff_eq, eMatApply] at hk
  simpa only [ePair_mul, ePair_add, ePair_penroseSigMatE_full, ePair_wildePtsE_fst,
    ePair_wildePtsE_snd] using hk

/-- Every homogeneous pair of the $i$-th full Penrose line ($\widetilde{X}$ for $i < 8$,
$\widetilde{Y}$ for $i = 8, 9$) is nonzero. -/
theorem wildePtsE_ne_zero (i : Fin 10) (j : Fin 8) :
    ((if i.1 < 8 then penroseWildeXE else penroseWildeYE) j).1 ≠ 0 ∨
      ((if i.1 < 8 then penroseWildeXE else penroseWildeYE) j).2 ≠ 0 := by
  by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte] <;>
    [exact penroseWildeXE_ne_zero j; exact penroseWildeYE_ne_zero j]

/-- Explicit $S_4 \setminus A_4$ witness matrix $\begin{pmatrix} -1 & 1 \\ 1 & -2t - 1
\end{pmatrix}$ over `EisensteinInt` (Section 4.2). -/
def ps4GenMatE : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  Matrix.of ![![-1, 1], ![1, -2 * QuadraticAlgebra.omega - 1]]

/-- Unapplied definitional equality for `ps4GenMatE`. -/
theorem ps4GenMatE_def : ps4GenMatE =
    Matrix.of ![![-1, 1], ![1, -2 * QuadraticAlgebra.omega - 1]] := by rfl

private def ps4GenPair : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![(-1, 0), (1, 0)], ![(1, 0), (-1, -2)]]

private lemma ePair_ps4GenMatE (i j : Fin 2) :
    ePair (ps4GenMatE i j) = ps4GenPair i j := by
  fin_cases i <;> fin_cases j <;>
    simp [ps4GenMatE_def, ps4GenPair, ePair_one, ePair_neg, ePair_sub, ePair_mul, ePair_omega,
      ePair_two, eSub, eMul, eNeg]

/-- `ps4GenMatE` has nonzero determinant. -/
theorem ps4GenMatE_det_ne_zero : ps4GenMatE.det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_ps4GenMatE]; decide

/-- Matrix identity $\pi(L_2, L_4, L_0) \circ \pi(L_0, L_1, L_2) = 9 \cdot \mathrm{ps4GenMatE}$
over `EisensteinInt` (Section 4.2). -/
theorem ps4_gen_mat_eq :
    penroseSigMatE 2 4 0 * penroseSigMatE 0 1 2 = (9 : EisensteinInt) • ps4GenMatE := by
  refine Matrix.ext fun i j ↦ ePair_injective ?_
  rw [ePair_mat_mul (ePair_penroseSigMatE_full 2 4 0) (ePair_penroseSigMatE_full 0 1 2),
    Matrix.smul_apply, smul_eq_mul, ePair_mul, ePair_ps4GenMatE, ePair_nine]
  fin_cases i <;> fin_cases j <;> decide

/-- `ps4GenMatE` maps `penroseXE 2` ($t$) outside `penroseXE`. -/
theorem ps4GenMatE_two_not_X (j : Fin 4) :
    (ps4GenMatE 0 0 * (penroseXE 2).1 + ps4GenMatE 0 1 * (penroseXE 2).2) * (penroseXE j).2 ≠
      (penroseXE j).1 *
        (ps4GenMatE 1 0 * (penroseXE 2).1 + ps4GenMatE 1 1 * (penroseXE 2).2) := by
  intro h
  have h' := congrArg ePair h
  rw [← penroseWildeXE_castAdd 2, ← penroseWildeXE_castAdd j, ePair_mul, ePair_mul, ePair_add,
    ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul, ePair_ps4GenMatE, ePair_ps4GenMatE,
    ePair_ps4GenMatE, ePair_ps4GenMatE, ePair_penroseWildeX_fst, ePair_penroseWildeX_snd,
    ePair_penroseWildeX_fst, ePair_penroseWildeX_snd] at h'
  exact (by decide : ∀ m : Fin 4,
    eMul (eAdd (eMul (ps4GenPair 0 0) (penroseWildeXPair 2).1)
      (eMul (ps4GenPair 0 1) (penroseWildeXPair 2).2)) (penroseWildeXPair (Fin.castAdd 4 m)).2 ≠
    eMul (penroseWildeXPair (Fin.castAdd 4 m)).1 (eAdd (eMul (ps4GenPair 1 0)
      (penroseWildeXPair 2).1) (eMul (ps4GenPair 1 1) (penroseWildeXPair 2).2))) j h'

end PenroseSignaturesAndWitness

/-! ### 6. Double-Penrose Matrix $A$ and Quartic Ideal Vanishing Data (Section 4.3) -/

section DoublePenroseData

/-- Homogeneous vector over `EisensteinInt` for the `m`-th Penrose parameter point on line
$L_i$. -/
def penroseLineVecE (i : Fin 10) (m : Fin 4) : Fin 4 → EisensteinInt :=
  let pr := if i.1 < 8 then penroseXE m else penroseYE m
  fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k

/-- Unapplied definitional equality for `penroseLineVecE`. -/
theorem penroseLineVecE_def (i : Fin 10) (m : Fin 4) :
    penroseLineVecE i m =
      let pr := if i.1 < 8 then penroseXE m else penroseYE m
      fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k := by rfl

/-- Homogeneous vector over `EisensteinInt` for the `m`-th quasi-Penrose parameter point on line
$L_i$. -/
def quasiLineVecE (i : Fin 10) (m : Fin 4) : Fin 4 → EisensteinInt :=
  let pr := if i.1 < 8 then penroseQuasiXE m else penroseQuasiYE m
  fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k

/-- Unapplied definitional equality for `quasiLineVecE`. -/
theorem quasiLineVecE_def (i : Fin 10) (m : Fin 4) :
    quasiLineVecE i m =
      let pr := if i.1 < 8 then penroseQuasiXE m else penroseQuasiYE m
      fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k := by rfl

private def penroseLinePair (i : Fin 10) (m : Fin 4) (k : Fin 4) : ℤ × ℤ :=
  let pr := if i.1 < 8 then penroseWildeXPair (Fin.castAdd 4 m)
    else penroseWildeYPair (Fin.castAdd 4 m)
  eAdd (eMul pr.1 (penroseFullMatPair i 0 k)) (eMul pr.2 (penroseFullMatPair i 1 k))

private def quasiLinePair (i : Fin 10) (m : Fin 4) (k : Fin 4) : ℤ × ℤ :=
  let pr := if i.1 < 8 then penroseWildeXPair (Fin.natAdd 4 m)
    else penroseWildeYPair (Fin.natAdd 4 m)
  eAdd (eMul pr.1 (penroseFullMatPair i 0 k)) (eMul pr.2 (penroseFullMatPair i 1 k))

private lemma ePair_penroseLineVecE (i : Fin 10) (m k : Fin 4) :
    ePair (penroseLineVecE i m k) = penroseLinePair i m k := by
  rw [penroseLineVecE_def, penroseLinePair]
  by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte, ePair_add, ePair_mul, ePair_penroseFullMatE]
  · rw [← penroseWildeXE_castAdd m, ePair_penroseWildeX_fst, ePair_penroseWildeX_snd]
  · rw [← penroseWildeYE_castAdd m, ePair_penroseWildeY_fst, ePair_penroseWildeY_snd]

private lemma ePair_quasiLineVecE (i : Fin 10) (m k : Fin 4) :
    ePair (quasiLineVecE i m k) = quasiLinePair i m k := by
  rw [quasiLineVecE_def, quasiLinePair]
  by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte, ePair_add, ePair_mul, ePair_penroseFullMatE]
  · rw [← penroseWildeXE_natAdd m, ePair_penroseWildeX_fst, ePair_penroseWildeX_snd]
  · rw [← penroseWildeYE_natAdd m, ePair_penroseWildeY_fst, ePair_penroseWildeY_snd]

/-- Every vector in `penroseLineVecE` has a nonzero coordinate. -/
theorem penroseLineVecE_ne_zero (i : Fin 10) (m : Fin 4) :
    ∃ k : Fin 4, penroseLineVecE i m k ≠ 0 := by
  have hdec : ∀ i : Fin 10, ∀ m : Fin 4, ∃ k : Fin 4, penroseLinePair i m k ≠ (0, 0) := by decide
  obtain ⟨k, hk⟩ := hdec i m
  exact ⟨k, fun h ↦ hk (by rw [← ePair_penroseLineVecE, h, ePair_zero])⟩

/-- Every vector in `quasiLineVecE` has a nonzero coordinate. -/
theorem quasiLineVecE_ne_zero (i : Fin 10) (m : Fin 4) :
    ∃ k : Fin 4, quasiLineVecE i m k ≠ 0 := by
  have hdec : ∀ i : Fin 10, ∀ m : Fin 4, ∃ k : Fin 4, quasiLinePair i m k ≠ (0, 0) := by decide
  obtain ⟨k, hk⟩ := hdec i m
  exact ⟨k, fun h ↦ hk (by rw [← ePair_quasiLineVecE, h, ePair_zero])⟩

/-- The $4 \times 4$ projective transformation matrix $A$ (Section 4.3) mapping
$\mathcal{P}$ bijectively onto $\mathcal{Q}$. -/
def doublePenroseAMatE : Matrix (Fin 4) (Fin 4) EisensteinInt :=
  Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, -1], ![-1, -1, 0, 0], ![-1, 1, 0, 0]]

/-- Unapplied definitional equality for `doublePenroseAMatE`. -/
theorem doublePenroseAMatE_def : doublePenroseAMatE =
    Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, -1], ![-1, -1, 0, 0], ![-1, 1, 0, 0]] := by rfl

private def doublePenroseAPair : Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![(0, 0), (0, 0), (1, 0), (1, 0)],
    ![(0, 0), (0, 0), (1, 0), (-1, 0)],
    ![(-1, 0), (-1, 0), (0, 0), (0, 0)],
    ![(-1, 0), (1, 0), (0, 0), (0, 0)]]

private lemma ePair_doublePenroseAMatE (i j : Fin 4) :
    ePair (doublePenroseAMatE i j) = doublePenroseAPair i j := by
  fin_cases i <;> fin_cases j <;>
    simp [doublePenroseAMatE_def, doublePenroseAPair, ePair_zero, ePair_one, ePair_neg, eNeg]

/-- Explicit involution on `Fin 10 × Fin 4` tracking $A \cdot \mathcal{P} = \mathcal{Q}$. -/
def doublePenroseMapIdx : Fin 10 × Fin 4 → Fin 10 × Fin 4
  | (i, m) =>
    (![0, 1, 3, 2, 6, 7, 4, 5, 8, 9] i,
      if i.1 < 8 then ![2, 3, 0, 1] m else ![3, 2, 1, 0] m)

/-- Unapplied definitional equality for `doublePenroseMapIdx`. -/
theorem doublePenroseMapIdx_def (p : Fin 10 × Fin 4) :
    doublePenroseMapIdx p =
      (![0, 1, 3, 2, 6, 7, 4, 5, 8, 9] p.1,
        if p.1.1 < 8 then ![2, 3, 0, 1] p.2 else ![3, 2, 1, 0] p.2) := by rfl

/-- `doublePenroseMapIdx` is bijective on `Fin 10 × Fin 4`. -/
theorem doublePenroseMapIdx_bijective : Function.Bijective doublePenroseMapIdx :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, rfl⟩

/-- The projective matrix `doublePenroseAMatE` sends `penroseLineVecE p.1 p.2` proportionally to
`quasiLineVecE (doublePenroseMapIdx p).1 (doublePenroseMapIdx p).2`. -/
theorem doublePenroseAMatE_maps_lineVecE (p : Fin 10 × Fin 4) (a b : Fin 4) :
    (doublePenroseAMatE *ᵥ penroseLineVecE p.1 p.2) a *
        quasiLineVecE (doublePenroseMapIdx p).1 (doublePenroseMapIdx p).2 b =
      (doublePenroseAMatE *ᵥ penroseLineVecE p.1 p.2) b *
        quasiLineVecE (doublePenroseMapIdx p).1 (doublePenroseMapIdx p).2 a := by
  refine ePair_injective ?_
  rw [ePair_mul, ePair_mul, ePair_mulVec4, ePair_mulVec4]
  simp only [ePair_doublePenroseAMatE, ePair_penroseLineVecE, ePair_quasiLineVecE]
  exact (by decide : ∀ q : Fin 10 × Fin 4, ∀ r s : Fin 4,
    eMul (eMatVec4 doublePenroseAPair (penroseLinePair q.1 q.2) r)
      (quasiLinePair (doublePenroseMapIdx q).1 (doublePenroseMapIdx q).2 s) =
    eMul (eMatVec4 doublePenroseAPair (penroseLinePair q.1 q.2) s)
      (quasiLinePair (doublePenroseMapIdx q).1 (doublePenroseMapIdx q).2 r)) p a b

private def evalIPPair (k : Fin 5) (v : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  let x := v 0; let y := v 1; let z := v 2; let w := v 3
  match k with
  | 0 => eMul (eMul (eMul x y) z) w
  | 1 => eAdd (eAdd (eMul (ePow x 3) w) (eMul (ePow y 3) w)) (eMul (ePow z 3) w)
  | 2 => eAdd (eSub (eMul (ePow x 3) z) (eMul (ePow y 3) z)) (eMul z (ePow w 3))
  | 3 => eAdd (eSub (eMul x (ePow y 3)) (eMul x (ePow z 3))) (eMul x (ePow w 3))
  | 4 => eSub (eSub (eMul (ePow x 3) y) (eMul y (ePow z 3))) (eMul y (ePow w 3))

private def evalIQPair (k : Fin 5) (v : Fin 4 → ℤ × ℤ) : ℤ × ℤ :=
  let x := v 0; let y := v 1; let z := v 2; let w := v 3
  match k with
  | 0 => eAdd (eSub (eSub (eMul (ePow x 2) (ePow z 2)) (eMul (ePow y 2) (ePow z 2)))
    (eMul (ePow x 2) (ePow w 2))) (eMul (ePow y 2) (ePow w 2))
  | 1 => eAdd (eSub (eAdd (eSub (eSub (eSub (eAdd (ePow x 4)
    (eMul (eMul (2, 0) (ePow x 3)) y)) (eMul (eMul (2, 0) x) (ePow y 3))) (ePow y 4))
    (eMul (eMul (2, 0) x) (ePow z 3))) (eMul (eMul (2, 0) y) (ePow z 3)))
    (eMul (eMul (eMul (6, 0) x) z) (ePow w 2))) (eMul (eMul (eMul (6, 0) y) z) (ePow w 2))
  | 2 => eSub (eSub (eSub (eSub (eSub (eAdd (eSub (ePow x 4)
    (eMul (eMul (2, 0) (ePow x 3)) y)) (eMul (eMul (2, 0) x) (ePow y 3))) (ePow y 4))
    (eMul (eMul (eMul (6, 0) x) (ePow z 2)) w)) (eMul (eMul (eMul (6, 0) y) (ePow z 2)) w))
    (eMul (eMul (2, 0) x) (ePow w 3))) (eMul (eMul (2, 0) y) (ePow w 3))
  | 3 => eSub (eAdd (eSub (eAdd (eAdd (eAdd (eAdd
    (eMul (eMul (eMul (6, 0) (ePow x 2)) y) z) (eMul (eMul (2, 0) (ePow y 3)) z)) (ePow z 4))
    (eMul (eMul (eMul (6, 0) (ePow x 2)) y) w)) (eMul (eMul (2, 0) (ePow y 3)) w))
    (eMul (eMul (2, 0) (ePow z 3)) w)) (eMul (eMul (2, 0) z) (ePow w 3))) (ePow w 4)
  | 4 => eSub (eSub (eAdd (eSub (eSub (eAdd (eAdd
    (eMul (eMul (2, 0) (ePow x 3)) z) (eMul (eMul (eMul (6, 0) x) (ePow y 2)) z)) (ePow z 4))
    (eMul (eMul (2, 0) (ePow x 3)) w)) (eMul (eMul (eMul (6, 0) x) (ePow y 2)) w))
    (eMul (eMul (2, 0) (ePow z 3)) w)) (eMul (eMul (2, 0) z) (ePow w 3))) (ePow w 4)

private lemma evalIPPair_zero :
    ∀ i : Fin 10, ∀ m : Fin 4, ∀ k : Fin 5,
      evalIPPair k (penroseLinePair i m) = (0, 0) := by decide

private lemma evalIQPair_zero :
    ∀ i : Fin 10, ∀ m : Fin 4, ∀ k : Fin 5,
      evalIQPair k (quasiLinePair i m) = (0, 0) := by decide

/-- All 5 quartic generators of $I_{\mathcal{P}}$ (Section 4.3) vanish on every
`penroseLineVecE i m`. -/
theorem penroseLineVecE_vanishes_IP (i : Fin 10) (m : Fin 4) :
    let v := penroseLineVecE i m
    let x := v 0; let y := v 1; let z := v 2; let w := v 3
    x * y * z * w = 0 ∧
      x ^ 3 * w + y ^ 3 * w + z ^ 3 * w = 0 ∧
      x ^ 3 * z - y ^ 3 * z + z * w ^ 3 = 0 ∧
      x * y ^ 3 - x * z ^ 3 + x * w ^ 3 = 0 ∧
      x ^ 3 * y - y * z ^ 3 - y * w ^ 3 = 0 := by
  dsimp only
  refine ⟨ePair_injective ?_, ePair_injective ?_, ePair_injective ?_, ePair_injective ?_,
    ePair_injective ?_⟩
  · simpa [evalIPPair, ePair_mul, ePair_penroseLineVecE, ePair_zero] using evalIPPair_zero i m 0
  · simpa [evalIPPair, ePair_add, ePair_mul, ePair_pow, ePair_penroseLineVecE, ePair_zero]
      using evalIPPair_zero i m 1
  · simpa [evalIPPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_penroseLineVecE,
      ePair_zero] using evalIPPair_zero i m 2
  · simpa [evalIPPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_penroseLineVecE,
      ePair_zero] using evalIPPair_zero i m 3
  · simpa [evalIPPair, ePair_sub, ePair_mul, ePair_pow, ePair_penroseLineVecE, ePair_zero]
      using evalIPPair_zero i m 4

/-- All 5 quartic generators of $I_{\mathcal{Q}}$ (Section 4.3) vanish on every
`quasiLineVecE i m`. -/
theorem quasiLineVecE_vanishes_IQ (i : Fin 10) (m : Fin 4) :
    let v := quasiLineVecE i m
    let x := v 0; let y := v 1; let z := v 2; let w := v 3
    x ^ 2 * z ^ 2 - y ^ 2 * z ^ 2 - x ^ 2 * w ^ 2 + y ^ 2 * w ^ 2 = 0 ∧
      x ^ 4 + 2 * x ^ 3 * y - 2 * x * y ^ 3 - y ^ 4 - 2 * x * z ^ 3 + 2 * y * z ^ 3 -
        6 * x * z * w ^ 2 + 6 * y * z * w ^ 2 = 0 ∧
      x ^ 4 - 2 * x ^ 3 * y + 2 * x * y ^ 3 - y ^ 4 - 6 * x * z ^ 2 * w -
        6 * y * z ^ 2 * w - 2 * x * w ^ 3 - 2 * y * w ^ 3 = 0 ∧
      6 * x ^ 2 * y * z + 2 * y ^ 3 * z + z ^ 4 + 6 * x ^ 2 * y * w + 2 * y ^ 3 * w -
        2 * z ^ 3 * w + 2 * z * w ^ 3 - w ^ 4 = 0 ∧
      2 * x ^ 3 * z + 6 * x * y ^ 2 * z + z ^ 4 - 2 * x ^ 3 * w - 6 * x * y ^ 2 * w +
        2 * z ^ 3 * w - 2 * z * w ^ 3 - w ^ 4 = 0 := by
  dsimp only
  refine ⟨ePair_injective ?_, ePair_injective ?_, ePair_injective ?_, ePair_injective ?_,
    ePair_injective ?_⟩
  · simpa [evalIQPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_quasiLineVecE, ePair_zero]
      using evalIQPair_zero i m 0
  · simpa [evalIQPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_quasiLineVecE,
      ePair_two, ePair_six, ePair_zero] using evalIQPair_zero i m 1
  · simpa [evalIQPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_quasiLineVecE,
      ePair_two, ePair_six, ePair_zero] using evalIQPair_zero i m 2
  · simpa [evalIQPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_quasiLineVecE,
      ePair_two, ePair_six, ePair_zero] using evalIQPair_zero i m 3
  · simpa [evalIQPair, ePair_add, ePair_sub, ePair_mul, ePair_pow, ePair_quasiLineVecE,
      ePair_two, ePair_six, ePair_zero] using evalIQPair_zero i m 4

end DoublePenroseData

end Papers.arxiv_2511_05454
