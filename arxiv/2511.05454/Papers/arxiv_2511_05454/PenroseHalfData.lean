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

public import Papers.arxiv_2511_05454.PenroseConfig

/-!
# Computable Matrix and Incidence Data for the Half-Penrose Configuration

Explicit `EisensteinInt` matrix generators for $\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}})$,
$\mathrm{Aut}_Y(\mathbb{P}^1_{\mathbb{C}})$, transposition obstructions, projection signature
matrices, and decidable verification lemmas for Section 4.1 of Kettinger (arXiv:2511.05454) under
standard Lean axioms.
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

end EisensteinComputable

/-! ### 2. Explicit Enumeration of $A_4 \subseteq S_4$ and Parameter Pairs -/

section EnumerationAndPairs

/-- Enumeration of the 12 even permutations in `Equiv.Perm (Fin 4)`. -/
def penroseEvenPerm : Fin 12 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2 * Equiv.swap 2 1
  | 6 => Equiv.swap 0 1 * Equiv.swap 1 3
  | 7 => Equiv.swap 0 3 * Equiv.swap 3 1
  | 8 => Equiv.swap 0 2 * Equiv.swap 2 3
  | 9 => Equiv.swap 0 3 * Equiv.swap 3 2
  | 10 => Equiv.swap 1 2 * Equiv.swap 2 3
  | 11 => Equiv.swap 1 3 * Equiv.swap 3 2

/-- Table form of `penroseEvenPerm`. -/
theorem penroseEvenPerm_def : penroseEvenPerm =
    ![1,
      Equiv.swap 0 1 * Equiv.swap 2 3,
      Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 0 2 * Equiv.swap 2 1,
      Equiv.swap 0 1 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 3 1,
      Equiv.swap 0 2 * Equiv.swap 2 3,
      Equiv.swap 0 3 * Equiv.swap 3 2,
      Equiv.swap 1 2 * Equiv.swap 2 3,
      Equiv.swap 1 3 * Equiv.swap 3 2] := by
  ext k x
  fin_cases k <;> simp [penroseEvenPerm]

/-- Every permutation in `penroseEvenPerm` belongs to `alternatingGroup (Fin 4)`. -/
theorem penroseEvenPerm_mem_A4 (k : Fin 12) :
    penroseEvenPerm k ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  fin_cases k
  · simp [penroseEvenPerm]
  all_goals
    simp only [penroseEvenPerm, Equiv.Perm.sign_mul]
    rw [Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    norm_num

/-- The 12 permutations `penroseEvenPerm` are pairwise distinct. -/
theorem penroseEvenPerm_injective : Function.Injective penroseEvenPerm := by
  intro j k hjk
  have hval : ∀ x : Fin 4, penroseEvenPerm j x = penroseEvenPerm k x := fun x ↦
    DFunLike.congr_fun hjk x
  fin_cases j <;> fin_cases k
  all_goals first
    | rfl
    | exact absurd (hval 0) (by decide)
    | exact absurd (hval 1) (by decide)

/-- Every element of `alternatingGroup (Fin 4)` equals `penroseEvenPerm k` for some `k`. -/
theorem penroseEvenPerm_surjective (σ : alternatingGroup (Fin 4)) :
    ∃ k : Fin 12, penroseEvenPerm k = σ.1 := by
  let f : Fin 12 → alternatingGroup (Fin 4) := fun k ↦
    ⟨penroseEvenPerm k, penroseEvenPerm_mem_A4 k⟩
  have hfinj : Function.Injective f := fun j k hjk ↦
    penroseEvenPerm_injective (congrArg Subtype.val hjk)
  have hcard : Nat.card (Fin 12) = Nat.card (alternatingGroup (Fin 4)) := by
    rw [Nat.card_fin, alternatingGroup.card_of_card_eq_four (by simp)]
  obtain ⟨k, hk⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩).2 σ
  exact ⟨k, congrArg Subtype.val hk⟩

private def penroseXPair : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 1), (1, 0)), ((1, 1), (1, 0))]

private def penroseYPair : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((-1, 0), (1, 0)), ((-1, -1), (1, 0))]

private lemma ePair_penroseX_fst (j : Fin 4) : ePair (penroseXE j).1 = (penroseXPair j).1 := by
  fin_cases j <;> simp [penroseXE_def, penroseXPair, ePair_one, ePair_zero, ePair_neg,
    ePair_omega, ePair_omega_sq, eNeg]

private lemma ePair_penroseX_snd (j : Fin 4) : ePair (penroseXE j).2 = (penroseXPair j).2 := by
  fin_cases j <;> simp [penroseXE_def, penroseXPair, ePair_zero, ePair_one]

private lemma ePair_penroseY_fst (j : Fin 4) : ePair (penroseYE j).1 = (penroseYPair j).1 := by
  fin_cases j <;> simp [penroseYE_def, penroseYPair, ePair_one, ePair_zero, ePair_neg,
    ePair_omega_sq, eNeg]

private lemma ePair_penroseY_snd (j : Fin 4) : ePair (penroseYE j).2 = (penroseYPair j).2 := by
  fin_cases j <;> simp [penroseYE_def, penroseYPair, ePair_zero, ePair_one]

/-- Every homogeneous pair in `penroseXE` is nonzero. -/
theorem penroseXE_ne_zero (j : Fin 4) : (penroseXE j).1 ≠ 0 ∨ (penroseXE j).2 ≠ 0 := by
  fin_cases j <;> simp [penroseXE_def]

/-- Every homogeneous pair in `penroseYE` is nonzero. -/
theorem penroseYE_ne_zero (j : Fin 4) : (penroseYE j).1 ≠ 0 ∨ (penroseYE j).2 ≠ 0 := by
  fin_cases j <;> simp [penroseYE_def]

end EnumerationAndPairs

/-! ### 3. Explicit Matrix Tables for $G_X$ and $G_Y$ (`main.tex` L642–742) -/

section MatrixTablesXY

/-- The 12 explicit matrices over `EisensteinInt` generating
$\mathrm{Aut}_X(\mathbb{P}^1_{\mathbb{C}})$ (`main.tex` L642–667). -/
def penroseGXMatE : Fin 12 → Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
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
    Matrix.of ![![w, -w2], ![0, 1]]]

/-- Unapplied definitional equality for `penroseGXMatE`. -/
theorem penroseGXMatE_def : penroseGXMatE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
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
      Matrix.of ![![w, -w2], ![0, 1]]] := by rfl

private def penroseGXMatPair : Fin 12 → Fin 2 → Fin 2 → ℤ × ℤ :=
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
    ![![(0, 1), (1, 1)], ![(0, 0), (1, 0)]]]

private lemma ePair_penroseGXMatE (k : Fin 12) (i j : Fin 2) :
    ePair (penroseGXMatE k i j) = penroseGXMatPair k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [penroseGXMatE_def, penroseGXMatPair, ePair_zero, ePair_one, ePair_neg, ePair_omega,
      ePair_omega_sq, eNeg]

/-- Every matrix in `penroseGXMatE` has nonzero determinant in `EisensteinInt`. -/
theorem penroseGXMatE_det_ne_zero (k : Fin 12) : (penroseGXMatE k).det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_penroseGXMatE]
  exact (by decide : ∀ m : Fin 12, eDet2 (penroseGXMatPair m) ≠ (0, 0)) k

private lemma penroseGXMatPair_act : ∀ k : Fin 12, ∀ j : Fin 4,
    eProjEq (eMatApply (penroseGXMatPair k) (penroseXPair j))
      (penroseXPair (penroseEvenPerm k j)) = true := by decide

/-- Each matrix in `penroseGXMatE` permutes `penroseXE` according to `penroseEvenPerm`. -/
theorem penroseGXMatE_act (k : Fin 12) (j : Fin 4) :
    (penroseGXMatE k 0 0 * (penroseXE j).1 + penroseGXMatE k 0 1 * (penroseXE j).2) *
        (penroseXE (penroseEvenPerm k j)).2 =
      (penroseXE (penroseEvenPerm k j)).1 *
        (penroseGXMatE k 1 0 * (penroseXE j).1 + penroseGXMatE k 1 1 * (penroseXE j).2) := by
  refine ePair_injective ?_
  have h := penroseGXMatPair_act k j
  simp only [eProjEq, beq_iff_eq, eMatApply] at h
  simpa only [ePair_mul, ePair_add, ePair_penroseGXMatE, ePair_penroseX_fst,
    ePair_penroseX_snd] using h

/-- The obstruction matrix $\begin{pmatrix} 0 & t^2 \\ 1 & 0 \end{pmatrix}$ for $X$. -/
def penroseSwapXMatE : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  Matrix.of ![![0, QuadraticAlgebra.omega ^ 2], ![1, 0]]

/-- Unapplied definitional equality for `penroseSwapXMatE`. -/
theorem penroseSwapXMatE_def : penroseSwapXMatE =
    Matrix.of ![![0, QuadraticAlgebra.omega ^ 2], ![1, 0]] := by rfl

private def penroseSwapXPair : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![(0, 0), (-1, -1)], ![(1, 0), (0, 0)]]

private lemma ePair_penroseSwapX (i j : Fin 2) :
    ePair (penroseSwapXMatE i j) = penroseSwapXPair i j := by
  fin_cases i <;> fin_cases j <;>
    simp [penroseSwapXMatE_def, penroseSwapXPair, ePair_zero, ePair_one, ePair_omega_sq]

/-- `penroseSwapXMatE` has nonzero determinant. -/
theorem penroseSwapXMatE_det_ne_zero : penroseSwapXMatE.det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_penroseSwapX]; decide

/-- `penroseSwapXMatE` swaps `penroseXE 0 ↔ penroseXE 1` and fixes `penroseXE 2`. -/
theorem penroseSwapXMatE_act_012 :
    ((penroseSwapXMatE 0 0 * (penroseXE 0).1 + penroseSwapXMatE 0 1 * (penroseXE 0).2) *
        (penroseXE 1).2 =
      (penroseXE 1).1 *
        (penroseSwapXMatE 1 0 * (penroseXE 0).1 + penroseSwapXMatE 1 1 * (penroseXE 0).2)) ∧
    ((penroseSwapXMatE 0 0 * (penroseXE 1).1 + penroseSwapXMatE 0 1 * (penroseXE 1).2) *
        (penroseXE 0).2 =
      (penroseXE 0).1 *
        (penroseSwapXMatE 1 0 * (penroseXE 1).1 + penroseSwapXMatE 1 1 * (penroseXE 1).2)) ∧
    ((penroseSwapXMatE 0 0 * (penroseXE 2).1 + penroseSwapXMatE 0 1 * (penroseXE 2).2) *
        (penroseXE 2).2 =
      (penroseXE 2).1 *
        (penroseSwapXMatE 1 0 * (penroseXE 2).1 + penroseSwapXMatE 1 1 * (penroseXE 2).2)) := by
  refine ⟨ePair_injective ?_, ePair_injective ?_, ePair_injective ?_⟩ <;>
  · rw [ePair_mul, ePair_mul, ePair_add, ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul]
    simp only [ePair_penroseSwapX, ePair_penroseX_fst, ePair_penroseX_snd]
    decide

/-- `penroseSwapXMatE` maps `penroseXE 3` (`-t^2`) to `(-1, 1)` (`-1`). -/
theorem penroseSwapXMatE_act_3_neg1 :
    (penroseSwapXMatE 0 0 * (penroseXE 3).1 + penroseSwapXMatE 0 1 * (penroseXE 3).2) *
        (1 : EisensteinInt) =
      (-1 : EisensteinInt) *
        (penroseSwapXMatE 1 0 * (penroseXE 3).1 + penroseSwapXMatE 1 1 * (penroseXE 3).2) := by
  refine ePair_injective ?_
  rw [ePair_mul, ePair_mul, ePair_add, ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul]
  simp only [ePair_penroseSwapX, ePair_penroseX_fst, ePair_penroseX_snd, ePair_neg, ePair_one]
  decide

/-- `penroseSwapXMatE` does not send `penroseXE 3` to any point of `penroseXE`. -/
theorem penroseSwapXMatE_not_X (j : Fin 4) :
    (penroseSwapXMatE 0 0 * (penroseXE 3).1 + penroseSwapXMatE 0 1 * (penroseXE 3).2) *
        (penroseXE j).2 ≠
      (penroseXE j).1 *
        (penroseSwapXMatE 1 0 * (penroseXE 3).1 + penroseSwapXMatE 1 1 * (penroseXE 3).2) := by
  intro h
  have h' := congrArg ePair h
  rw [ePair_mul, ePair_mul, ePair_add, ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul,
    ePair_penroseX_fst, ePair_penroseX_snd, ePair_penroseX_fst, ePair_penroseX_snd] at h'
  simp only [ePair_penroseSwapX] at h'
  exact (by decide : ∀ m : Fin 4,
    eMul (eAdd (eMul (penroseSwapXPair 0 0) (penroseXPair 3).1)
      (eMul (penroseSwapXPair 0 1) (penroseXPair 3).2)) (penroseXPair m).2 ≠
    eMul (penroseXPair m).1 (eAdd (eMul (penroseSwapXPair 1 0) (penroseXPair 3).1)
      (eMul (penroseSwapXPair 1 1) (penroseXPair 3).2))) j h'

/-- `(-1, 1)` is projectively distinct from every point of `penroseXE`. -/
theorem penroseXE_ne_neg_one (j : Fin 4) :
    (penroseXE j).1 * (1 : EisensteinInt) ≠ (-1 : EisensteinInt) * (penroseXE j).2 := by
  intro h
  have h' := congrArg ePair h
  rw [ePair_mul, ePair_mul, ePair_penroseX_fst, ePair_penroseX_snd, ePair_neg, ePair_one] at h'
  exact (by decide : ∀ m : Fin 4,
    eMul (penroseXPair m).1 (1, 0) ≠ eMul (eNeg (1, 0)) (penroseXPair m).2) j h'

/-- The 12 explicit matrices over `EisensteinInt` generating
$\mathrm{Aut}_Y(\mathbb{P}^1_{\mathbb{C}})$ (`main.tex` L717–742). -/
def penroseGYMatE : Fin 12 → Matrix (Fin 2) (Fin 2) EisensteinInt :=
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
    Matrix.of ![![1, 1], ![0, w]]]

/-- Unapplied definitional equality for `penroseGYMatE`. -/
theorem penroseGYMatE_def : penroseGYMatE =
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
      Matrix.of ![![1, 1], ![0, w]]] := by rfl

private def penroseGYMatPair : Fin 12 → Fin 2 → Fin 2 → ℤ × ℤ :=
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
    ![![(1, 0), (1, 0)], ![(0, 0), (0, 1)]]]

private lemma ePair_penroseGYMatE (k : Fin 12) (i j : Fin 2) :
    ePair (penroseGYMatE k i j) = penroseGYMatPair k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [penroseGYMatE_def, penroseGYMatPair, ePair_zero, ePair_one, ePair_neg, ePair_omega,
      ePair_omega_sq, eNeg]

/-- Every matrix in `penroseGYMatE` has nonzero determinant in `EisensteinInt`. -/
theorem penroseGYMatE_det_ne_zero (k : Fin 12) : (penroseGYMatE k).det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_penroseGYMatE]
  exact (by decide : ∀ m : Fin 12, eDet2 (penroseGYMatPair m) ≠ (0, 0)) k

private lemma penroseGYMatPair_act : ∀ k : Fin 12, ∀ j : Fin 4,
    eProjEq (eMatApply (penroseGYMatPair k) (penroseYPair j))
      (penroseYPair (penroseEvenPerm k j)) = true := by decide

/-- Each matrix in `penroseGYMatE` permutes `penroseYE` according to `penroseEvenPerm`. -/
theorem penroseGYMatE_act (k : Fin 12) (j : Fin 4) :
    (penroseGYMatE k 0 0 * (penroseYE j).1 + penroseGYMatE k 0 1 * (penroseYE j).2) *
        (penroseYE (penroseEvenPerm k j)).2 =
      (penroseYE (penroseEvenPerm k j)).1 *
        (penroseGYMatE k 1 0 * (penroseYE j).1 + penroseGYMatE k 1 1 * (penroseYE j).2) := by
  refine ePair_injective ?_
  have h := penroseGYMatPair_act k j
  simp only [eProjEq, beq_iff_eq, eMatApply] at h
  simpa only [ePair_mul, ePair_add, ePair_penroseGYMatE, ePair_penroseY_fst,
    ePair_penroseY_snd] using h

/-- The obstruction matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ for $Y$. -/
def penroseSwapYMatE : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Unapplied definitional equality for `penroseSwapYMatE`. -/
theorem penroseSwapYMatE_def : penroseSwapYMatE = Matrix.of ![![0, 1], ![1, 0]] := by rfl

private def penroseSwapYPair : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![(0, 0), (1, 0)], ![(1, 0), (0, 0)]]

private lemma ePair_penroseSwapY (i j : Fin 2) :
    ePair (penroseSwapYMatE i j) = penroseSwapYPair i j := by
  fin_cases i <;> fin_cases j <;>
    simp [penroseSwapYMatE_def, penroseSwapYPair, ePair_zero, ePair_one]

/-- `penroseSwapYMatE` has nonzero determinant. -/
theorem penroseSwapYMatE_det_ne_zero : penroseSwapYMatE.det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_penroseSwapY]; decide

/-- `penroseSwapYMatE` swaps `penroseYE 0 ↔ penroseYE 1` and fixes `penroseYE 2`. -/
theorem penroseSwapYMatE_act_012 :
    ((penroseSwapYMatE 0 0 * (penroseYE 0).1 + penroseSwapYMatE 0 1 * (penroseYE 0).2) *
        (penroseYE 1).2 =
      (penroseYE 1).1 *
        (penroseSwapYMatE 1 0 * (penroseYE 0).1 + penroseSwapYMatE 1 1 * (penroseYE 0).2)) ∧
    ((penroseSwapYMatE 0 0 * (penroseYE 1).1 + penroseSwapYMatE 0 1 * (penroseYE 1).2) *
        (penroseYE 0).2 =
      (penroseYE 0).1 *
        (penroseSwapYMatE 1 0 * (penroseYE 1).1 + penroseSwapYMatE 1 1 * (penroseYE 1).2)) ∧
    ((penroseSwapYMatE 0 0 * (penroseYE 2).1 + penroseSwapYMatE 0 1 * (penroseYE 2).2) *
        (penroseYE 2).2 =
      (penroseYE 2).1 *
        (penroseSwapYMatE 1 0 * (penroseYE 2).1 + penroseSwapYMatE 1 1 * (penroseYE 2).2)) := by
  refine ⟨ePair_injective ?_, ePair_injective ?_, ePair_injective ?_⟩ <;>
  · rw [ePair_mul, ePair_mul, ePair_add, ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul]
    simp only [ePair_penroseSwapY, ePair_penroseY_fst, ePair_penroseY_snd]
    decide

/-- `penroseSwapYMatE` maps `penroseYE 3` (`t^2`) to `(t, 1)` (`t`). -/
theorem penroseSwapYMatE_act_3_omega :
    (penroseSwapYMatE 0 0 * (penroseYE 3).1 + penroseSwapYMatE 0 1 * (penroseYE 3).2) *
        (1 : EisensteinInt) =
      (QuadraticAlgebra.omega : EisensteinInt) *
        (penroseSwapYMatE 1 0 * (penroseYE 3).1 + penroseSwapYMatE 1 1 * (penroseYE 3).2) := by
  refine ePair_injective ?_
  rw [ePair_mul, ePair_mul, ePair_add, ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul]
  simp only [ePair_penroseSwapY, ePair_penroseY_fst, ePair_penroseY_snd, ePair_omega, ePair_one]
  decide

/-- `penroseSwapYMatE` does not send `penroseYE 3` to any point of `penroseYE`. -/
theorem penroseSwapYMatE_not_Y (j : Fin 4) :
    (penroseSwapYMatE 0 0 * (penroseYE 3).1 + penroseSwapYMatE 0 1 * (penroseYE 3).2) *
        (penroseYE j).2 ≠
      (penroseYE j).1 *
        (penroseSwapYMatE 1 0 * (penroseYE 3).1 + penroseSwapYMatE 1 1 * (penroseYE 3).2) := by
  intro h
  have h' := congrArg ePair h
  rw [ePair_mul, ePair_mul, ePair_add, ePair_add, ePair_mul, ePair_mul, ePair_mul, ePair_mul,
    ePair_penroseY_fst, ePair_penroseY_snd, ePair_penroseY_fst, ePair_penroseY_snd] at h'
  simp only [ePair_penroseSwapY] at h'
  exact (by decide : ∀ m : Fin 4,
    eMul (eAdd (eMul (penroseSwapYPair 0 0) (penroseYPair 3).1)
      (eMul (penroseSwapYPair 0 1) (penroseYPair 3).2)) (penroseYPair m).2 ≠
    eMul (penroseYPair m).1 (eAdd (eMul (penroseSwapYPair 1 0) (penroseYPair 3).1)
      (eMul (penroseSwapYPair 1 1) (penroseYPair 3).2))) j h'

/-- `(t, 1)` is projectively distinct from every point of `penroseYE`. -/
theorem penroseYE_ne_omega (j : Fin 4) :
    (penroseYE j).1 * (1 : EisensteinInt) ≠ QuadraticAlgebra.omega * (penroseYE j).2 := by
  intro h
  have h' := congrArg ePair h
  rw [ePair_mul, ePair_mul, ePair_penroseY_fst, ePair_penroseY_snd, ePair_omega, ePair_one] at h'
  exact (by decide : ∀ m : Fin 4,
    eMul (penroseYPair m).1 (1, 0) ≠ eMul (0, 1) (penroseYPair m).2) j h'

end MatrixTablesXY

/-! ### 4. Half-Penrose Signatures and Explicit Loop Generators (`main.tex` L760–824) -/

section HalfPenroseSignatures

/-- Index embedding `Fin 5 → Fin 10` (`i ↦ 2 * i`) selecting $\{L_0, L_2, L_4, L_6, L_8\}$. -/
def halfPenroseIdx (i : Fin 5) : Fin 10 := ⟨2 * i.1, by omega⟩

/-- Definitional unfolding of `halfPenroseIdx`. -/
theorem halfPenroseIdx_def (i : Fin 5) : halfPenroseIdx i = ⟨2 * i.1, by omega⟩ := by rfl

/-- `halfPenroseIdx` is injective. -/
theorem halfPenroseIdx_injective : Function.Injective halfPenroseIdx := by
  intro a b hab
  exact Fin.ext (by have h := congrArg Fin.val hab; dsimp [halfPenroseIdx] at h; omega)

/-- $2 \times 2$ signature matrix over `EisensteinInt` for projection $\pi(L_a, L_b, L_c)$. -/
def penroseSigMatE (a b c : Fin 10) : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  projSignatureMatrix (penroseMatE a 0) (penroseMatE a 1) (penroseMatE b 0) (penroseMatE b 1)
    (penroseMatE c 0) (penroseMatE c 1)

/-- Definitional unfolding of `penroseSigMatE`. -/
theorem penroseSigMatE_def (a b c : Fin 10) : penroseSigMatE a b c =
    projSignatureMatrix (penroseMatE a 0) (penroseMatE a 1) (penroseMatE b 0) (penroseMatE b 1)
      (penroseMatE c 0) (penroseMatE c 1) := by rfl

private def penroseHalfMatPair : Fin 5 → Fin 2 → Fin 4 → ℤ × ℤ :=
  ![![![(1, 0), (0, 0), (1, 1), (1, 1)], ![(1, 0), (0, 0), (0, -1), (0, -1)]],
    ![![(1, 0), (0, 0), (1, 1), (0, -1)], ![(0, 0), (1, 0), (0, -1), (-1, -1)]],
    ![![(0, 0), (1, 0), (0, -1), (1, 0)], ![(1, 0), (0, 0), (-1, 0), (0, -1)]],
    ![![(1, 0), (0, 0), (-1, 0), (1, 1)], ![(0, 0), (1, 0), (1, 1), (1, 0)]],
    ![![(1, 0), (1, 0), (0, 1), (0, 0)], ![(1, 0), (1, 0), (-1, -1), (0, 0)]]]

private lemma ePair_penroseHalfMatE (i : Fin 5) (r : Fin 2) (k : Fin 4) :
    ePair (penroseMatE (halfPenroseIdx i) r k) = penroseHalfMatPair i r k := by
  fin_cases i <;> fin_cases r <;> fin_cases k <;>
    simp [halfPenroseIdx_def, penroseMatE_def, penroseHalfMatPair, ePair_zero, ePair_one,
      ePair_neg, ePair_omega, ePair_omega_sq, eNeg]

private def halfSigPair (a b c : Fin 5) : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![eNeg (eDet4 (penroseHalfMatPair a 0) (penroseHalfMatPair b 0)
        (penroseHalfMatPair b 1) (penroseHalfMatPair c 1)),
      eNeg (eDet4 (penroseHalfMatPair a 1) (penroseHalfMatPair b 0)
        (penroseHalfMatPair b 1) (penroseHalfMatPair c 1))],
    ![eDet4 (penroseHalfMatPair a 0) (penroseHalfMatPair b 0)
        (penroseHalfMatPair b 1) (penroseHalfMatPair c 0),
      eDet4 (penroseHalfMatPair a 1) (penroseHalfMatPair b 0)
        (penroseHalfMatPair b 1) (penroseHalfMatPair c 0)]]

private lemma ePair_penroseSigMatE (a b c : Fin 5) (i j : Fin 2) :
    ePair (penroseSigMatE (halfPenroseIdx a) (halfPenroseIdx b) (halfPenroseIdx c) i j) =
      halfSigPair a b c i j := by
  fin_cases i <;> fin_cases j <;>
    simp [penroseSigMatE_def, projSignatureMatrix_def, halfSigPair, ePair_neg, ePair_det4,
      ePair_penroseHalfMatE]

private def halfPtsPair (i : Fin 5) : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  if i = 4 then penroseYPair else penroseXPair

private lemma ePair_halfPtsE_fst (i : Fin 5) (j : Fin 4) :
    ePair ((if i = 4 then penroseYE else penroseXE) j).1 = (halfPtsPair i j).1 := by
  by_cases hi : i = 4
  · simp only [hi, ↓reduceIte, halfPtsPair]; exact ePair_penroseY_fst j
  · simp only [hi, ↓reduceIte, halfPtsPair]; exact ePair_penroseX_fst j

private lemma ePair_halfPtsE_snd (i : Fin 5) (j : Fin 4) :
    ePair ((if i = 4 then penroseYE else penroseXE) j).2 = (halfPtsPair i j).2 := by
  by_cases hi : i = 4
  · simp only [hi, ↓reduceIte, halfPtsPair]; exact ePair_penroseY_snd j
  · simp only [hi, ↓reduceIte, halfPtsPair]; exact ePair_penroseX_snd j

private def checkHalfTriple (a b c : Fin 5) : Bool :=
  (List.finRange 4).all fun j ↦
    (List.finRange 4).any fun k ↦
      eProjEq (eMatApply (halfSigPair a b c) (halfPtsPair a j)) (halfPtsPair c k)

private def checkHalfRow (a : Fin 5) : Bool :=
  (List.finRange 5).all fun b ↦
    (List.finRange 5).all fun c ↦
      if a != b && b != c && a < c then checkHalfTriple a b c else true

private lemma checkHalfRow_0 : checkHalfRow 0 = true := by decide
private lemma checkHalfRow_1 : checkHalfRow 1 = true := by decide
private lemma checkHalfRow_2 : checkHalfRow 2 = true := by decide
private lemma checkHalfRow_3 : checkHalfRow 3 = true := by decide
private lemma checkHalfRow_4 : checkHalfRow 4 = true := by decide

/-- For every ordered triple `a < c` with `a ≠ b, b ≠ c` in the half-Penrose spread, the
$2 \times 2$ signature matrix sends each Penrose parameter point of $L_{2a}$ into that of
$L_{2c}$. -/
theorem halfPenrose_sig_invariant_lt_E {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a < c) (j : Fin 4) :
    let ptsa := if a = 4 then penroseYE else penroseXE
    let ptsc := if c = 4 then penroseYE else penroseXE
    let M := penroseSigMatE (halfPenroseIdx a) (halfPenroseIdx b) (halfPenroseIdx c)
    ∃ k : Fin 4,
      (M 0 0 * (ptsa j).1 + M 0 1 * (ptsa j).2) * (ptsc k).2 =
        (ptsc k).1 * (M 1 0 * (ptsa j).1 + M 1 1 * (ptsa j).2) := by
  dsimp only
  have hrow : checkHalfRow a = true := by
    fin_cases a; exacts [checkHalfRow_0, checkHalfRow_1, checkHalfRow_2, checkHalfRow_3,
      checkHalfRow_4]
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hrow b (List.mem_finRange b))
    c (List.mem_finRange c)
  simp only [show (a != b && b != c && decide (a < c)) = true by simp [hab, hbc, hac],
    ↓reduceIte, checkHalfTriple] at hchk
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hchk j (List.mem_finRange j))
  refine ⟨k, ePair_injective ?_⟩
  simp only [eProjEq, beq_iff_eq, eMatApply] at hk
  simpa only [ePair_mul, ePair_add, ePair_penroseSigMatE, ePair_halfPtsE_fst,
    ePair_halfPtsE_snd] using hk

/-- Explicit order-3 generator matrix $\begin{pmatrix} t & 1 \\ 0 & t^2 \end{pmatrix}$ over
`EisensteinInt` (`main.tex` L817–820). -/
def halfGen3MatE : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  Matrix.of ![![QuadraticAlgebra.omega, 1], ![0, QuadraticAlgebra.omega ^ 2]]

/-- Unapplied definitional equality for `halfGen3MatE`. -/
theorem halfGen3MatE_def : halfGen3MatE =
    Matrix.of ![![QuadraticAlgebra.omega, 1], ![0, QuadraticAlgebra.omega ^ 2]] := by rfl

/-- Explicit order-2 generator matrix $\begin{pmatrix} -1 & t \\ t & 1 \end{pmatrix}$ over
`EisensteinInt` (`main.tex` L820–822). -/
def halfGen2MatE : Matrix (Fin 2) (Fin 2) EisensteinInt :=
  Matrix.of ![![-1, QuadraticAlgebra.omega], ![QuadraticAlgebra.omega, 1]]

/-- Unapplied definitional equality for `halfGen2MatE`. -/
theorem halfGen2MatE_def : halfGen2MatE =
    Matrix.of ![![-1, QuadraticAlgebra.omega], ![QuadraticAlgebra.omega, 1]] := by rfl

private def halfGen3Pair : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![(0, 1), (1, 0)], ![(0, 0), (-1, -1)]]

private def halfGen2Pair : Fin 2 → Fin 2 → ℤ × ℤ :=
  ![![(-1, 0), (0, 1)], ![(0, 1), (1, 0)]]

private lemma ePair_halfGen3MatE (i j : Fin 2) :
    ePair (halfGen3MatE i j) = halfGen3Pair i j := by
  fin_cases i <;> fin_cases j <;>
    simp [halfGen3MatE_def, halfGen3Pair, ePair_zero, ePair_one, ePair_omega, ePair_omega_sq]

private lemma ePair_halfGen2MatE (i j : Fin 2) :
    ePair (halfGen2MatE i j) = halfGen2Pair i j := by
  fin_cases i <;> fin_cases j <;>
    simp [halfGen2MatE_def, halfGen2Pair, ePair_neg, ePair_one, ePair_omega, eNeg]

/-- `halfGen3MatE` has nonzero determinant. -/
theorem halfGen3MatE_det_ne_zero : halfGen3MatE.det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_halfGen3MatE]; decide

/-- `halfGen2MatE` has nonzero determinant. -/
theorem halfGen2MatE_det_ne_zero : halfGen2MatE.det ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det_fin_two]
  simp only [ePair_halfGen2MatE]; decide

/-- Matrix identity for the order-3 signature composition over `EisensteinInt`. -/
theorem halfPenrose_gen3_mat_eq :
    penroseSigMatE 4 6 0 * penroseSigMatE 0 2 4 = (-9 : EisensteinInt) • halfGen3MatE := by
  refine Matrix.ext fun i j ↦ ePair_injective ?_
  change ePair ((penroseSigMatE (halfPenroseIdx 2) (halfPenroseIdx 3) (halfPenroseIdx 0) *
    penroseSigMatE (halfPenroseIdx 0) (halfPenroseIdx 1) (halfPenroseIdx 2)) i j) =
    ePair ((-9 : EisensteinInt) * halfGen3MatE i j)
  rw [ePair_mat_mul (ePair_penroseSigMatE 2 3 0) (ePair_penroseSigMatE 0 1 2),
    ePair_mul, ePair_halfGen3MatE]
  have h9 : ePair (-9 : EisensteinInt) = (-9, 0) := by
    ext <;> simp [ePair, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  rw [h9]
  fin_cases i <;> fin_cases j <;> decide

/-- Matrix identity for the order-2 signature composition over `EisensteinInt`. -/
theorem halfPenrose_gen2_mat_eq :
    penroseSigMatE 4 6 0 * penroseSigMatE 0 2 4 * penroseSigMatE 4 8 0 * penroseSigMatE 0 2 4 =
      (81 : EisensteinInt) • halfGen2MatE := by
  refine Matrix.ext fun i j ↦ ePair_injective ?_
  change ePair (((penroseSigMatE (halfPenroseIdx 2) (halfPenroseIdx 3) (halfPenroseIdx 0) *
    penroseSigMatE (halfPenroseIdx 0) (halfPenroseIdx 1) (halfPenroseIdx 2)) *
    penroseSigMatE (halfPenroseIdx 2) (halfPenroseIdx 4) (halfPenroseIdx 0) *
    penroseSigMatE (halfPenroseIdx 0) (halfPenroseIdx 1) (halfPenroseIdx 2)) i j) =
    ePair ((81 : EisensteinInt) * halfGen2MatE i j)
  rw [ePair_mat_mul (ePair_mat_mul (ePair_mat_mul
      (ePair_penroseSigMatE 2 3 0) (ePair_penroseSigMatE 0 1 2))
      (ePair_penroseSigMatE 2 4 0)) (ePair_penroseSigMatE 0 1 2),
    ePair_mul, ePair_halfGen2MatE]
  have h81 : ePair (81 : EisensteinInt) = (81, 0) := by
    ext <;> simp [ePair, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  rw [h81]
  fin_cases i <;> fin_cases j <;> decide

/-- `halfGen3MatE ^ 3 = 1` in $M_2(\mathbb{Z}[t])$. -/
theorem halfGen3MatE_pow_three : halfGen3MatE ^ 3 = 1 := by
  refine Matrix.ext fun i j ↦ ePair_injective ?_
  rw [pow_three, ePair_mat_mul ePair_halfGen3MatE
    (ePair_mat_mul ePair_halfGen3MatE ePair_halfGen3MatE)]
  fin_cases i <;> fin_cases j <;> decide

/-- `halfGen2MatE ^ 2 = (-t) • 1` in $M_2(\mathbb{Z}[t])$. -/
theorem halfGen2MatE_sq :
    halfGen2MatE ^ 2 = (-(QuadraticAlgebra.omega : EisensteinInt)) •
      (1 : Matrix (Fin 2) (Fin 2) EisensteinInt) := by
  refine Matrix.ext fun i j ↦ ePair_injective ?_
  rw [pow_two, ePair_mat_mul ePair_halfGen2MatE ePair_halfGen2MatE,
    Matrix.smul_apply, smul_eq_mul, ePair_mul, ePair_neg, ePair_omega]
  fin_cases i <;> fin_cases j <;> decide

/-- `halfPenroseIdx 0 = 0`. -/
theorem halfPenroseIdx_zero : halfPenroseIdx 0 = 0 := by rw [halfPenroseIdx_def]; decide

/-- Every `penroseLine t ht (halfPenroseIdx i)` belongs to `halfPenroseLineSet t ht`. -/
theorem penroseLine_halfIdx_mem (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 5) :
    penroseLine t ht (halfPenroseIdx i) ∈ halfPenroseLineSet t ht := by
  rw [mem_halfPenroseLineSet_iff]
  fin_cases i <;> simp [halfPenroseIdx_def]

/-- Every line in `halfPenroseLineSet t ht` has the form `penroseLine t ht (halfPenroseIdx i)`. -/
theorem mem_halfPenroseLineSet_exists {t : ℂ} {ht : t ^ 2 + t + 1 = 0} {L : ProjLine ℂ}
    (hL : L ∈ halfPenroseLineSet t ht) : ∃ i : Fin 5, penroseLine t ht (halfPenroseIdx i) = L := by
  rcases (mem_halfPenroseLineSet_iff t ht L).mp hL with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by simp [halfPenroseIdx_def]⟩, ⟨1, by simp [halfPenroseIdx_def]⟩,
    ⟨2, by simp [halfPenroseIdx_def]⟩, ⟨3, by simp [halfPenroseIdx_def]⟩,
    ⟨4, by simp [halfPenroseIdx_def]⟩]

/-- The complex signature matrix of `penroseParamLine` equals the mapped `penroseSigMatE`. -/
theorem penroseParamLine_signatureMatrix (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (a b c : Fin 10) :
    (penroseParamLine t ht a).signatureMatrix (penroseParamLine t ht b)
        (penroseParamLine t ht c) =
      (penroseSigMatE a b c).map (eisensteinToComplex t ht) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ParamLine.signatureMatrix_def, projSignatureMatrix_def, penroseSigMatE_def,
      penroseParamLine_p₀, penroseParamLine_p₁, penroseVecC_def, det4_map]

/-- Every homogeneous pair of the $i$-th half-Penrose line ($X$ for $i < 4$, $Y$ for $i = 4$) is
nonzero. -/
theorem halfPtsE_ne_zero (i : Fin 5) (j : Fin 4) :
    ((if i = 4 then penroseYE else penroseXE) j).1 ≠ 0 ∨
      ((if i = 4 then penroseYE else penroseXE) j).2 ≠ 0 := by
  by_cases hi : i = 4 <;> simp only [hi, ↓reduceIte] <;>
    [exact penroseYE_ne_zero j; exact penroseXE_ne_zero j]

/-- Parameter points on the $i$-th half-Penrose line belong to `penroseXSet` ($i < 4$) or
`penroseYSet` ($i = 4$). -/
theorem halfPts_mem_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 5) (z : OnePoint ℂ) :
    z ∈ (if (halfPenroseIdx i).1 < 8 then penroseXSet t ht else penroseYSet t ht) ↔
      ∃ j : Fin 4,
        ptOfVec (eisensteinToComplex t ht)
          ((if i = 4 then penroseYE else penroseXE) j).1
          ((if i = 4 then penroseYE else penroseXE) j).2 = z := by
  by_cases hi : i = 4
  · subst hi
    have hlt : ¬(halfPenroseIdx 4).1 < 8 := by rw [halfPenroseIdx_def]; decide
    simp only [hlt, ↓reduceIte, mem_penroseYSet_iff, penroseYPt_apply]
  · have hlt : (halfPenroseIdx i).1 < 8 := by
      rw [halfPenroseIdx_def]; fin_cases i <;> first | exact absurd rfl hi | decide
    simp only [hlt, hi, ↓reduceIte, mem_penroseXSet_iff, penroseXPt_apply]

/-- `projLineEmbed L p` equals `Projectivization.map L.coe.submodule.subtype ... p`. -/
theorem projLineEmbed_eq_map {K : Type*} [Field K] (L : ProjLine K) (p : ℙ K L.coe.submodule) :
    projLineEmbed L p =
      Projectivization.map L.coe.submodule.subtype (Submodule.subtype_injective _) p := by
  induction p using Projectivization.ind with | h v hv =>
  rw [projLineEmbed_mk, Projectivization.map_mk]; rfl

/-- On a half-Penrose line $L_{2i}$, membership in $\mathcal{P}^*$ agrees with membership in
$\mathcal{P}$. -/
theorem mem_halfPenrose20Set_of_mem_line {t : ℂ} {ht : t ^ 2 + t + 1 = 0} {i : Fin 5}
    (p : ℙ ℂ (penroseLine t ht (halfPenroseIdx i)).coe.submodule) :
    projLineEmbed _ p ∈ halfPenrose20Set t ht ↔ projLineEmbed _ p ∈ penrose40Set t ht := by
  rw [mem_halfPenrose20Set_iff]
  refine ⟨fun ⟨_, hj⟩ ↦ hj.2, fun h40 ↦ ⟨i, ?_, h40⟩⟩
  rw [← halfPenroseIdx_def i]; exact projLineEmbed_mem _ p

/-- Intersection of `halfPenrose20Set t ht` with the half-Penrose line $L_{2i}$ in parameter
coordinates. -/
theorem halfPenroseLine_inter_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 5) (z : OnePoint ℂ) :
    projLineEmbed _ ((penroseParamLine t ht (halfPenroseIdx i)).paramEquiv z) ∈
        halfPenrose20Set t ht ↔
      z ∈ (if (halfPenroseIdx i).1 < 8 then penroseXSet t ht else penroseYSet t ht) := by
  rw [mem_halfPenrose20Set_of_mem_line]
  by_cases hi : (halfPenroseIdx i).1 < 8 <;> simp only [hi, ↓reduceIte]
  · rw [penroseLine_inter_penrose40_lt t ht (halfPenroseIdx i) hi]
    exact ⟨fun ⟨_, hw, heq⟩ ↦ (penroseParamLine t ht _).paramEquiv.injective heq ▸ hw,
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  · rw [penroseLine_inter_penrose40_ge t ht (halfPenroseIdx i) (Nat.not_lt.mp hi)]
    exact ⟨fun ⟨_, hw, heq⟩ ↦ (penroseParamLine t ht _).paramEquiv.injective heq ▸ hw,
      fun hz ↦ ⟨z, hz, rfl⟩⟩

end HalfPenroseSignatures

end Papers.arxiv_2511_05454
