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

public import Papers.arxiv_2511_05454.GroupoidBackground
public import Papers.arxiv_2511_05454.ProjectiveStabilizer

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card

/-!
# The Penrose Configuration and Half-Penrose Spread

Definitions and incidence properties for Section 4.1 of Kettinger (arXiv:2511.05454) under
standard Lean axioms: the 40-point Penrose configuration $\mathcal{P}$ (`penrose40Set`), the
10 mutually skew spread lines $L_0, \dots, L_9$ (`penroseLine`), the half-Penrose spread
$\mathcal{E} = \{L_0, L_2, L_4, L_6, L_8\}$ (`halfPenroseLineSet`), the parameter sets
`penroseXSet` and `penroseYSet` on $\mathbb{P}^1_{\mathbb{C}}$, and the 20-point half-Penrose
configuration $\mathcal{P}^*$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint

/-! ### Computable `EisensteinInt` Arithmetic Helpers -/

section EisensteinHelpers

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

/-- Existence of a primitive cube root of unity $t \in \mathbb{C}$ satisfying $t^2 + t + 1 = 0$,
witnessed by $-\frac{1}{2} + \frac{\sqrt{3}}{2} i$. -/
theorem exists_penrose_root : ∃ t : ℂ, t ^ 2 + t + 1 = 0 := by
  refine ⟨⟨-(1 / 2), Real.sqrt 3 / 2⟩, Complex.ext ?_ ?_⟩
  · have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [hsq]
  · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

end EisensteinHelpers

/-! ### The Ten Spread Lines $L_0, \dots, L_9$ -/

section SpreadLines

/-- The $10 \times 2 \times 4$ matrix data over `EisensteinInt` defining the ten spread lines
$L_0, \dots, L_9$. -/
def penroseMatE : Fin 10 → Fin 2 → Fin 4 → EisensteinInt :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
  ![![![1, 0, -w2, -w2], ![1, 0, -w, -w]], ![![0, 1, -w2, w2], ![0, 1, -w, w]],
    ![![1, 0, -w2, -w], ![0, 1, -w, w2]], ![![0, 1, -w2, w], ![1, 0, -w, -w2]],
    ![![0, 1, -w, 1], ![1, 0, -1, -w]], ![![1, 0, -w, -1], ![0, 1, -1, w]],
    ![![1, 0, -1, -w2], ![0, 1, -w2, 1]], ![![0, 1, -1, w2], ![1, 0, -w2, -1]],
    ![![1, 1, w, 0], ![1, 1, w2, 0]], ![![1, -1, 0, w], ![1, -1, 0, w2]]]

/-- Unapplied definitional equality for `penroseMatE`. -/
theorem penroseMatE_def : penroseMatE =
    let w : EisensteinInt := QuadraticAlgebra.omega
    let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
    ![![![1, 0, -w2, -w2], ![1, 0, -w, -w]], ![![0, 1, -w2, w2], ![0, 1, -w, w]],
      ![![1, 0, -w2, -w], ![0, 1, -w, w2]], ![![0, 1, -w2, w], ![1, 0, -w, -w2]],
      ![![0, 1, -w, 1], ![1, 0, -1, -w]], ![![1, 0, -w, -1], ![0, 1, -1, w]],
      ![![1, 0, -1, -w2], ![0, 1, -w2, 1]], ![![0, 1, -1, w2], ![1, 0, -w2, -1]],
      ![![1, 1, w, 0], ![1, 1, w2, 0]], ![![1, -1, 0, w], ![1, -1, 0, w2]]] := by rfl

private def penroseMatPair : Fin 10 → Fin 2 → Fin 4 → ℤ × ℤ :=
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

private lemma ePair_penroseMatE (i : Fin 10) (r : Fin 2) (k : Fin 4) :
    ePair (penroseMatE i r k) = penroseMatPair i r k := by
  fin_cases i <;> fin_cases r <;> fin_cases k <;>
    simp [penroseMatE, penroseMatPair, ePair_zero, ePair_one, ePair_neg, ePair_omega,
      ePair_omega_sq, eNeg]

private lemma penroseMatPair_det4_ne_zero :
    ∀ i j : Fin 10, i ≠ j →
      eDet4 (penroseMatPair i 0) (penroseMatPair i 1)
        (penroseMatPair j 0) (penroseMatPair j 1) ≠ (0, 0) := by decide

/-- The $4 \times 4$ determinant of any two distinct lines among $L_0, \dots, L_9$ is nonzero over
`EisensteinInt`. -/
theorem penroseMatE_det4_ne_zero (i j : Fin 10) (hij : i ≠ j) :
    det4 (penroseMatE i 0) (penroseMatE i 1) (penroseMatE j 0) (penroseMatE j 1) ≠ 0 := by
  rw [ne_eq, ePair_eq_zero_iff, ePair_det4]
  simp only [ePair_penroseMatE]
  exact penroseMatPair_det4_ne_zero i j hij

/-- Embed a vector `Fin 4 → EisensteinInt` into `Fin 4 → ℂ` via `eisensteinToComplex t ht`. -/
noncomputable def penroseVecC (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (v : Fin 4 → EisensteinInt) : Fin 4 → ℂ :=
  eisensteinToComplex t ht ∘ v

/-- Unapplied definitional equality for `penroseVecC`. -/
theorem penroseVecC_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (v : Fin 4 → EisensteinInt) :
    penroseVecC t ht v = eisensteinToComplex t ht ∘ v := by rfl

/-- Evaluating `penroseVecC` at coordinate `k : Fin 4`. -/
@[simp]
theorem penroseVecC_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (v : Fin 4 → EisensteinInt)
    (k : Fin 4) :
    penroseVecC t ht v k = eisensteinToComplex t ht (v k) := by rfl

private lemma det4_penroseVecC_ne_zero_of_ne_zero (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {a b c d : Fin 4 → EisensteinInt} (h : det4 a b c d ≠ 0) :
    det4 (penroseVecC t ht a) (penroseVecC t ht b)
      (penroseVecC t ht c) (penroseVecC t ht d) ≠ 0 := by
  rw [penroseVecC_def, penroseVecC_def, penroseVecC_def, penroseVecC_def,
    ← det4_map (eisensteinToComplex t ht)]
  intro h0
  exact h (eisensteinToComplex_injective t ht (h0.trans (map_zero _).symm))

private lemma linearIndependent_pair_of_det4_ne_zero {a b c d : Fin 4 → ℂ}
    (h : det4 a b c d ≠ 0) : LinearIndependent ℂ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hz : ∀ j : Fin 4, g 0 * a j + g 1 * b j = 0 := fun j ↦ by
    simpa [Fin.sum_univ_two] using congrFun hg j
  have hsum0 : g 0 • a + g 1 • b = 0 := funext hz
  have hg0 : g 0 * det4 a b c d = 0 := by
    calc g 0 * det4 a b c d = det4 (g 0 • a + g 1 • b) b c d := by
          simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = det4 0 b c d := by rw [hsum0]
      _ = 0 := by simp [det4_eq]
  have hg1 : g 1 * det4 a b c d = 0 := by
    calc g 1 * det4 a b c d = det4 a (g 0 • a + g 1 • b) c d := by
          simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = det4 a 0 c d := by rw [hsum0]
      _ = 0 := by simp [det4_eq]
  fin_cases k
  · exact (mul_eq_zero.mp hg0).resolve_right h
  · exact (mul_eq_zero.mp hg1).resolve_right h

/-- The $i$-th parametrized Penrose spread line $L_i$ over $\mathbb{C}$ ($i : \mathrm{Fin}\ 10$). -/
noncomputable def penroseParamLine (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) :
    ParamLine ℂ where
  p₀ := penroseVecC t ht (penroseMatE i 0)
  p₁ := penroseVecC t ht (penroseMatE i 1)
  linIndep := by
    let j : Fin 10 := ⟨(i.1 + 1) % 10, Nat.mod_lt _ (by decide)⟩
    have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
    exact linearIndependent_pair_of_det4_ne_zero
      (det4_penroseVecC_ne_zero_of_ne_zero t ht (penroseMatE_det4_ne_zero i j hij))

/-- First spanning vector of `penroseParamLine t ht i`. -/
@[simp]
theorem penroseParamLine_p₀ (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) :
    (penroseParamLine t ht i).p₀ = penroseVecC t ht (penroseMatE i 0) := by rfl

/-- Second spanning vector of `penroseParamLine t ht i`. -/
@[simp]
theorem penroseParamLine_p₁ (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) :
    (penroseParamLine t ht i).p₁ = penroseVecC t ht (penroseMatE i 1) := by rfl

/-- The $i$-th Penrose spread line $L_i$ in $\mathbb{P}^3_{\mathbb{C}}$. -/
noncomputable abbrev penroseLine (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) : ProjLine ℂ :=
  (penroseParamLine t ht i).line

/-- Unapplied definitional equality for `penroseLine`. -/
theorem penroseLine_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) :
    penroseLine t ht i = (penroseParamLine t ht i).line := by rfl

/-- The ten Penrose spread lines $L_0, \dots, L_9$ are pairwise skew. -/
theorem penroseLines_pairwise_skew (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    ∀ i j : Fin 10, i ≠ j → AreSkew (penroseLine t ht i) (penroseLine t ht j) := by
  intro i j hij
  rw [penroseLine_def, penroseLine_def, areSkew_span_iff_det4_ne_zero
    (penroseParamLine t ht i).line_submodule.symm
    (penroseParamLine t ht j).line_submodule.symm,
    penroseParamLine_p₀, penroseParamLine_p₁, penroseParamLine_p₀, penroseParamLine_p₁]
  exact det4_penroseVecC_ne_zero_of_ne_zero t ht (penroseMatE_det4_ne_zero i j hij)

/-- The indexing `penroseLine t ht : Fin 10 → ProjLine ℂ` is injective. -/
theorem penroseLines_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseLine t ht) := fun i j hij ↦ by
  by_contra hne
  exact (penroseLines_pairwise_skew t ht i j hne).ne hij

/-- The set $\mathcal{L} = \{L_0, \dots, L_9\}$ of all ten Penrose spread lines. -/
noncomputable def penroseLineSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (ProjLine ℂ) :=
  Set.range (penroseLine t ht)

/-- Membership in `penroseLineSet t ht`. -/
@[simp]
theorem mem_penroseLineSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (L : ProjLine ℂ) :
    L ∈ penroseLineSet t ht ↔ ∃ i : Fin 10, penroseLine t ht i = L := Iff.rfl

/-- The half-Penrose spread $\mathcal{E} = \{L_0, L_2, L_4, L_6, L_8\}$. -/
noncomputable def halfPenroseLineSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (ProjLine ℂ) :=
  {penroseLine t ht 0, penroseLine t ht 2, penroseLine t ht 4,
    penroseLine t ht 6, penroseLine t ht 8}

/-- Membership in `halfPenroseLineSet t ht`. -/
@[simp]
theorem mem_halfPenroseLineSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (L : ProjLine ℂ) :
    L ∈ halfPenroseLineSet t ht ↔
      L = penroseLine t ht 0 ∨ L = penroseLine t ht 2 ∨ L = penroseLine t ht 4 ∨
        L = penroseLine t ht 6 ∨ L = penroseLine t ht 8 := Iff.rfl

/-- Every line in the half-Penrose spread belongs to `penroseLineSet t ht`. -/
theorem halfPenroseLineSet_subset_penroseLineSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    halfPenroseLineSet t ht ⊆ penroseLineSet t ht := by
  intro L hL
  rcases (mem_halfPenroseLineSet_iff _ _ _).mp hL with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

end SpreadLines

/-! ### The 40 Penrose Points $\mathcal{P}$ -/

section PenrosePoints

/-- The $10 \times 4$ table of 40 Penrose rays over `EisensteinInt` (`tab40rays`). -/
def penroseTableVecE : Fin 10 → Fin 4 → (Fin 4 → EisensteinInt) :=
  let w : EisensteinInt := QuadraticAlgebra.omega
  let w2 : EisensteinInt := QuadraticAlgebra.omega ^ 2
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, -1, 1], ![1, 0, -1, -1], ![1, -1, 0, 1], ![1, 1, 1, 0]],
    ![![0, 1, -w, w2], ![1, 0, -w, -w2], ![1, -w, 0, w2], ![1, w, w2, 0]],
    ![![0, 1, -w2, w], ![1, 0, -w2, -w], ![1, -w2, 0, w], ![1, w2, w, 0]],
    ![![0, 1, -w, 1], ![1, 0, -1, -w], ![1, -w2, 0, w2], ![1, w, 1, 0]],
    ![![0, 1, -w2, w2], ![1, 0, -w, -1], ![1, -1, 0, w], ![1, w2, w2, 0]],
    ![![0, 1, -1, w], ![1, 0, -w2, -w2], ![1, -w, 0, 1], ![1, 1, w, 0]],
    ![![0, 1, -w2, 1], ![1, 0, -1, -w2], ![1, -w, 0, w], ![1, w2, 1, 0]],
    ![![0, 1, -1, w2], ![1, 0, -w, -w], ![1, -w2, 0, 1], ![1, 1, w2, 0]],
    ![![0, 1, -w, w], ![1, 0, -w2, -1], ![1, -1, 0, w2], ![1, w, w, 0]]]

private def penroseTablePair : Fin 10 → Fin 4 → Fin 4 → ℤ × ℤ :=
  ![![![(1, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (1, 0), (0, 0), (0, 0)],
      ![(0, 0), (0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (1, 0)]],
    ![![(0, 0), (1, 0), (-1, 0), (1, 0)], ![(1, 0), (0, 0), (-1, 0), (-1, 0)],
      ![(1, 0), (-1, 0), (0, 0), (1, 0)], ![(1, 0), (1, 0), (1, 0), (0, 0)]],
    ![![(0, 0), (1, 0), (0, -1), (-1, -1)], ![(1, 0), (0, 0), (0, -1), (1, 1)],
      ![(1, 0), (0, -1), (0, 0), (-1, -1)], ![(1, 0), (0, 1), (-1, -1), (0, 0)]],
    ![![(0, 0), (1, 0), (1, 1), (0, 1)], ![(1, 0), (0, 0), (1, 1), (0, -1)],
      ![(1, 0), (1, 1), (0, 0), (0, 1)], ![(1, 0), (-1, -1), (0, 1), (0, 0)]],
    ![![(0, 0), (1, 0), (0, -1), (1, 0)], ![(1, 0), (0, 0), (-1, 0), (0, -1)],
      ![(1, 0), (1, 1), (0, 0), (-1, -1)], ![(1, 0), (0, 1), (1, 0), (0, 0)]],
    ![![(0, 0), (1, 0), (1, 1), (-1, -1)], ![(1, 0), (0, 0), (0, -1), (-1, 0)],
      ![(1, 0), (-1, 0), (0, 0), (0, 1)], ![(1, 0), (-1, -1), (-1, -1), (0, 0)]],
    ![![(0, 0), (1, 0), (-1, 0), (0, 1)], ![(1, 0), (0, 0), (1, 1), (1, 1)],
      ![(1, 0), (0, -1), (0, 0), (1, 0)], ![(1, 0), (1, 0), (0, 1), (0, 0)]],
    ![![(0, 0), (1, 0), (1, 1), (1, 0)], ![(1, 0), (0, 0), (-1, 0), (1, 1)],
      ![(1, 0), (0, -1), (0, 0), (0, 1)], ![(1, 0), (-1, -1), (1, 0), (0, 0)]],
    ![![(0, 0), (1, 0), (-1, 0), (-1, -1)], ![(1, 0), (0, 0), (0, -1), (0, -1)],
      ![(1, 0), (1, 1), (0, 0), (1, 0)], ![(1, 0), (1, 0), (-1, -1), (0, 0)]],
    ![![(0, 0), (1, 0), (0, -1), (0, 1)], ![(1, 0), (0, 0), (1, 1), (-1, 0)],
      ![(1, 0), (-1, 0), (0, 0), (-1, -1)], ![(1, 0), (0, 1), (0, 1), (0, 0)]]]

private lemma ePair_penroseTableVecE (i : Fin 10) (j k : Fin 4) :
    ePair (penroseTableVecE i j k) = penroseTablePair i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [penroseTableVecE, penroseTablePair, ePair_zero, ePair_one, ePair_neg, ePair_omega,
      ePair_omega_sq, eNeg]

private lemma penroseTablePair_ne_zero :
    ∀ p : Fin 10 × Fin 4, ∃ k : Fin 4, penroseTablePair p.1 p.2 k ≠ (0, 0) := by decide

private lemma penroseTablePair_not_prop :
    ∀ p q : Fin 10 × Fin 4, p ≠ q →
      ∃ a b : Fin 4,
        eMul (penroseTablePair p.1 p.2 a) (penroseTablePair q.1 q.2 b) ≠
          eMul (penroseTablePair p.1 p.2 b) (penroseTablePair q.1 q.2 a) := by decide

private lemma penroseVecC_ne_zero (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {v : Fin 4 → EisensteinInt} (hv : ∃ k : Fin 4, v k ≠ 0) : penroseVecC t ht v ≠ 0 := by
  obtain ⟨k, hk⟩ := hv
  intro h0
  exact hk (eisensteinToComplex_injective t ht ((congrFun h0 k).trans (map_zero _).symm))

private lemma projectivization_mk_ne_of_minor (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {u v : Fin 4 → EisensteinInt} (hu : penroseVecC t ht u ≠ 0) (hv : penroseVecC t ht v ≠ 0)
    (hmin : ∃ a b : Fin 4, u a * v b ≠ u b * v a) :
    Projectivization.mk ℂ (penroseVecC t ht u) hu ≠
      Projectivization.mk ℂ (penroseVecC t ht v) hv := by
  obtain ⟨a, b, hab⟩ := hmin
  intro heq
  rw [Projectivization.mk_eq_mk_iff] at heq
  obtain ⟨c, hc⟩ := heq
  have ha : (c : ℂ) * penroseVecC t ht v a = penroseVecC t ht u a := congrFun hc a
  have hb : (c : ℂ) * penroseVecC t ht v b = penroseVecC t ht u b := congrFun hc b
  have hmul : penroseVecC t ht u a * penroseVecC t ht v b =
      penroseVecC t ht u b * penroseVecC t ht v a := by rw [← ha, ← hb]; ring
  simp only [penroseVecC_apply, ← map_mul] at hmul
  exact hab (eisensteinToComplex_injective t ht hmul)

/-- The $(i, j)$-th point of the 40-point Penrose configuration in $\mathbb{P}^3_{\mathbb{C}}$.
-/
noncomputable def penrose40Point (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (j : Fin 4) : ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ (penroseVecC t ht (penroseTableVecE i j)) (by
    refine penroseVecC_ne_zero t ht ?_
    obtain ⟨k, hk⟩ := penroseTablePair_ne_zero (i, j)
    refine ⟨k, fun h ↦ hk ?_⟩
    rw [← ePair_penroseTableVecE, h, ePair_zero])

/-- Unapplied definitional equality for `penrose40Point`. -/
theorem penrose40Point_def (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (i : Fin 10) (j : Fin 4) :
    penrose40Point t ht i j =
      Projectivization.mk ℂ (penroseVecC t ht (penroseTableVecE i j)) (by
        refine penroseVecC_ne_zero t ht ?_
        obtain ⟨k, hk⟩ := penroseTablePair_ne_zero (i, j)
        refine ⟨k, fun h ↦ hk ?_⟩
        rw [← ePair_penroseTableVecE, h, ePair_zero]) := by rfl

/-- All 40 Penrose points `penrose40Point t ht` are pairwise distinct in
$\mathbb{P}^3_{\mathbb{C}}$. -/
theorem penrose40Point_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (fun p : Fin 10 × Fin 4 ↦ penrose40Point t ht p.1 p.2) := by
  intro p q hpq
  by_contra hne
  obtain ⟨a, b, hab⟩ := penroseTablePair_not_prop p q hne
  refine projectivization_mk_ne_of_minor t ht _ _ ⟨a, b, fun h ↦ hab ?_⟩ hpq
  simpa only [← ePair_penroseTableVecE, ← ePair_mul] using congrArg ePair h

/-- Injectivity equivalence for `penrose40Point t ht`. -/
theorem penrose40Point_inj (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {i₁ i₂ : Fin 10} {j₁ j₂ : Fin 4} :
    penrose40Point t ht i₁ j₁ = penrose40Point t ht i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (penrose40Point_injective t ht (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) h),
    fun ⟨hi, hj⟩ ↦ hi ▸ hj ▸ rfl⟩

/-- The 40-point Penrose configuration $\mathcal{P} \subseteq \mathbb{P}^3_{\mathbb{C}}$. -/
noncomputable def penrose40Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  Set.range (fun p : Fin 10 × Fin 4 ↦ penrose40Point t ht p.1 p.2)

/-- Membership in `penrose40Set t ht`. -/
@[simp]
theorem mem_penrose40Set_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ penrose40Set t ht ↔ ∃ i : Fin 10, ∃ j : Fin 4, P = penrose40Point t ht i j :=
  ⟨by rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨i, j, rfl⟩,
   by rintro ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩⟩

/-- `penrose40Set t ht` is finite. -/
theorem penrose40Set_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : (penrose40Set t ht).Finite :=
  Set.finite_range _

/-- `penrose40Set t ht` has cardinality $40$. -/
theorem penrose40Set_ncard (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penrose40Set t ht).ncard = 40 := by
  rw [penrose40Set, Set.ncard_range_of_injective (penrose40Point_injective t ht)]
  simp

end PenrosePoints

/-! ### Parameter Sets $X, Y$ and Point-Line Incidences -/

section Incidences

/-- Homogeneous parameter pairs over `EisensteinInt` for $X = \{(1,0), (0,1), (t,1), (-t^2,1)\}$.
-/
def penroseXE : Fin 4 → EisensteinInt × EisensteinInt :=
  ![(1, 0), (0, 1), (QuadraticAlgebra.omega, 1), (-QuadraticAlgebra.omega ^ 2, 1)]

/-- Unapplied definitional equality for `penroseXE`. -/
theorem penroseXE_def : penroseXE =
    ![(1, 0), (0, 1), (QuadraticAlgebra.omega, 1), (-QuadraticAlgebra.omega ^ 2, 1)] := by rfl

/-- Homogeneous parameter pairs over `EisensteinInt` for $Y = \{(1,0), (0,1), (-1,1), (t^2,1)\}$.
-/
def penroseYE : Fin 4 → EisensteinInt × EisensteinInt :=
  ![(1, 0), (0, 1), (-1, 1), (QuadraticAlgebra.omega ^ 2, 1)]

/-- Unapplied definitional equality for `penroseYE`. -/
theorem penroseYE_def : penroseYE =
    ![(1, 0), (0, 1), (-1, 1), (QuadraticAlgebra.omega ^ 2, 1)] := by rfl

/-- The $k$-th point of the parameter set $X \subseteq \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def penroseXPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) : OnePoint ℂ :=
  ptOfVec (eisensteinToComplex t ht) (penroseXE k).1 (penroseXE k).2

/-- Evaluation of `penroseXPt` at `k : Fin 4`. -/
@[simp]
theorem penroseXPt_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) :
    penroseXPt t ht k =
      ptOfVec (eisensteinToComplex t ht) (penroseXE k).1 (penroseXE k).2 := by rfl

/-- The $k$-th point of the parameter set $Y \subseteq \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def penroseYPt (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) : OnePoint ℂ :=
  ptOfVec (eisensteinToComplex t ht) (penroseYE k).1 (penroseYE k).2

/-- Evaluation of `penroseYPt` at `k : Fin 4`. -/
@[simp]
theorem penroseYPt_apply (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (k : Fin 4) :
    penroseYPt t ht k =
      ptOfVec (eisensteinToComplex t ht) (penroseYE k).1 (penroseYE k).2 := by rfl

/-- Explicit values of `penroseXPt`: `∞`, `0`, `t`, `-t^2`. -/
theorem penroseXPt_vals (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseXPt t ht 0 = ∞ ∧ penroseXPt t ht 1 = ((0 : ℂ) : OnePoint ℂ) ∧
      penroseXPt t ht 2 = (t : OnePoint ℂ) ∧ penroseXPt t ht 3 = ((-t ^ 2 : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [penroseXE]
  · simp [penroseXE, ptOfVec_of_ne_zero]
  · rw [penroseXPt_apply, ptOfVec_of_ne_zero _ (by simp [penroseXE])]
    simp only [penroseXE, Matrix.cons_val, map_one, div_one, eisensteinToComplex_omega]
  · rw [penroseXPt_apply, ptOfVec_of_ne_zero _ (by simp [penroseXE])]
    simp only [penroseXE, Matrix.cons_val, map_one, map_neg, map_pow,
      eisensteinToComplex_omega, div_one]

/-- Explicit values of `penroseYPt`: `∞`, `0`, `-1`, `t^2`. -/
theorem penroseYPt_vals (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    penroseYPt t ht 0 = ∞ ∧ penroseYPt t ht 1 = ((0 : ℂ) : OnePoint ℂ) ∧
      penroseYPt t ht 2 = ((-1 : ℂ) : OnePoint ℂ) ∧
      penroseYPt t ht 3 = ((t ^ 2 : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [penroseYE]
  · simp [penroseYE, ptOfVec_of_ne_zero]
  · simp [penroseYE, ptOfVec_of_ne_zero]
  · rw [penroseYPt_apply, ptOfVec_of_ne_zero _ (by simp [penroseYE])]
    simp only [penroseYE, Matrix.cons_val, map_one, map_pow,
      eisensteinToComplex_omega, div_one]

private lemma penroseXPair_ne :
    ∀ j k : Fin 4, j ≠ k →
      eMul (ePair (penroseXE j).1) (ePair (penroseXE k).2) ≠
        eMul (ePair (penroseXE k).1) (ePair (penroseXE j).2) := by
  intro j k hjk
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | simp [penroseXE, ePair_zero, ePair_one, ePair_neg, ePair_omega, ePair_omega_sq, eNeg, eMul]

private lemma penroseYPair_ne :
    ∀ j k : Fin 4, j ≠ k →
      eMul (ePair (penroseYE j).1) (ePair (penroseYE k).2) ≠
        eMul (ePair (penroseYE k).1) (ePair (penroseYE j).2) := by
  intro j k hjk
  fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hjk
    | simp [penroseYE, ePair_zero, ePair_one, ePair_neg, ePair_omega_sq, eNeg, eMul]

/-- The four points of `penroseXPt t ht` are pairwise distinct. -/
theorem penroseXPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseXPt t ht) := by
  intro j k hjk
  by_contra hne
  have h1 : (penroseXE j).1 ≠ 0 ∨ (penroseXE j).2 ≠ 0 := by fin_cases j <;> simp [penroseXE]
  have h2 : (penroseXE k).1 ≠ 0 ∨ (penroseXE k).2 ≠ 0 := by fin_cases k <;> simp [penroseXE]
  rw [penroseXPt_apply, penroseXPt_apply,
    ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht) h1 h2]
    at hjk
  exact penroseXPair_ne j k hne (by simpa [← ePair_mul] using congrArg ePair hjk)

/-- The four points of `penroseYPt t ht` are pairwise distinct. -/
theorem penroseYPt_injective (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (penroseYPt t ht) := by
  intro j k hjk
  by_contra hne
  have h1 : (penroseYE j).1 ≠ 0 ∨ (penroseYE j).2 ≠ 0 := by fin_cases j <;> simp [penroseYE]
  have h2 : (penroseYE k).1 ≠ 0 ∨ (penroseYE k).2 ≠ 0 := by fin_cases k <;> simp [penroseYE]
  rw [penroseYPt_apply, penroseYPt_apply,
    ptOfVec_eq_iff (eisensteinToComplex t ht) (eisensteinToComplex_injective t ht) h1 h2]
    at hjk
  exact penroseYPair_ne j k hne (by simpa [← ePair_mul] using congrArg ePair hjk)

/-- The 4-element parameter set $X \subseteq \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def penroseXSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (OnePoint ℂ) :=
  Set.range (penroseXPt t ht)

/-- The 4-element parameter set $Y \subseteq \mathbb{P}^1_{\mathbb{C}}$. -/
noncomputable def penroseYSet (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (OnePoint ℂ) :=
  Set.range (penroseYPt t ht)

/-- Membership in `penroseXSet t ht`. -/
@[simp]
theorem mem_penroseXSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (z : OnePoint ℂ) :
    z ∈ penroseXSet t ht ↔ ∃ k : Fin 4, penroseXPt t ht k = z := Iff.rfl

/-- Membership in `penroseYSet t ht`. -/
@[simp]
theorem mem_penroseYSet_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (z : OnePoint ℂ) :
    z ∈ penroseYSet t ht ↔ ∃ k : Fin 4, penroseYPt t ht k = z := Iff.rfl

/-- `penroseXSet t ht` is finite. -/
theorem penroseXSet_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : (penroseXSet t ht).Finite :=
  Set.finite_range _

/-- `penroseYSet t ht` is finite. -/
theorem penroseYSet_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : (penroseYSet t ht).Finite :=
  Set.finite_range _

/-- `penroseXSet t ht` has cardinality $4$. -/
theorem penroseX_card_four (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseXSet t ht).ncard = 4 := by
  rw [penroseXSet, Set.ncard_range_of_injective (penroseXPt_injective t ht)]
  simp

/-- `penroseYSet t ht` has cardinality $4$. -/
theorem penroseY_card_four (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (penroseYSet t ht).ncard = 4 := by
  rw [penroseYSet, Set.ncard_range_of_injective (penroseYPt_injective t ht)]
  simp

/-- Ambient inclusion `ℙ K L.coe.submodule → ℙ K (Fin 4 → K)` of a projective line. -/
abbrev projLineEmbed {K : Type*} [Field K] (L : ProjLine K) :
    ℙ K L.coe.submodule → ℙ K (Fin 4 → K) :=
  lineEmbed L

/-- Evaluating `projLineEmbed L` on a representative vector in `L.coe.submodule`. -/
theorem projLineEmbed_mk {K : Type*} [Field K] (L : ProjLine K) (v : L.coe.submodule) (hv : v ≠ 0) :
    projLineEmbed L (Projectivization.mk K v hv) =
      Projectivization.mk K (v : Fin 4 → K) (Subtype.coe_injective.ne hv) :=
  lineEmbed_mk L v hv

/-- `projLineEmbed L` is injective. -/
theorem projLineEmbed_injective {K : Type*} [Field K] (L : ProjLine K) :
    Function.Injective (projLineEmbed L) :=
  lineEmbed_injective L

/-- Every point `projLineEmbed L p` belongs to `(L : Set (ℙ K (Fin 4 → K)))`. -/
theorem projLineEmbed_mem {K : Type*} [Field K] (L : ProjLine K) (p : ℙ K L.coe.submodule) :
    projLineEmbed L p ∈ (L : Set (ℙ K (Fin 4 → K))) :=
  lineEmbed_mem L p

/-- Every point of `(L : Set (ℙ K (Fin 4 → K)))` is in the range of `projLineEmbed L`. -/
theorem exists_projLineEmbed_eq_of_mem {K : Type*} [Field K] {L : ProjLine K}
    {P : ℙ K (Fin 4 → K)} (hP : P ∈ (L : Set (ℙ K (Fin 4 → K)))) :
    ∃ p : ℙ K L.coe.submodule, projLineEmbed L p = P := by
  induction P using Projectivization.ind with | h v hv =>
  rw [SetLike.mem_coe, ← Projectivization.mem_coe_line] at hP
  have hvL : v ∈ L.coe.submodule := (Projectivization.Subspace.mem_submodule_iff L.coe hv).mpr hP
  refine ⟨Projectivization.mk K ⟨v, hvL⟩ (fun h ↦ hv (congrArg Subtype.val h)), ?_⟩
  simp

private def penroseParamTableIdx : Fin 10 → Fin 4 → Fin 10 × Fin 4 :=
  ![![(6, 1), (8, 1), (1, 1), (0, 0)], ![(5, 0), (9, 0), (1, 0), (0, 1)],
    ![(3, 1), (2, 0), (3, 3), (2, 2)], ![(3, 0), (2, 1), (2, 3), (3, 2)],
    ![(4, 0), (4, 1), (9, 3), (8, 2)], ![(5, 1), (6, 0), (7, 3), (7, 2)],
    ![(7, 1), (7, 0), (5, 3), (6, 2)], ![(8, 0), (9, 1), (4, 3), (4, 2)],
    ![(6, 3), (8, 3), (0, 2), (1, 3)], ![(5, 2), (9, 2), (0, 3), (1, 2)]]

private lemma penroseParamTableIdx_bijective :
    Function.Bijective (fun p : Fin 10 × Fin 4 ↦ penroseParamTableIdx p.1 p.2) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, rfl⟩

private def penroseXPair : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 1), (1, 0)), ((1, 1), (1, 0))]

private def penroseYPair : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 0), (0, 0)), ((0, 0), (1, 0)), ((-1, 0), (1, 0)), ((-1, -1), (1, 0))]

private lemma ePair_penroseParam (i : Fin 10) (m : Fin 4) :
    let pr := if i.1 < 8 then penroseXE m else penroseYE m
    let prP := if i.1 < 8 then penroseXPair m else penroseYPair m
    ePair pr.1 = prP.1 ∧ ePair pr.2 = prP.2 := by
  by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte]
  · fin_cases m <;> simp [penroseXE, penroseXPair, ePair_zero, ePair_one, ePair_neg,
      ePair_omega, ePair_omega_sq, eNeg]
  · fin_cases m <;> simp [penroseYE, penroseYPair, ePair_zero, ePair_one, ePair_neg,
      ePair_omega_sq, eNeg]

private lemma penroseParam_matches_tablePair :
    ∀ i : Fin 10, ∀ m a b : Fin 4,
      let pr := if i.1 < 8 then penroseXPair m else penroseYPair m
      let idx := penroseParamTableIdx i m
      let v := fun k ↦ eAdd (eMul pr.1 (penroseMatPair i 0 k)) (eMul pr.2 (penroseMatPair i 1 k))
      eMul (v a) (penroseTablePair idx.1 idx.2 b) =
        eMul (v b) (penroseTablePair idx.1 idx.2 a) := by decide

private lemma projectivization_mk_eq_of_prop (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    {u v : Fin 4 → EisensteinInt} (hu : penroseVecC t ht u ≠ 0) (hv : penroseVecC t ht v ≠ 0)
    (hvk : ∃ k : Fin 4, v k ≠ 0) (hprop : ∀ a b : Fin 4, u a * v b = u b * v a) :
    Projectivization.mk ℂ (penroseVecC t ht u) hu =
      Projectivization.mk ℂ (penroseVecC t ht v) hv := by
  obtain ⟨k, hvk0⟩ := hvk
  obtain ⟨a, ha0⟩ := Function.ne_iff.mp hu
  have hua0 : u a ≠ 0 := fun h ↦ ha0 (by simp [h])
  have huk0 : u k ≠ 0 := fun h ↦ by
    have hmul := hprop a k; rw [h, zero_mul] at hmul
    rcases mul_eq_zero.mp hmul with h1 | h2 <;> [exact hua0 h1; exact hvk0 h2]
  have hcuk : penroseVecC t ht u k ≠ 0 :=
    fun h ↦ huk0 (eisensteinToComplex_injective t ht (h.trans (map_zero _).symm))
  have hcvk : penroseVecC t ht v k ≠ 0 :=
    fun h ↦ hvk0 (eisensteinToComplex_injective t ht (h.trans (map_zero _).symm))
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (penroseVecC t ht u k / penroseVecC t ht v k) (div_ne_zero hcuk hcvk),
    funext fun j ↦ ?_⟩
  have hj := congrArg (eisensteinToComplex t ht) (hprop j k)
  simp only [map_mul] at hj
  change penroseVecC t ht u j * penroseVecC t ht v k =
    penroseVecC t ht u k * penroseVecC t ht v j at hj
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  field_simp [hcvk]
  rw [mul_comm (penroseVecC t ht v k)]
  exact hj.symm

private lemma penroseParamEquiv_eq_table (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (m : Fin 4) :
    let pt := if i.1 < 8 then penroseXPt t ht m else penroseYPt t ht m
    let idx := penroseParamTableIdx i m
    projLineEmbed _ ((penroseParamLine t ht i).paramEquiv pt) =
      penrose40Point t ht idx.1 idx.2 := by
  dsimp only
  set pr := if i.1 < 8 then penroseXE m else penroseYE m
  set idx := penroseParamTableIdx i m
  set v : Fin 4 → EisensteinInt := fun k ↦ pr.1 * penroseMatE i 0 k + pr.2 * penroseMatE i 1 k
  have hv_prop : ∀ a b : Fin 4, v a * penroseTableVecE idx.1 idx.2 b =
      v b * penroseTableVecE idx.1 idx.2 a := fun a b ↦ ePair_injective <| by
    simp only [v, ePair_mul, ePair_add, ePair_penroseMatE, ePair_penroseTableVecE]
    have hpr := ePair_penroseParam i m; rw [hpr.1, hpr.2]
    exact penroseParam_matches_tablePair i m a b
  have hvc : penroseVecC t ht v =
      eisensteinToComplex t ht pr.1 • (penroseParamLine t ht i).p₀ +
        eisensteinToComplex t ht pr.2 • (penroseParamLine t ht i).p₁ := by
    ext k
    simp only [v, penroseVecC_apply, map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      penroseParamLine_p₀, penroseParamLine_p₁]
  have hpt : (if i.1 < 8 then penroseXPt t ht m else penroseYPt t ht m) =
      ptOfVec (eisensteinToComplex t ht) pr.1 pr.2 := by
    by_cases hi : i.1 < 8 <;> simp [hi, pr]
  have hvec_ne : penroseVecC t ht v ≠ 0 := by
    intro h0
    have hc : eisensteinToComplex t ht pr.2 ≠ 0 ∨ eisensteinToComplex t ht pr.1 ≠ 0 := by
      by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte, pr] <;>
        fin_cases m <;> simp [penroseXE, penroseYE]
    have hli := Fintype.linearIndependent_iff.mp (penroseParamLine t ht i).linIndep
      ![eisensteinToComplex t ht pr.1, eisensteinToComplex t ht pr.2]
      (by simpa [Fin.sum_univ_two] using hvc.symm.trans h0)
    rcases hc with h2 | h1 <;> [exact h2 (by simpa using hli 1); exact h1 (by simpa using hli 0)]
  rw [hpt, ptOfVec_def, penrose40Point_def]
  have hvk : ∃ k : Fin 4, penroseTableVecE idx.1 idx.2 k ≠ 0 := by
    obtain ⟨k, hk⟩ := penroseTablePair_ne_zero idx
    exact ⟨k, fun h ↦ hk (by rw [← ePair_penroseTableVecE, h, ePair_zero])⟩
  rw [← projectivization_mk_eq_of_prop t ht hvec_ne _ hvk hv_prop]
  by_cases hv0 : eisensteinToComplex t ht pr.2 = 0
  · have hp1 : pr.1 = 1 ∧ pr.2 = 0 := by
      have hv0' : pr.2 = 0 := eisensteinToComplex_injective t ht (hv0.trans (map_zero _).symm)
      by_cases hi : i.1 < 8 <;> simp only [hi, ↓reduceIte, pr] at hv0' ⊢ <;>
        fin_cases m <;> simp_all [penroseXE, penroseYE]
    simp only [hv0, ↓reduceIte, ParamLine.paramEquiv_infty, projLineEmbed_mk,
      Projectivization.mk_eq_mk_iff]
    refine ⟨1, funext fun k ↦ by simp [v, hp1.1, hp1.2]⟩
  · simp only [hv0, ↓reduceIte, ParamLine.paramEquiv_coe, projLineEmbed_mk,
      Projectivization.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (eisensteinToComplex t ht pr.2) hv0)⁻¹, funext fun k ↦ ?_⟩
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, penroseParamLine_p₀, penroseParamLine_p₁, penroseVecC_apply, v, map_add,
      map_mul]
    field_simp [hv0]

/-- For `i < 8`, every point of `penroseXSet t ht` mapped onto `L_i` lies in `penrose40Set t ht`.
-/
theorem penroseParamLine_paramEquiv_X_mem_penrose40Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (hi : i.1 < 8) (m : Fin 4) :
    projLineEmbed _ ((penroseParamLine t ht i).paramEquiv (penroseXPt t ht m)) ∈
      penrose40Set t ht := by
  have h := penroseParamEquiv_eq_table t ht i m
  simp only [hi, ↓reduceIte] at h
  exact h ▸ ⟨_, rfl⟩

/-- For `i = 8` or `9`, every point of `penroseYSet t ht` mapped onto `L_i` lies in
`penrose40Set t ht`. -/
theorem penroseParamLine_paramEquiv_Y_mem_penrose40Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (hi : 8 ≤ i.1) (m : Fin 4) :
    projLineEmbed _ ((penroseParamLine t ht i).paramEquiv (penroseYPt t ht m)) ∈
      penrose40Set t ht := by
  have h := penroseParamEquiv_eq_table t ht i m
  simp only [Nat.not_lt.mpr hi, ↓reduceIte] at h
  exact h ▸ ⟨_, rfl⟩

/-- Every point of `penrose40Set t ht` lies on a unique spread line `penroseLine t ht i`, and
corresponds to `penroseXSet t ht` (when `i.1 < 8`) or `penroseYSet t ht` (when `i = 8, 9`). -/
theorem penroseLine_inter_penrose40 (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ (penroseLine t ht i : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ penrose40Set t ht ↔
      ∃ z ∈ (if i.1 < 8 then penroseXSet t ht else penroseYSet t ht),
        P = projLineEmbed _ ((penroseParamLine t ht i).paramEquiv z) := by
  constructor
  · rintro ⟨hPL, ⟨⟨k, l⟩, rfl⟩⟩
    obtain ⟨⟨i', m⟩, him⟩ := penroseParamTableIdx_bijective.2 (k, l)
    change penroseParamTableIdx i' m = (k, l) at him
    have hpt := penroseParamEquiv_eq_table t ht i' m
    dsimp only at hpt; rw [him] at hpt
    have hi_eq : i' = i := by
      by_contra hne
      have hinter := areSkew_iff_inter_eq_empty.mp (penroseLines_pairwise_skew t ht i' i hne)
      have hmem : penrose40Point t ht k l ∈
          ((penroseLine t ht i').coe : Set (ℙ ℂ (Fin 4 → ℂ))) ∩
            (penroseLine t ht i).coe :=
        ⟨by rw [← hpt, penroseLine_def]; exact projLineEmbed_mem _ _, hPL⟩
      rw [hinter] at hmem; exact hmem
    subst hi_eq
    refine ⟨if i'.1 < 8 then penroseXPt t ht m else penroseYPt t ht m, ?_, hpt.symm⟩
    by_cases hi8 : i'.1 < 8 <;> simp only [hi8, ↓reduceIte] <;> exact ⟨m, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by rw [penroseLine_def]; exact projLineEmbed_mem _ _, ?_⟩
    by_cases hi8 : i.1 < 8
    · simp only [hi8, ↓reduceIte, mem_penroseXSet_iff] at hz
      obtain ⟨m, rfl⟩ := hz; exact penroseParamLine_paramEquiv_X_mem_penrose40Set t ht i hi8 m
    · simp only [hi8, ↓reduceIte, mem_penroseYSet_iff] at hz
      obtain ⟨m, rfl⟩ := hz
      exact penroseParamLine_paramEquiv_Y_mem_penrose40Set t ht i (Nat.not_lt.mp hi8) m

/-- For `i < 8`, points of `L_i` in `penrose40Set t ht` are precisely `paramEquiv '' penroseXSet`.
-/
theorem penroseLine_inter_penrose40_lt (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (hi : i.1 < 8) (p : ℙ ℂ (penroseParamLine t ht i).line.coe.submodule) :
    projLineEmbed _ p ∈ penrose40Set t ht ↔
      ∃ z ∈ penroseXSet t ht, p = (penroseParamLine t ht i).paramEquiv z := by
  have h := penroseLine_inter_penrose40 t ht i (projLineEmbed _ p)
  simp only [hi, ↓reduceIte, Set.mem_inter_iff, penroseLine_def,
    projLineEmbed_mem _ p, true_and] at h
  rw [h]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (projLineEmbed_injective _).eq_iff

/-- For `i = 8, 9`, points of `L_i` in `penrose40Set t ht` are precisely
`paramEquiv '' penroseYSet`. -/
theorem penroseLine_inter_penrose40_ge (t : ℂ) (ht : t ^ 2 + t + 1 = 0)
    (i : Fin 10) (hi : 8 ≤ i.1) (p : ℙ ℂ (penroseParamLine t ht i).line.coe.submodule) :
    projLineEmbed _ p ∈ penrose40Set t ht ↔
      ∃ z ∈ penroseYSet t ht, p = (penroseParamLine t ht i).paramEquiv z := by
  have h := penroseLine_inter_penrose40 t ht i (projLineEmbed _ p)
  simp only [Nat.not_lt.mpr hi, ↓reduceIte, Set.mem_inter_iff, penroseLine_def,
    projLineEmbed_mem _ p, true_and] at h
  rw [h]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (projLineEmbed_injective _).eq_iff

/-- The 20-point half-Penrose configuration $\mathcal{P}^* = \bigcup_{L \in \mathcal{E}}
(\mathcal{P} \cap L)$. -/
noncomputable def halfPenrose20Set (t : ℂ) (ht : t ^ 2 + t + 1 = 0) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  ⋃ L ∈ halfPenroseLineSet t ht, (L : Set (ℙ ℂ (Fin 4 → ℂ))) ∩ penrose40Set t ht

/-- Membership in `halfPenrose20Set t ht` in terms of the five even-indexed lines. -/
theorem mem_halfPenrose20Set_iff (t : ℂ) (ht : t ^ 2 + t + 1 = 0) (P : ℙ ℂ (Fin 4 → ℂ)) :
    P ∈ halfPenrose20Set t ht ↔
      ∃ i : Fin 5, P ∈ (penroseLine t ht ⟨2 * i.1, by omega⟩ : Set (ℙ ℂ (Fin 4 → ℂ))) ∩
        penrose40Set t ht := by
  rw [halfPenrose20Set, Set.mem_iUnion₂]
  constructor
  · rintro ⟨L, hL, hPL⟩
    rcases (mem_halfPenroseLineSet_iff _ _ _).mp hL with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hPL⟩
    · exact ⟨1, hPL⟩
    · exact ⟨2, hPL⟩
    · exact ⟨3, hPL⟩
    · exact ⟨4, hPL⟩
  · rintro ⟨i, hPi⟩
    refine ⟨penroseLine t ht ⟨2 * i.1, by omega⟩, ?_, hPi⟩
    fin_cases i <;> simp [halfPenroseLineSet]

/-- `halfPenrose20Set t ht` is finite. -/
theorem halfPenrose20Set_finite (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (halfPenrose20Set t ht).Finite :=
  Set.Finite.biUnion (by
    simp only [halfPenroseLineSet]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
      (Set.Finite.insert _ (Set.finite_singleton _)))))
    fun _ _ ↦ (penrose40Set_finite t ht).inter_of_right _

/-- `halfPenrose20Set t ht` has cardinality $20$. -/
theorem halfPenrose20Set_ncard (t : ℂ) (ht : t ^ 2 + t + 1 = 0) :
    (halfPenrose20Set t ht).ncard = 20 := by
  let f : Fin 5 × Fin 4 → ℙ ℂ (Fin 4 → ℂ) := fun ⟨i, m⟩ ↦
    penrose40Point t ht
      (penroseParamTableIdx ⟨2 * i.1, by omega⟩ m).1
      (penroseParamTableIdx ⟨2 * i.1, by omega⟩ m).2
  have hrange : halfPenrose20Set t ht = Set.range f := by
    ext P; rw [mem_halfPenrose20Set_iff]; constructor
    · rintro ⟨i, hPi⟩
      rw [penroseLine_inter_penrose40] at hPi
      obtain ⟨z, hz, rfl⟩ := hPi
      by_cases hi8 : (⟨2 * i.1, by omega⟩ : Fin 10).1 < 8
      · simp only [hi8, ↓reduceIte, mem_penroseXSet_iff] at hz; obtain ⟨m, rfl⟩ := hz
        refine ⟨(i, m), ?_⟩
        simpa [f, hi8] using (penroseParamEquiv_eq_table t ht ⟨2 * i.1, by omega⟩ m).symm
      · simp only [hi8, ↓reduceIte, mem_penroseYSet_iff] at hz; obtain ⟨m, rfl⟩ := hz
        refine ⟨(i, m), ?_⟩
        simpa [f, hi8] using (penroseParamEquiv_eq_table t ht ⟨2 * i.1, by omega⟩ m).symm
    · rintro ⟨⟨i, m⟩, rfl⟩; refine ⟨i, ?_⟩; rw [penroseLine_inter_penrose40]
      refine ⟨if (⟨2 * i.1, by omega⟩ : Fin 10).1 < 8 then penroseXPt t ht m
        else penroseYPt t ht m, ?_,
        (penroseParamEquiv_eq_table t ht ⟨2 * i.1, by omega⟩ m).symm⟩
      by_cases hi8 : (⟨2 * i.1, by omega⟩ : Fin 10).1 < 8 <;> simp [hi8]
  have hfinj : Function.Injective f := by
    rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ h
    have hidx : ((⟨2 * i₁.1, by omega⟩ : Fin 10), m₁) =
        ((⟨2 * i₂.1, by omega⟩ : Fin 10), m₂) :=
      penroseParamTableIdx_bijective.1 (penrose40Point_injective t ht h)
    obtain ⟨hi, hm⟩ := Prod.mk.inj hidx
    have hi12 : i₁ = i₂ := Fin.ext (by
      have hval := congrArg Fin.val hi
      dsimp at hval
      omega)
    exact Prod.ext hi12 hm
  rw [hrange, Set.ncard_range_of_injective hfinj]; simp

end Incidences

end Papers.arxiv_2511_05454
