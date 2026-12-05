module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Konstantinou-Rizos, P. Xenitidis,
   "Integrable discretisations of the noncommutative NLS equation", arXiv:2507.11670 (v1),
   https://arxiv.org/abs/2507.11670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2507_11670.AdlerYamilovToda
public import Papers.arxiv_2507_11670.BaecklundAYAnsatz
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Full-Lattice Bäcklund Transformations and Rank-1 Classification for Adler–Yamilov

Formalization of the full-lattice auto-Bäcklund transformations, Proposition 4 rank-1
classification on $\mathbb{Z} \times \mathbb{Z}$, auto-Bäcklund invariance of the noncommutative
Adler–Yamilov system, commutative reduction, and quaternionic lattice witnesses from Section 5
of `Noncommutative_NLS.tex`
(`arXiv:2507.11670v1`), building on `AdlerYamilovToda` and `BaecklundAYAnsatz`.

## Main declarations

- **Full-Lattice Potential Systems & Commutator Consequences (`gen-BT-AY-10`,
  `gen-BT-AY-10-cons`)**: `IsAYPotentialBT1Lattice`, `isAYPotentialBT1Lattice_iff`,
  `IsAYPotentialBT2Lattice`, `isAYPotentialBT2Lattice_iff`,
  `diffS_p_qtilde_sub_A_of_isAYPotentialBT1Lattice`,
  `diffT_p_qtilde_sub_A_of_isAYPotentialBT1Lattice`,
  `diffS_q_ptilde_sub_D_of_isAYPotentialBT2Lattice`,
  `diffT_q_ptilde_sub_D_of_isAYPotentialBT2Lattice`,
  `exists_const_of_isAYPotentialBT1Lattice`, `exists_const_of_isAYPotentialBT2Lattice`.
- **Full-Lattice Auto-Bäcklund Transformations (`BT-AY-10`, `BT-AY-01`)**:
  `IsAYBaecklund1`, `isAYBaecklund1_iff`, `IsAYBaecklund2`, `isAYBaecklund2_iff`,
  `isAYPotentialBT1Lattice_iff_isAYBaecklund1`, `isAYPotentialBT2Lattice_iff_isAYBaecklund2`.
- **Proposition 4 (Lattice Darboux Equivalence & Rank-1 Classification)**:
  `ayDarbouxB1_lattice_intertwine_iff_isAYBaecklund1`,
  `ayDarbouxB2_lattice_intertwine_iff_isAYBaecklund2`,
  `ayGenLinearDarbouxB_lattice_rankOne_classification`,
  `isDiscreteDarboux_ayDarbouxB1_of_isAYBaecklund1`,
  `isDiscreteLaxCompatible_iff_of_isAYBaecklund1`,
  `isDiscreteDarboux_ayDarbouxB2_of_isAYBaecklund2`,
  `isDiscreteLaxCompatible_iff_of_isAYBaecklund2`.
- **Auto-Bäcklund Theorems for the Noncommutative Adler–Yamilov System**:
  `isAdlerYamilovSystem_iff_of_isAYBaecklund1`, `isDiscreteAutoBaecklund_ay_of_isAYBaecklund1`,
  `isAdlerYamilovSystem_iff_of_isAYBaecklund2`, `isDiscreteAutoBaecklund_ay_of_isAYBaecklund2`.
- **Commutative Reduction & Concrete `Quaternion ℝ` Non-Vacuity Witnesses**:
  `isAYBaecklundStep1_comm_iff`, `isAYBaecklundStep2_comm_iff`,
  `exists_noncomm_quaternion_isAYBaecklundStep1`, `exists_noncomm_quaternion_isAYBaecklundStep2`,
  `exists_noncomm_quaternion_ayLaxMat_compat`, `exists_noncomm_quaternion_isAYBaecklund1`,
  `exists_noncomm_quaternion_isAYBaecklund2`.

## Source correspondence

- Section 5 (`\label{BM}`, Proposition 4, Remark on line 847).

## Formalization Notes

None (Erratum 2 on `\label{Darboux-matrix-AY-2}` is formalized in `BaecklundAYAnsatz`).
-/

public section

namespace Papers.arxiv_2507_11670

/-! ### 1. Full-Lattice Potential Systems and Commutator Consequences -/

section LatticePotentialSystems

/-- Full-lattice potential Bäcklund system for Case 1 ($\alpha = 1, \delta = 0, \Delta = 1$)
on $\mathbb{Z} \times \mathbb{Z}$ (`gen-BT-AY-10-a`, `gen-BT-AY-10-b`). -/
def IsAYPotentialBT1Lattice {R : Type*} [Ring R]
    (a b : ℤ → R) (A p q ptilde qtilde : ℤ → ℤ → R) : Prop :=
  (∀ n m : ℤ,
    IsAYPotentialBT1 (a n) (A n m) (A (n + 1) m) (p n m) (p (n + 1) m)
      (q (n + 1) m) (ptilde n m) (qtilde n m) (qtilde (n + 1) m)) ∧
    (∀ n m : ℤ,
      IsAYPotentialBT1 (b m) (A n m) (A n (m + 1)) (p n m) (p n (m + 1))
        (q n (m + 1)) (ptilde n m) (qtilde n m) (qtilde n (m + 1)))

theorem isAYPotentialBT1Lattice_iff {R : Type*} [Ring R]
    (a b : ℤ → R) (A p q ptilde qtilde : ℤ → ℤ → R) :
    IsAYPotentialBT1Lattice a b A p q ptilde qtilde ↔
      (∀ n m : ℤ,
        IsAYPotentialBT1 (a n) (A n m) (A (n + 1) m) (p n m) (p (n + 1) m)
          (q (n + 1) m) (ptilde n m) (qtilde n m) (qtilde (n + 1) m)) ∧
        (∀ n m : ℤ,
          IsAYPotentialBT1 (b m) (A n m) (A n (m + 1)) (p n m) (p n (m + 1))
            (q n (m + 1)) (ptilde n m) (qtilde n m) (qtilde n (m + 1))) := by rfl

/-- Full-lattice potential Bäcklund system for Case 2 ($\alpha = 0, \delta = 1, A = 1$)
on $\mathbb{Z} \times \mathbb{Z}$. -/
def IsAYPotentialBT2Lattice {R : Type*} [Ring R]
    (a b : ℤ → R) (Delta p q ptilde qtilde : ℤ → ℤ → R) : Prop :=
  (∀ n m : ℤ,
    IsAYPotentialBT2 (a n) (Delta n m) (Delta (n + 1) m) (p n m) (q n m)
      (q (n + 1) m) (ptilde n m) (ptilde (n + 1) m) (qtilde (n + 1) m)) ∧
    (∀ n m : ℤ,
      IsAYPotentialBT2 (b m) (Delta n m) (Delta n (m + 1)) (p n m) (q n m)
        (q n (m + 1)) (ptilde n m) (ptilde n (m + 1)) (qtilde n (m + 1)))

theorem isAYPotentialBT2Lattice_iff {R : Type*} [Ring R]
    (a b : ℤ → R) (Delta p q ptilde qtilde : ℤ → ℤ → R) :
    IsAYPotentialBT2Lattice a b Delta p q ptilde qtilde ↔
      (∀ n m : ℤ,
        IsAYPotentialBT2 (a n) (Delta n m) (Delta (n + 1) m) (p n m) (q n m)
          (q (n + 1) m) (ptilde n m) (ptilde (n + 1) m) (qtilde (n + 1) m)) ∧
        (∀ n m : ℤ,
          IsAYPotentialBT2 (b m) (Delta n m) (Delta n (m + 1)) (p n m) (q n m)
            (q n (m + 1)) (ptilde n m) (ptilde n (m + 1)) (qtilde n (m + 1))) := by rfl

/-- Horizontal commutator identity (`gen-BT-AY-10-cons`):
$(\mathcal{S} - 1)(p\tilde{q} - A) = [p\tilde{q}_{10}, A - p q_{10}]$. -/
theorem diffS_p_qtilde_sub_A_of_isAYPotentialBT1Lattice {R : Type*} [Ring R]
    {a b : ℤ → R} {A p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R)
    (h : IsAYPotentialBT1Lattice a b A p q ptilde qtilde) (n m : ℤ) :
    diffS (fun i j ↦ p i j * qtilde i j - A i j) n m =
      ⁅p n m * qtilde (n + 1) m, A n m - p n m * q (n + 1) m⁆ := by
  rw [diffS_apply]
  exact diff_p_qtilde_sub_A_of_isAYPotentialBT1 (ha n) (h.1 n m)

/-- Vertical commutator identity (`gen-BT-AY-10-cons`):
$(\mathcal{T} - 1)(p\tilde{q} - A) = [p\tilde{q}_{01}, A - p q_{01}]$. -/
theorem diffT_p_qtilde_sub_A_of_isAYPotentialBT1Lattice {R : Type*} [Ring R]
    {a b : ℤ → R} {A p q ptilde qtilde : ℤ → ℤ → R}
    (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (h : IsAYPotentialBT1Lattice a b A p q ptilde qtilde) (n m : ℤ) :
    diffT (fun i j ↦ p i j * qtilde i j - A i j) n m =
      ⁅p n m * qtilde n (m + 1), A n m - p n m * q n (m + 1)⁆ := by
  rw [diffT_apply]
  exact diff_p_qtilde_sub_A_of_isAYPotentialBT1 (hb m) (h.2 n m)

/-- Horizontal commutator identity for Case 2:
$(\mathcal{S} - 1)(q\tilde{p} - \Delta) = [q_{10}\tilde{p}, q_{10}p - \Delta_{10}]$. -/
theorem diffS_q_ptilde_sub_D_of_isAYPotentialBT2Lattice {R : Type*} [Ring R]
    {a b : ℤ → R} {Delta p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R)
    (h : IsAYPotentialBT2Lattice a b Delta p q ptilde qtilde) (n m : ℤ) :
    diffS (fun i j ↦ q i j * ptilde i j - Delta i j) n m =
      ⁅q (n + 1) m * ptilde n m, q (n + 1) m * p n m - Delta (n + 1) m⁆ := by
  rw [diffS_apply]
  exact diff_q_ptilde_sub_D_of_isAYPotentialBT2 (ha n) (h.1 n m)

/-- Vertical commutator identity for Case 2:
$(\mathcal{T} - 1)(q\tilde{p} - \Delta) = [q_{01}\tilde{p}, q_{01}p - \Delta_{01}]$. -/
theorem diffT_q_ptilde_sub_D_of_isAYPotentialBT2Lattice {R : Type*} [Ring R]
    {a b : ℤ → R} {Delta p q ptilde qtilde : ℤ → ℤ → R}
    (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (h : IsAYPotentialBT2Lattice a b Delta p q ptilde qtilde) (n m : ℤ) :
    diffT (fun i j ↦ q i j * ptilde i j - Delta i j) n m =
      ⁅q n (m + 1) * ptilde n m, q n (m + 1) * p n m - Delta n (m + 1)⁆ := by
  rw [diffT_apply]
  exact diff_q_ptilde_sub_D_of_isAYPotentialBT2 (hb m) (h.2 n m)

private lemma lattice_const_of_diff_zero {R : Type*} [Ring R] {u : ℤ → ℤ → R}
    (hS : ∀ n m : ℤ, diffS u n m = 0) (hT : ∀ n m : ℤ, diffT u n m = 0) :
    ∀ n m : ℤ, u n m = u 0 0 := by
  obtain ⟨fa, hfa⟩ := (diffT_eq_zero_iff_exists u).mp hT
  obtain ⟨fb, hfb⟩ := (diffS_eq_zero_iff_exists u).mp hS
  intro n m
  calc u n m = fa n := hfa n m
    _ = u n 0 := (hfa n 0).symm
    _ = fb 0 := hfb n 0
    _ = u 0 0 := (hfb 0 0).symm

/-- When the commutators in `gen-BT-AY-10-cons` vanish across $\mathbb{Z}^2$, the potential $A$
has the exact form $A(n, m) = p(n, m)\tilde{q}(n, m) + \epsilon$ for a lattice constant
$\epsilon$. -/
theorem exists_const_of_isAYPotentialBT1Lattice {R : Type*} [Ring R]
    {a b : ℤ → R} {A p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (h : IsAYPotentialBT1Lattice a b A p q ptilde qtilde)
    (hcommS : ∀ n m : ℤ, ⁅p n m * qtilde (n + 1) m, A n m - p n m * q (n + 1) m⁆ = 0)
    (hcommT : ∀ n m : ℤ, ⁅p n m * qtilde n (m + 1), A n m - p n m * q n (m + 1)⁆ = 0) :
    ∃ eps : R, ∀ n m : ℤ, A n m = p n m * qtilde n m + eps := by
  have hconst := lattice_const_of_diff_zero
    (fun n m ↦ (diffS_p_qtilde_sub_A_of_isAYPotentialBT1Lattice ha h n m).trans (hcommS n m))
    (fun n m ↦ (diffT_p_qtilde_sub_A_of_isAYPotentialBT1Lattice hb h n m).trans (hcommT n m))
  refine ⟨A 0 0 - p 0 0 * qtilde 0 0, fun n m ↦ ?_⟩
  have hnm := hconst n m
  apply sub_eq_zero.mp
  calc A n m - (p n m * qtilde n m + (A 0 0 - p 0 0 * qtilde 0 0))
      = -((p n m * qtilde n m - A n m) - (p 0 0 * qtilde 0 0 - A 0 0)) := by abel
    _ = 0 := by rw [hnm, sub_self, neg_zero]

/-- When the Case 2 commutators vanish across $\mathbb{Z}^2$, the potential $\Delta$ has the
exact form $\Delta(n, m) = q(n, m)\tilde{p}(n, m) + \epsilon$ for a lattice constant $\epsilon$. -/
theorem exists_const_of_isAYPotentialBT2Lattice {R : Type*} [Ring R]
    {a b : ℤ → R} {Delta p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (h : IsAYPotentialBT2Lattice a b Delta p q ptilde qtilde)
    (hcommS : ∀ n m : ℤ,
      ⁅q (n + 1) m * ptilde n m, q (n + 1) m * p n m - Delta (n + 1) m⁆ = 0)
    (hcommT : ∀ n m : ℤ,
      ⁅q n (m + 1) * ptilde n m, q n (m + 1) * p n m - Delta n (m + 1)⁆ = 0) :
    ∃ eps : R, ∀ n m : ℤ, Delta n m = q n m * ptilde n m + eps := by
  have hconst := lattice_const_of_diff_zero
    (fun n m ↦ (diffS_q_ptilde_sub_D_of_isAYPotentialBT2Lattice ha h n m).trans (hcommS n m))
    (fun n m ↦ (diffT_q_ptilde_sub_D_of_isAYPotentialBT2Lattice hb h n m).trans (hcommT n m))
  refine ⟨Delta 0 0 - q 0 0 * ptilde 0 0, fun n m ↦ ?_⟩
  have hnm := hconst n m
  apply sub_eq_zero.mp
  calc Delta n m - (q n m * ptilde n m + (Delta 0 0 - q 0 0 * ptilde 0 0))
      = -((q n m * ptilde n m - Delta n m) - (q 0 0 * ptilde 0 0 - Delta 0 0)) := by abel
    _ = 0 := by rw [hnm, sub_self, neg_zero]

end LatticePotentialSystems

/-! ### 2. Full-Lattice Auto-Bäcklund Transformations (`BT-AY-10`, `BT-AY-01`) -/

section LatticeAutoBaecklund

/-- Full-lattice Case 1 auto-Bäcklund transformation (`BT-AY-10-a`, `BT-AY-10-b`) on
$\mathbb{Z} \times \mathbb{Z}$. -/
def IsAYBaecklund1 {R : Type*} [DivisionRing R]
    (a b : ℤ → R) (eps : R) (p q ptilde qtilde : ℤ → ℤ → R) : Prop :=
  (∀ n m : ℤ,
    IsAYBaecklundStep1 (a n) eps (p n m) (p (n + 1) m) (q (n + 1) m)
      (ptilde n m) (qtilde n m) (qtilde (n + 1) m)) ∧
    (∀ n m : ℤ,
      IsAYBaecklundStep1 (b m) eps (p n m) (p n (m + 1)) (q n (m + 1))
        (ptilde n m) (qtilde n m) (qtilde n (m + 1)))

theorem isAYBaecklund1_iff {R : Type*} [DivisionRing R]
    (a b : ℤ → R) (eps : R) (p q ptilde qtilde : ℤ → ℤ → R) :
    IsAYBaecklund1 a b eps p q ptilde qtilde ↔
      (∀ n m : ℤ,
        IsAYBaecklundStep1 (a n) eps (p n m) (p (n + 1) m) (q (n + 1) m)
          (ptilde n m) (qtilde n m) (qtilde (n + 1) m)) ∧
        (∀ n m : ℤ,
          IsAYBaecklundStep1 (b m) eps (p n m) (p n (m + 1)) (q n (m + 1))
            (ptilde n m) (qtilde n m) (qtilde n (m + 1))) := by rfl

/-- Full-lattice Case 2 auto-Bäcklund transformation (`BT-AY-01-a`, `BT-AY-01-b`) on
$\mathbb{Z} \times \mathbb{Z}$. -/
def IsAYBaecklund2 {R : Type*} [DivisionRing R]
    (a b : ℤ → R) (eps : R) (p q ptilde qtilde : ℤ → ℤ → R) : Prop :=
  (∀ n m : ℤ,
    IsAYBaecklundStep2 (a n) eps (p n m) (q n m) (q (n + 1) m)
      (ptilde n m) (ptilde (n + 1) m) (qtilde (n + 1) m)) ∧
    (∀ n m : ℤ,
      IsAYBaecklundStep2 (b m) eps (p n m) (q n m) (q n (m + 1))
        (ptilde n m) (ptilde n (m + 1)) (qtilde n (m + 1)))

theorem isAYBaecklund2_iff {R : Type*} [DivisionRing R]
    (a b : ℤ → R) (eps : R) (p q ptilde qtilde : ℤ → ℤ → R) :
    IsAYBaecklund2 a b eps p q ptilde qtilde ↔
      (∀ n m : ℤ,
        IsAYBaecklundStep2 (a n) eps (p n m) (q n m) (q (n + 1) m)
          (ptilde n m) (ptilde (n + 1) m) (qtilde (n + 1) m)) ∧
        (∀ n m : ℤ,
          IsAYBaecklundStep2 (b m) eps (p n m) (q n m) (q n (m + 1))
            (ptilde n m) (ptilde n (m + 1)) (qtilde n (m + 1))) := by rfl

/-- Equivalence between the full-lattice Case 1 potential system (`gen-BT-AY-10`) at
$A(n, m) = p(n, m)\tilde{q}(n, m) + \epsilon$ and `IsAYBaecklund1` (`BT-AY-10`). -/
theorem isAYPotentialBT1Lattice_iff_isAYBaecklund1 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R)
    (hinvS : ∀ n m : ℤ, qtilde (n + 1) m * p n m + 1 ≠ 0)
    (hinvT : ∀ n m : ℤ, qtilde n (m + 1) * p n m + 1 ≠ 0) :
    IsAYPotentialBT1Lattice a b (fun n m ↦ p n m * qtilde n m + eps) p q ptilde qtilde ↔
      IsAYBaecklund1 a b eps p q ptilde qtilde := by
  rw [isAYPotentialBT1Lattice_iff, isAYBaecklund1_iff]
  exact and_congr
    (forall₂_congr fun n m ↦
      isAYPotentialBT1_iff_isAYBaecklundStep1 (ha n) heps (hinvS n m))
    (forall₂_congr fun n m ↦
      isAYPotentialBT1_iff_isAYBaecklundStep1 (hb m) heps (hinvT n m))

/-- Equivalence between the full-lattice Case 2 potential system at
$\Delta(n, m) = q(n, m)\tilde{p}(n, m) + \epsilon$ and `IsAYBaecklund2` (`BT-AY-01`). -/
theorem isAYPotentialBT2Lattice_iff_isAYBaecklund2 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R)
    (hinvS : ∀ n m : ℤ, 1 + ptilde n m * q (n + 1) m ≠ 0)
    (hinvT : ∀ n m : ℤ, 1 + ptilde n m * q n (m + 1) ≠ 0) :
    IsAYPotentialBT2Lattice a b (fun n m ↦ q n m * ptilde n m + eps) p q ptilde qtilde ↔
      IsAYBaecklund2 a b eps p q ptilde qtilde := by
  rw [isAYPotentialBT2Lattice_iff, isAYBaecklund2_iff]
  exact and_congr
    (forall₂_congr fun n m ↦
      isAYPotentialBT2_iff_isAYBaecklundStep2 (ha n) heps (hinvS n m))
    (forall₂_congr fun n m ↦
      isAYPotentialBT2_iff_isAYBaecklundStep2 (hb m) heps (hinvT n m))

end LatticeAutoBaecklund

/-! ### 3. Proposition 4: Lattice Darboux Equivalence and Rank-1 Classification -/

section Proposition4

/-- Proposition 4, Case 1 (lattice Darboux equivalence, `Darboux-matrix-AY`, `BT-AY-10`):
`ayDarbouxB1` defines a discrete Darboux transformation for the Adler–Yamilov Lax pair across
all central spectral parameters $\lambda \in C(R)$ if and only if `IsAYBaecklund1` holds. -/
theorem ayDarbouxB1_lattice_intertwine_iff_isAYBaecklund1 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R)
    (hinvS : ∀ n m : ℤ, qtilde (n + 1) m * p n m + 1 ≠ 0)
    (hinvT : ∀ n m : ℤ, qtilde n (m + 1) * p n m + 1 ≠ 0) :
    (∀ lam ∈ Subring.center R,
      IsDiscreteDarboux
        (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
        (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam)
        (fun n m ↦ ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam)
        (fun n m ↦ ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam)
        (fun n m ↦ ayDarbouxB1 eps (p n m) (qtilde n m) lam)) ↔
      IsAYBaecklund1 a b eps p q ptilde qtilde := by
  simp only [isDiscreteDarboux_iff, shiftS_apply, shiftT_apply]
  rw [isAYBaecklund1_iff]
  constructor
  · intro h
    exact ⟨fun n m ↦ (ayDarbouxB1_intertwine_iff_isAYBaecklundStep1 (ha n) heps (hinvS n m)).mp
        fun lam hlam ↦ (h lam hlam).1 n m,
      fun n m ↦ (ayDarbouxB1_intertwine_iff_isAYBaecklundStep1 (hb m) heps (hinvT n m)).mp
        fun lam hlam ↦ (h lam hlam).2 n m⟩
  · rintro ⟨hS, hT⟩ lam hlam
    exact ⟨fun n m ↦ (ayDarbouxB1_intertwine_iff_isAYBaecklundStep1 (ha n) heps (hinvS n m)).mpr
        (hS n m) lam hlam,
      fun n m ↦ (ayDarbouxB1_intertwine_iff_isAYBaecklundStep1 (hb m) heps (hinvT n m)).mpr
        (hT n m) lam hlam⟩

/-- Proposition 4, Case 2 (lattice Darboux equivalence, `Darboux-matrix-AY-2`, `BT-AY-01`):
`ayDarbouxB2` defines a discrete Darboux transformation for the Adler–Yamilov Lax pair across
all central spectral parameters $\lambda \in C(R)$ if and only if `IsAYBaecklund2` holds. -/
theorem ayDarbouxB2_lattice_intertwine_iff_isAYBaecklund2 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R)
    (hinvS : ∀ n m : ℤ, 1 + ptilde n m * q (n + 1) m ≠ 0)
    (hinvT : ∀ n m : ℤ, 1 + ptilde n m * q n (m + 1) ≠ 0) :
    (∀ lam ∈ Subring.center R,
      IsDiscreteDarboux
        (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
        (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam)
        (fun n m ↦ ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam)
        (fun n m ↦ ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam)
        (fun n m ↦ ayDarbouxB2 eps (ptilde n m) (q n m) lam)) ↔
      IsAYBaecklund2 a b eps p q ptilde qtilde := by
  simp only [isDiscreteDarboux_iff, shiftS_apply, shiftT_apply]
  rw [isAYBaecklund2_iff]
  constructor
  · intro h
    exact ⟨fun n m ↦ (ayDarbouxB2_intertwine_iff_isAYBaecklundStep2 (ha n) heps (hinvS n m)).mp
        fun lam hlam ↦ (h lam hlam).1 n m,
      fun n m ↦ (ayDarbouxB2_intertwine_iff_isAYBaecklundStep2 (hb m) heps (hinvT n m)).mp
        fun lam hlam ↦ (h lam hlam).2 n m⟩
  · rintro ⟨hS, hT⟩ lam hlam
    exact ⟨fun n m ↦ (ayDarbouxB2_intertwine_iff_isAYBaecklundStep2 (ha n) heps (hinvS n m)).mpr
        (hS n m) lam hlam,
      fun n m ↦ (ayDarbouxB2_intertwine_iff_isAYBaecklundStep2 (hb m) heps (hinvT n m)).mpr
        (hT n m) lam hlam⟩

private lemma finrank_span_diag_eq_one_iff {R : Type*} [DivisionRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) :
    Module.finrank R (Submodule.span R (Set.range M)) = 1 ↔
      (M 0 0 ≠ 0 ∧ M 1 1 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 ≠ 0) := by
  have hspan : Submodule.span R (Set.range M) = (R ∙ M 0) ⊔ (R ∙ M 1) := by
    have hrange : Set.range M = insert (M 0) {M 1} := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hrange, Submodule.span_insert]
  rw [hspan]
  have hr0_ne : M 0 ≠ 0 ↔ M 0 0 ≠ 0 := by
    constructor
    · intro h ha
      apply h
      ext j
      fin_cases j <;> simp [ha, h01]
    · intro ha h
      apply ha
      simpa using congrFun h 0
  have hr1_ne : M 1 ≠ 0 ↔ M 1 1 ≠ 0 := by
    constructor
    · intro h hd
      apply h
      ext j
      fin_cases j <;> simp [hd, h10]
    · intro hd h
      apply hd
      simpa using congrFun h 1
  by_cases ha : M 0 0 = 0 <;> by_cases hd : M 1 1 = 0
  · have hr0 : M 0 = 0 := not_not.mp (hr0_ne.not.mpr (not_not.mpr ha))
    have hr1 : M 1 = 0 := not_not.mp (hr1_ne.not.mpr (not_not.mpr hd))
    rw [hr0, hr1, Submodule.span_zero_singleton, sup_idem, finrank_bot]
    simp
  · have hr0 : M 0 = 0 := not_not.mp (hr0_ne.not.mpr (not_not.mpr ha))
    have hr1 : M 1 ≠ 0 := hr1_ne.mpr hd
    rw [hr0, Submodule.span_zero_singleton, bot_sup_eq, finrank_span_singleton hr1]
    simp [hd]
  · have hr0 : M 0 ≠ 0 := hr0_ne.mpr ha
    have hr1 : M 1 = 0 := not_not.mp (hr1_ne.not.mpr (not_not.mpr hd))
    rw [hr1, Submodule.span_zero_singleton, sup_bot_eq, finrank_span_singleton hr0]
    simp [ha]
  · have hli : LinearIndependent R (fun i : Fin 2 ↦ M i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, h01, h10, mul_zero, add_zero, zero_add] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right ha
      · exact (mul_eq_zero.mp h1).resolve_right hd
    have hcard : Module.finrank R ((R ∙ M 0) ⊔ (R ∙ M 1) : Submodule R (Fin 2 → R)) = 2 := by
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hcard]
    simp [ha, hd]

/-- Proposition 4 (general rank-1 linear Darboux classification on $\mathbb{Z} \times \mathbb{Z}$,
`BM`, `gen-BT-sys`, `BT-AY-10`, `BT-AY-01`): over a division ring $R$ with $2 \ne 0$, any
lattice linear Darboux ansatz $\mathrm{B}(n, m; \lambda) = \lambda \mathrm{B}^{(1)}(n, m) +
\mathrm{B}^{(0)}(n, m)$ with $\mathrm{rank}_R(\mathrm{B}^{(1)}(0, 0)) = 1$ intertwining the
Adler–Yamilov Lax pair across $\mathbb{Z}^2$ falls into Case 1 ($\alpha \ne 0, \delta = 0$) or
Case 2 ($\alpha = 0, \delta \ne 0$), and under nonvanishing gauge scalar and constant-integration
parameters normalizes to `IsAYBaecklund1` or `IsAYBaecklund2`. -/
theorem ayGenLinearDarbouxB_lattice_rankOne_classification {R : Type*} [DivisionRing R]
    {B1 B0 : ℤ → ℤ → Matrix (Fin 2) (Fin 2) R} {a b : ℤ → R} {p q ptilde qtilde : ℤ → ℤ → R}
    (h2 : (2 : R) ≠ 0)
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (hS : ∀ n m : ℤ, ∀ lam ∈ Subring.center R,
      ayGenLinearDarbouxB (B1 (n + 1) m) (B0 (n + 1) m) lam *
          ayLaxMat (p n m) (q (n + 1) m) (a n) lam =
        ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam *
          ayGenLinearDarbouxB (B1 n m) (B0 n m) lam)
    (hT : ∀ n m : ℤ, ∀ lam ∈ Subring.center R,
      ayGenLinearDarbouxB (B1 n (m + 1)) (B0 n (m + 1)) lam *
          ayLaxMat (p n m) (q n (m + 1)) (b m) lam =
        ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam *
          ayGenLinearDarbouxB (B1 n m) (B0 n m) lam)
    (hrank : Module.finrank R (Submodule.span R (Set.range (B1 0 0))) = 1) :
    let alpha := B1 0 0 0 0
    let delta := B1 0 0 1 1
    (alpha ≠ 0 ∧ delta = 0 ∧
      (∀ n m : ℤ, B1 n m 0 0 = alpha ∧ B1 n m 0 1 = 0 ∧ B1 n m 1 0 = 0 ∧ B1 n m 1 1 = 0) ∧
      (∀ n m : ℤ, B0 n m 0 1 = alpha * p n m) ∧
      (∀ n m : ℤ, B0 n m 1 0 = qtilde n m * alpha) ∧
      (∀ n m : ℤ, B0 n m 1 1 = B0 0 0 1 1) ∧
      (B0 0 0 1 1 ≠ 0 →
        let Delta := B0 0 0 1 1
        let A' : ℤ → ℤ → R := fun n m ↦ alpha⁻¹ * B0 n m 0 0
        let ptilde' : ℤ → ℤ → R := fun n m ↦ alpha⁻¹ * ptilde n m * Delta
        let qtilde' : ℤ → ℤ → R := fun n m ↦ Delta⁻¹ * qtilde n m * alpha
        IsAYPotentialBT1Lattice a b A' p q ptilde' qtilde' ∧
          ∀ eps : R, eps ∈ Subring.center R →
            (∀ n m : ℤ, A' n m = p n m * qtilde' n m + eps) →
            (∀ n m : ℤ, qtilde' (n + 1) m * p n m + 1 ≠ 0) →
            (∀ n m : ℤ, qtilde' n (m + 1) * p n m + 1 ≠ 0) →
            IsAYBaecklund1 a b eps p q ptilde' qtilde')) ∨
    (alpha = 0 ∧ delta ≠ 0 ∧
      (∀ n m : ℤ, B1 n m 0 0 = 0 ∧ B1 n m 0 1 = 0 ∧ B1 n m 1 0 = 0 ∧ B1 n m 1 1 = delta) ∧
      (∀ n m : ℤ, B0 n m 0 0 = B0 0 0 0 0) ∧
      (∀ n m : ℤ, B0 n m 0 1 = -ptilde n m * delta) ∧
      (∀ n m : ℤ, B0 n m 1 0 = -delta * q n m) ∧
      (B0 0 0 0 0 ≠ 0 →
        let A0 := B0 0 0 0 0
        let Delta' : ℤ → ℤ → R := fun n m ↦ delta⁻¹ * B0 n m 1 1
        let ptilde' : ℤ → ℤ → R := fun n m ↦ A0⁻¹ * ptilde n m * delta
        let qtilde' : ℤ → ℤ → R := fun n m ↦ delta⁻¹ * qtilde n m * A0
        IsAYPotentialBT2Lattice a b Delta' p q ptilde' qtilde' ∧
          ∀ eps : R, eps ∈ Subring.center R →
            (∀ n m : ℤ, Delta' n m = q n m * ptilde' n m + eps) →
            (∀ n m : ℤ, 1 + ptilde' n m * q (n + 1) m ≠ 0) →
            (∀ n m : ℤ, 1 + ptilde' n m * q n (m + 1) ≠ 0) →
            IsAYBaecklund2 a b eps p q ptilde' qtilde')) := by
  dsimp only
  have h2reg : IsLeftRegular (2 : R) := fun _ _ hxy ↦ mul_left_cancel₀ h2 hxy
  obtain ⟨hbeta, hgamma, halpha_eq, hdelta_eq, hsysS, hsysT⟩ :=
    ayGenLinearDarbouxB_lattice_diag_and_const h2reg ha hb hS hT
  rw [finrank_span_diag_eq_one_iff (B1 0 0) (hbeta 0 0) (hgamma 0 0)] at hrank
  rcases hrank with ⟨halpha, hdelta⟩ | ⟨halpha, hdelta⟩
  · left
    have hB1 : ∀ n m : ℤ,
        B1 n m 0 0 = B1 0 0 0 0 ∧ B1 n m 0 1 = 0 ∧ B1 n m 1 0 = 0 ∧ B1 n m 1 1 = 0 :=
      fun n m ↦ ⟨halpha_eq n m, hbeta n m, hgamma n m, (hdelta_eq n m).trans hdelta⟩
    have hnormS (n m : ℤ) :=
      isAYGenDarbouxSys_branch1_normalize (p10 := p (n + 1) m) (qtilde := qtilde n m)
        (ha n) halpha (hdelta ▸ hsysS n m)
    have hnormT (n m : ℤ) :=
      isAYGenDarbouxSys_branch1_normalize (p10 := p n (m + 1)) (qtilde := qtilde n m)
        (hb m) halpha (hdelta ▸ hsysT n m)
    have hB01 : ∀ n m : ℤ, B0 n m 0 1 = B1 0 0 0 0 * p n m := fun n m ↦ (hnormS n m).2.1
    have hG10 : ∀ n m : ℤ, B0 n m 1 0 = qtilde n m * B1 0 0 0 0 := fun n m ↦ by
      have h := (hnormS (n - 1) m).2.2.1
      rwa [sub_add_cancel] at h
    have hD_const : ∀ n m : ℤ, B0 n m 1 1 = B0 0 0 1 1 :=
      lattice_const_of_diff_zero
        (fun n m ↦ by rw [diffS_apply]; exact sub_eq_zero.mpr (hnormS n m).2.2.2.1)
        (fun n m ↦ by rw [diffT_apply]; exact sub_eq_zero.mpr (hnormT n m).2.2.2.1)
    refine ⟨halpha, hdelta, hB1, hB01, hG10, hD_const, fun hD0 ↦ ?_⟩
    have hpot : IsAYPotentialBT1Lattice a b (fun n m ↦ (B1 0 0 0 0)⁻¹ * B0 n m 0 0) p q
        (fun n m ↦ (B1 0 0 0 0)⁻¹ * ptilde n m * B0 0 0 1 1)
        (fun n m ↦ (B0 0 0 1 1)⁻¹ * qtilde n m * B1 0 0 0 0) := by
      refine ⟨fun n m ↦ ?_, fun n m ↦ ?_⟩
      · have h := (hnormS n m).2.2.2.2 ((hD_const n m).symm ▸ hD0) (hB01 (n + 1) m) (hG10 n m)
        rwa [hD_const n m] at h
      · have h := (hnormT n m).2.2.2.2 ((hD_const n m).symm ▸ hD0) (hB01 n (m + 1)) (hG10 n m)
        rwa [hD_const n m] at h
    refine ⟨hpot, fun eps heps hA_eq hinvS hinvT ↦ ?_⟩
    have hpot' : IsAYPotentialBT1Lattice a b
        (fun n m ↦ p n m * ((B0 0 0 1 1)⁻¹ * qtilde n m * B1 0 0 0 0) + eps) p q
        (fun n m ↦ (B1 0 0 0 0)⁻¹ * ptilde n m * B0 0 0 1 1)
        (fun n m ↦ (B0 0 0 1 1)⁻¹ * qtilde n m * B1 0 0 0 0) := by
      have hfun : (fun n m ↦ (B1 0 0 0 0)⁻¹ * B0 n m 0 0) =
          (fun n m ↦ p n m * ((B0 0 0 1 1)⁻¹ * qtilde n m * B1 0 0 0 0) + eps) :=
        funext fun n ↦ funext fun m ↦ hA_eq n m
      rwa [← hfun]
    exact (isAYPotentialBT1Lattice_iff_isAYBaecklund1 ha hb heps hinvS hinvT).mp hpot'
  · right
    have hB1 : ∀ n m : ℤ,
        B1 n m 0 0 = 0 ∧ B1 n m 0 1 = 0 ∧ B1 n m 1 0 = 0 ∧ B1 n m 1 1 = B1 0 0 1 1 :=
      fun n m ↦ ⟨(halpha_eq n m).trans halpha, hbeta n m, hgamma n m, hdelta_eq n m⟩
    have hnormS (n m : ℤ) :=
      isAYGenDarbouxSys_branch2_normalize (q := q n m) (ptilde10 := ptilde (n + 1) m)
        (ha n) hdelta (halpha ▸ hsysS n m)
    have hnormT (n m : ℤ) :=
      isAYGenDarbouxSys_branch2_normalize (q := q n m) (ptilde10 := ptilde n (m + 1))
        (hb m) hdelta (halpha ▸ hsysT n m)
    have hA_const : ∀ n m : ℤ, B0 n m 0 0 = B0 0 0 0 0 :=
      lattice_const_of_diff_zero
        (fun n m ↦ by rw [diffS_apply]; exact sub_eq_zero.mpr (hnormS n m).2.1)
        (fun n m ↦ by rw [diffT_apply]; exact sub_eq_zero.mpr (hnormT n m).2.1)
    have hB01 : ∀ n m : ℤ, B0 n m 0 1 = -ptilde n m * B1 0 0 1 1 := fun n m ↦ (hnormS n m).2.2.1
    have hG10 : ∀ n m : ℤ, B0 n m 1 0 = -B1 0 0 1 1 * q n m := fun n m ↦ by
      have h := (hnormS (n - 1) m).2.2.2.1
      rwa [sub_add_cancel] at h
    refine ⟨halpha, hdelta, hB1, hA_const, hB01, hG10, fun hA0 ↦ ?_⟩
    have hpot : IsAYPotentialBT2Lattice a b (fun n m ↦ (B1 0 0 1 1)⁻¹ * B0 n m 1 1) p q
        (fun n m ↦ (B0 0 0 0 0)⁻¹ * ptilde n m * B1 0 0 1 1)
        (fun n m ↦ (B1 0 0 1 1)⁻¹ * qtilde n m * B0 0 0 0 0) := by
      refine ⟨fun n m ↦ ?_, fun n m ↦ ?_⟩
      · have h := (hnormS n m).2.2.2.2 ((hA_const n m).symm ▸ hA0) (hB01 (n + 1) m) (hG10 n m)
        rwa [hA_const n m] at h
      · have h := (hnormT n m).2.2.2.2 ((hA_const n m).symm ▸ hA0) (hB01 n (m + 1)) (hG10 n m)
        rwa [hA_const n m] at h
    refine ⟨hpot, fun eps heps hD_eq hinvS hinvT ↦ ?_⟩
    have hpot' : IsAYPotentialBT2Lattice a b
        (fun n m ↦ q n m * ((B0 0 0 0 0)⁻¹ * ptilde n m * B1 0 0 1 1) + eps) p q
        (fun n m ↦ (B0 0 0 0 0)⁻¹ * ptilde n m * B1 0 0 1 1)
        (fun n m ↦ (B1 0 0 1 1)⁻¹ * qtilde n m * B0 0 0 0 0) := by
      have hfun : (fun n m ↦ (B1 0 0 1 1)⁻¹ * B0 n m 1 1) =
          (fun n m ↦ q n m * ((B0 0 0 0 0)⁻¹ * ptilde n m * B1 0 0 1 1) + eps) :=
        funext fun n ↦ funext fun m ↦ hD_eq n m
      rwa [← hfun]
    exact (isAYPotentialBT2Lattice_iff_isAYBaecklund2 ha hb heps hinvS hinvT).mp hpot'

/-- Any solution of `IsAYBaecklund1` defines a discrete Darboux transformation
`IsDiscreteDarboux` for the Adler–Yamilov Lax pair via `ayDarbouxB1`. -/
theorem isDiscreteDarboux_ayDarbouxB1_of_isAYBaecklund1 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps lam : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R) (hlam : lam ∈ Subring.center R)
    (hinvS : ∀ n m : ℤ, qtilde (n + 1) m * p n m + 1 ≠ 0)
    (hinvT : ∀ n m : ℤ, qtilde n (m + 1) * p n m + 1 ≠ 0)
    (hBT : IsAYBaecklund1 a b eps p q ptilde qtilde) :
    IsDiscreteDarboux
      (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam)
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam)
      (fun n m ↦ ayDarbouxB1 eps (p n m) (qtilde n m) lam) :=
  (ayDarbouxB1_lattice_intertwine_iff_isAYBaecklund1 ha hb heps hinvS hinvT).mpr hBT lam hlam

/-- `IsAYBaecklund1` preserves discrete Lax compatibility of the noncommutative Adler–Yamilov
Lax pair at any central spectral parameter $\lambda \in C(R)$ with $\lambda + \epsilon \ne 0$. -/
theorem isDiscreteLaxCompatible_iff_of_isAYBaecklund1 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps lam : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R) (hlam : lam ∈ Subring.center R) (hunit : lam + eps ≠ 0)
    (hinvS : ∀ n m : ℤ, qtilde (n + 1) m * p n m + 1 ≠ 0)
    (hinvT : ∀ n m : ℤ, qtilde n (m + 1) * p n m + 1 ≠ 0)
    (hBT : IsAYBaecklund1 a b eps p q ptilde qtilde) :
    IsDiscreteLaxCompatible
      (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam) ↔
    IsDiscreteLaxCompatible
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam) :=
  isDiscreteLaxCompatible_iff_of_isDiscreteDarboux
    (isDiscreteDarboux_ayDarbouxB1_of_isAYBaecklund1 ha hb heps hlam hinvS hinvT hBT)
    (fun _ _ ↦ isUnit_ayDarbouxB1 hunit)

/-- Any solution of `IsAYBaecklund2` defines a discrete Darboux transformation
`IsDiscreteDarboux` for the Adler–Yamilov Lax pair via `ayDarbouxB2`. -/
theorem isDiscreteDarboux_ayDarbouxB2_of_isAYBaecklund2 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps lam : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R) (hlam : lam ∈ Subring.center R)
    (hinvS : ∀ n m : ℤ, 1 + ptilde n m * q (n + 1) m ≠ 0)
    (hinvT : ∀ n m : ℤ, 1 + ptilde n m * q n (m + 1) ≠ 0)
    (hBT : IsAYBaecklund2 a b eps p q ptilde qtilde) :
    IsDiscreteDarboux
      (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam)
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam)
      (fun n m ↦ ayDarbouxB2 eps (ptilde n m) (q n m) lam) :=
  (ayDarbouxB2_lattice_intertwine_iff_isAYBaecklund2 ha hb heps hinvS hinvT).mpr hBT lam hlam

/-- `IsAYBaecklund2` preserves discrete Lax compatibility of the noncommutative Adler–Yamilov
Lax pair at any central spectral parameter $\lambda \in C(R)$ with $\lambda + \epsilon \ne 0$. -/
theorem isDiscreteLaxCompatible_iff_of_isAYBaecklund2 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps lam : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R) (hlam : lam ∈ Subring.center R) (hunit : lam + eps ≠ 0)
    (hinvS : ∀ n m : ℤ, 1 + ptilde n m * q (n + 1) m ≠ 0)
    (hinvT : ∀ n m : ℤ, 1 + ptilde n m * q n (m + 1) ≠ 0)
    (hBT : IsAYBaecklund2 a b eps p q ptilde qtilde) :
    IsDiscreteLaxCompatible
      (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam) ↔
    IsDiscreteLaxCompatible
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde (n + 1) m) (a n) lam)
      (fun n m ↦ ayLaxMat (ptilde n m) (qtilde n (m + 1)) (b m) lam) :=
  isDiscreteLaxCompatible_iff_of_isDiscreteDarboux
    (isDiscreteDarboux_ayDarbouxB2_of_isAYBaecklund2 ha hb heps hlam hinvS hinvT hBT)
    (fun _ _ ↦ isUnit_ayDarbouxB2 hunit)

end Proposition4

/-! ### 4. Auto-Bäcklund Theorems for the Noncommutative Adler–Yamilov System -/

section AutoBaecklundTheorems

/-- Auto-Bäcklund invariance of the noncommutative Adler–Yamilov system under Case 1
(`BT-AY-10`, Proposition 4): when $(p, q)$ and $(\tilde{p}, \tilde{q})$ are related by
`IsAYBaecklund1` and the four resolvent denominators are invertible, $(p, q)$ solves
`IsAdlerYamilovSystem a b` if and only if $(\tilde{p}, \tilde{q})$ does. -/
theorem isAdlerYamilovSystem_iff_of_isAYBaecklund1 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hinvTilde : ∀ n m : ℤ, 1 + ptilde n m * qtilde (n + 1) (m + 1) ≠ 0)
    (hinvS : ∀ n m : ℤ, qtilde (n + 1) m * p n m + 1 ≠ 0)
    (hinvT : ∀ n m : ℤ, qtilde n (m + 1) * p n m + 1 ≠ 0)
    (hBT : IsAYBaecklund1 a b eps p q ptilde qtilde) :
    IsAdlerYamilovSystem a b p q ↔ IsAdlerYamilovSystem a b ptilde qtilde := by
  classical
  let lam : R := if eps = 0 then 1 else 0
  have hlam : lam ∈ Subring.center R := by
    dsimp [lam]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have hunit : lam + eps ≠ 0 := by
    dsimp [lam]
    by_cases h : eps = 0
    · simp [h]
    · simp [h]
  rw [isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single ha hb hinv hlam,
    isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single ha hb hinvTilde hlam]
  exact isDiscreteLaxCompatible_iff_of_isAYBaecklund1 ha hb heps hlam hunit hinvS hinvT hBT

/-- Reformulation of `isAdlerYamilovSystem_iff_of_isAYBaecklund1` as an
`IsDiscreteAutoBaecklund` relation (Definition 4) on pairs of lattice fields. -/
theorem isDiscreteAutoBaecklund_ay_of_isAYBaecklund1 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R) :
    IsDiscreteAutoBaecklund
      (fun u : (ℤ → ℤ → R) × (ℤ → ℤ → R) ↦ IsAdlerYamilovSystem a b u.1 u.2)
      (fun u v : (ℤ → ℤ → R) × (ℤ → ℤ → R) ↦
        (∀ n m : ℤ, 1 + u.1 n m * u.2 (n + 1) (m + 1) ≠ 0) ∧
          (∀ n m : ℤ, 1 + v.1 n m * v.2 (n + 1) (m + 1) ≠ 0) ∧
          (∀ n m : ℤ, v.2 (n + 1) m * u.1 n m + 1 ≠ 0) ∧
          (∀ n m : ℤ, v.2 n (m + 1) * u.1 n m + 1 ≠ 0) ∧
          IsAYBaecklund1 a b eps u.1 u.2 v.1 v.2) := by
  rw [isDiscreteAutoBaecklund_iff]
  rintro ⟨p, q⟩ ⟨ptilde, qtilde⟩ ⟨hinv, hinvTilde, hinvS, hinvT, hBT⟩
  exact isAdlerYamilovSystem_iff_of_isAYBaecklund1 ha hb heps hinv hinvTilde hinvS hinvT hBT

/-- Auto-Bäcklund invariance of the noncommutative Adler–Yamilov system under Case 2
(`BT-AY-01`, Proposition 4): when $(p, q)$ and $(\tilde{p}, \tilde{q})$ are related by
`IsAYBaecklund2` and the four resolvent denominators are invertible, $(p, q)$ solves
`IsAdlerYamilovSystem a b` if and only if $(\tilde{p}, \tilde{q})$ does. -/
theorem isAdlerYamilovSystem_iff_of_isAYBaecklund2 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R} {p q ptilde qtilde : ℤ → ℤ → R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R)
    (hinv : ∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0)
    (hinvTilde : ∀ n m : ℤ, 1 + ptilde n m * qtilde (n + 1) (m + 1) ≠ 0)
    (hinvS : ∀ n m : ℤ, 1 + ptilde n m * q (n + 1) m ≠ 0)
    (hinvT : ∀ n m : ℤ, 1 + ptilde n m * q n (m + 1) ≠ 0)
    (hBT : IsAYBaecklund2 a b eps p q ptilde qtilde) :
    IsAdlerYamilovSystem a b p q ↔ IsAdlerYamilovSystem a b ptilde qtilde := by
  classical
  let lam : R := if eps = 0 then 1 else 0
  have hlam : lam ∈ Subring.center R := by
    dsimp [lam]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have hunit : lam + eps ≠ 0 := by
    dsimp [lam]
    by_cases h : eps = 0
    · simp [h]
    · simp [h]
  rw [isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single ha hb hinv hlam,
    isAdlerYamilovSystem_iff_isDiscreteLaxCompatible_single ha hb hinvTilde hlam]
  exact isDiscreteLaxCompatible_iff_of_isAYBaecklund2 ha hb heps hlam hunit hinvS hinvT hBT

/-- Reformulation of `isAdlerYamilovSystem_iff_of_isAYBaecklund2` as an
`IsDiscreteAutoBaecklund` relation (Definition 4) on pairs of lattice fields. -/
theorem isDiscreteAutoBaecklund_ay_of_isAYBaecklund2 {R : Type*} [DivisionRing R]
    {a b : ℤ → R} {eps : R}
    (ha : ∀ n : ℤ, a n ∈ Subring.center R) (hb : ∀ m : ℤ, b m ∈ Subring.center R)
    (heps : eps ∈ Subring.center R) :
    IsDiscreteAutoBaecklund
      (fun u : (ℤ → ℤ → R) × (ℤ → ℤ → R) ↦ IsAdlerYamilovSystem a b u.1 u.2)
      (fun u v : (ℤ → ℤ → R) × (ℤ → ℤ → R) ↦
        (∀ n m : ℤ, 1 + u.1 n m * u.2 (n + 1) (m + 1) ≠ 0) ∧
          (∀ n m : ℤ, 1 + v.1 n m * v.2 (n + 1) (m + 1) ≠ 0) ∧
          (∀ n m : ℤ, 1 + v.1 n m * u.2 (n + 1) m ≠ 0) ∧
          (∀ n m : ℤ, 1 + v.1 n m * u.2 n (m + 1) ≠ 0) ∧
          IsAYBaecklund2 a b eps u.1 u.2 v.1 v.2) := by
  rw [isDiscreteAutoBaecklund_iff]
  rintro ⟨p, q⟩ ⟨ptilde, qtilde⟩ ⟨hinv, hinvTilde, hinvS, hinvT, hBT⟩
  exact isAdlerYamilovSystem_iff_of_isAYBaecklund2 ha hb heps hinv hinvTilde hinvS hinvT hBT

end AutoBaecklundTheorems

/-! ### 5. Commutative Reduction and Concrete `Quaternion ℝ` Witnesses -/

section CommutativeAndQuaternionWitnesses

/-- Commutative reduction of `IsAYBaecklundStep1` (Section 5, Remark, line 847): when $p$ and
$\tilde{q}_{\text{shift}}$ commute, the resolvent $(\tilde{q}_{\text{shift}} p + 1)^{-1}$
commutes with $p$ and $\tilde{q}_{\text{shift}}$. -/
theorem isAYBaecklundStep1_comm_iff {R : Type*} [DivisionRing R]
    {c eps p pShift qShift ptilde qtilde qtildeShift : R}
    (hcomm : p * qtildeShift = qtildeShift * p) :
    IsAYBaecklundStep1 c eps p pShift qShift ptilde qtilde qtildeShift ↔
      pShift = ptilde + (c - eps) * (qtildeShift * p + 1)⁻¹ * p ∧
        qShift = qtilde - (c - eps) * qtildeShift * (qtildeShift * p + 1)⁻¹ := by
  rw [isAYBaecklundStep1_iff]
  have hp : p * (qtildeShift * p + 1)⁻¹ = (qtildeShift * p + 1)⁻¹ * p := by
    rw [mul_add_one_inv, hcomm]
  have hq : (qtildeShift * p + 1)⁻¹ * qtildeShift = qtildeShift * (qtildeShift * p + 1)⁻¹ := by
    rw [← mul_add_one_inv, hcomm]
  simp only [mul_assoc, hp, hq]

/-- Commutative reduction of `IsAYBaecklundStep2` (Section 5, Remark, line 847): when $\tilde{p}$
and $q_{\text{shift}}$ commute, the resolvent $(1 + \tilde{p} q_{\text{shift}})^{-1}$ commutes
with $\tilde{p}$ and $q_{\text{shift}}$. -/
theorem isAYBaecklundStep2_comm_iff {R : Type*} [DivisionRing R]
    {c eps p q qShift ptilde ptildeShift qtildeShift : R}
    (hcomm : ptilde * qShift = qShift * ptilde) :
    IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift ↔
      ptildeShift = p + (c - eps) * ptilde * (1 + ptilde * qShift)⁻¹ ∧
        qtildeShift = q - (c - eps) * (1 + ptilde * qShift)⁻¹ * qShift := by
  rw [isAYBaecklundStep2_iff]
  have hp : (1 + ptilde * qShift)⁻¹ * ptilde = ptilde * (1 + ptilde * qShift)⁻¹ := by
    rw [← mul_one_add_mul_inv, hcomm]
  have hq : qShift * (1 + ptilde * qShift)⁻¹ = (1 + ptilde * qShift)⁻¹ * qShift := by
    rw [mul_one_add_mul_inv, hcomm]
  simp only [mul_assoc, hp, hq]

/-- Concrete non-vacuity witness for the Case 1 Bäcklund step `IsAYBaecklundStep1` on the
noncommutative division ring `Quaternion ℝ` with noncommuting fields $p q_{\text{shift}} \ne
q_{\text{shift}} p$ and distinct Bäcklund parameter $c \ne \epsilon$. -/
theorem exists_noncomm_quaternion_isAYBaecklundStep1 :
    ∃ c eps p pShift qShift ptilde qtilde qtildeShift : Quaternion ℝ,
      c ∈ Subring.center (Quaternion ℝ) ∧ eps ∈ Subring.center (Quaternion ℝ) ∧
        c ≠ eps ∧ qtildeShift * p + 1 ≠ 0 ∧ p * qShift ≠ qShift * p ∧
        IsAYBaecklundStep1 c eps p pShift qShift ptilde qtilde qtildeShift := by
  refine ⟨1, 0, quatI, quatJ + quatI, quatJ, quatJ, quatJ, 0,
    Subring.one_mem _, Subring.zero_mem _, one_ne_zero, by simp,
    quatI_mul_quatJ_ne_quatJ_mul_quatI, ?_⟩
  rw [isAYBaecklundStep1_iff]
  exact ⟨by simp [add_comm], by simp⟩

/-- Concrete non-vacuity witness for the Case 2 Bäcklund step `IsAYBaecklundStep2` on the
noncommutative division ring `Quaternion ℝ` with noncommuting fields $p q \ne q p$ and distinct
Bäcklund parameter $c \ne \epsilon$. -/
theorem exists_noncomm_quaternion_isAYBaecklundStep2 :
    ∃ c eps p q qShift ptilde ptildeShift qtildeShift : Quaternion ℝ,
      c ∈ Subring.center (Quaternion ℝ) ∧ eps ∈ Subring.center (Quaternion ℝ) ∧
        c ≠ eps ∧ 1 + ptilde * qShift ≠ 0 ∧ p * q ≠ q * p ∧
        IsAYBaecklundStep2 c eps p q qShift ptilde ptildeShift qtildeShift := by
  refine ⟨1, 0, quatI, quatJ, 0, quatJ, quatI + quatJ, quatJ,
    Subring.one_mem _, Subring.zero_mem _, one_ne_zero, by simp,
    quatI_mul_quatJ_ne_quatJ_mul_quatI, ?_⟩
  rw [isAYBaecklundStep2_iff]
  exact ⟨by simp, by simp⟩

/-- Concrete non-vacuity witness for discrete Lax compatibility `IsDiscreteLaxCompatible` of the
noncommutative Adler–Yamilov Lax pair on `Quaternion ℝ` with genuinely noncommuting lattice fields
$p(n, m) q(n, m) \ne q(n, m) p(n, m)$. -/
theorem exists_noncomm_quaternion_ayLaxMat_compat :
    ∃ (a b : ℤ → Quaternion ℝ) (p q : ℤ → ℤ → Quaternion ℝ),
      (∀ n : ℤ, a n ∈ Subring.center (Quaternion ℝ)) ∧
        (∀ m : ℤ, b m ∈ Subring.center (Quaternion ℝ)) ∧
        (∀ n m : ℤ, p n m * q n m ≠ q n m * p n m) ∧
        ∀ lam : Quaternion ℝ,
          IsDiscreteLaxCompatible
            (fun n m ↦ ayLaxMat (p n m) (q (n + 1) m) (a n) lam)
            (fun n m ↦ ayLaxMat (p n m) (q n (m + 1)) (b m) lam) :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ quatI, fun _ _ ↦ quatJ,
    fun _ ↦ Subring.one_mem _, fun _ ↦ Subring.one_mem _,
    fun _ _ ↦ quatI_mul_quatJ_ne_quatJ_mul_quatI,
    fun _ ↦ (isDiscreteLaxCompatible_iff _ _).mpr fun _ _ ↦ by
      simp only [shiftT_apply, shiftS_apply]⟩

private lemma quat_four : (4 : Quaternion ℝ) = ⟨4, 0, 0, 0⟩ := by
  have h2 : (2 : Quaternion ℝ) = ⟨2, 0, 0, 0⟩ := by
    rw [← one_add_one_eq_two]; ext <;> simp; norm_num
  rw [show (4 : Quaternion ℝ) = 2 + 2 by norm_num, h2]; ext <;> simp; norm_num

private lemma quat_four_center : (4 : Quaternion ℝ) ∈ Subring.center (Quaternion ℝ) :=
  Subring.mem_center_iff.mpr fun _ ↦ by noncomm_ring

private lemma quat_ne_zero_of_re {x : Quaternion ℝ} (hx : x.re ≠ 0) : x ≠ 0 := fun h ↦ by
  rw [h] at hx; exact hx rfl

private lemma quat_not_comm_of_imK {x y : Quaternion ℝ} (h : (x * y).imK ≠ (y * x).imK) :
    x * y ≠ y * x := fun hxy ↦ h (congrArg QuaternionAlgebra.imK hxy)

private lemma quat_four_mul_sub_k_inv :
    (4 : Quaternion ℝ) * (⟨1, 0, 0, -1⟩ : Quaternion ℝ)⁻¹ = ⟨2, 0, 0, 2⟩ := by
  have hne : (⟨1, 0, 0, -1⟩ : Quaternion ℝ) ≠ 0 := quat_ne_zero_of_re (by simp)
  rw [← mul_inv_cancel_right₀ hne (⟨2, 0, 0, 2⟩ : Quaternion ℝ)]
  congr 1
  rw [quat_four]
  ext <;> simp
  norm_num

private lemma quat_four_mul_add_k_inv :
    (4 : Quaternion ℝ) * (⟨1, 0, 0, 1⟩ : Quaternion ℝ)⁻¹ = ⟨2, 0, 0, -2⟩ := by
  have hne : (⟨1, 0, 0, 1⟩ : Quaternion ℝ) ≠ 0 := quat_ne_zero_of_re (by simp)
  rw [← mul_inv_cancel_right₀ hne (⟨2, 0, 0, -2⟩ : Quaternion ℝ)]
  congr 1
  rw [quat_four]
  ext <;> simp
  norm_num

/-- Full-lattice non-vacuity witness for Case 1 (`IsAYBaecklund1`) on $\mathbb{Z} \times \mathbb{Z}$
over `Quaternion ℝ`: genuinely noncommuting solutions $(p, q)$ and $(\tilde{p}, \tilde{q})$ of
`IsAdlerYamilovSystem` related by `IsAYBaecklund1` with $a(n) \ne \epsilon$ and all four
resolvent denominators nonvanishing. -/
theorem exists_noncomm_quaternion_isAYBaecklund1 :
    ∃ (a b : ℤ → Quaternion ℝ) (eps : Quaternion ℝ) (p q ptilde qtilde : ℤ → ℤ → Quaternion ℝ),
      (∀ n : ℤ, a n ∈ Subring.center (Quaternion ℝ)) ∧
        (∀ m : ℤ, b m ∈ Subring.center (Quaternion ℝ)) ∧
        eps ∈ Subring.center (Quaternion ℝ) ∧
        a 0 ≠ eps ∧
        (∀ n m : ℤ, p n m * q n m ≠ q n m * p n m) ∧
        (∀ n m : ℤ, ptilde n m * qtilde n m ≠ qtilde n m * ptilde n m) ∧
        (∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) ∧
        (∀ n m : ℤ, 1 + ptilde n m * qtilde (n + 1) (m + 1) ≠ 0) ∧
        (∀ n m : ℤ, qtilde (n + 1) m * p n m + 1 ≠ 0) ∧
        (∀ n m : ℤ, qtilde n (m + 1) * p n m + 1 ≠ 0) ∧
        IsAdlerYamilovSystem a b p q ∧
        IsAdlerYamilovSystem a b ptilde qtilde ∧
        IsAYBaecklund1 a b eps p q ptilde qtilde := by
  let p0 : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q0 : Quaternion ℝ := ⟨0, 2, -1, 0⟩
  let pt0 : Quaternion ℝ := ⟨0, -1, 2, 0⟩
  let qt0 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hu : qt0 * p0 + 1 = ⟨1, 0, 0, -1⟩ := by ext <;> simp [p0, qt0]
  have hstep : IsAYBaecklundStep1 4 0 p0 p0 q0 pt0 qt0 qt0 := by
    rw [isAYBaecklundStep1_iff, sub_zero, mem_center_comm quat_four_center p0, mul_assoc, hu,
      quat_four_mul_sub_k_inv]
    refine ⟨?_, ?_⟩
    · ext <;> simp [p0, pt0]
      norm_num
    · ext <;> simp [q0, qt0]
      norm_num
  refine ⟨fun _ ↦ 4, fun _ ↦ 4, 0, fun _ _ ↦ p0, fun _ _ ↦ q0,
    fun _ _ ↦ pt0, fun _ _ ↦ qt0,
    fun _ ↦ quat_four_center, fun _ ↦ quat_four_center, Subring.zero_mem _,
    quat_ne_zero_of_re (by rw [quat_four]; norm_num),
    fun _ _ ↦ quat_not_comm_of_imK (by simp [p0, q0]; norm_num),
    fun _ _ ↦ quat_not_comm_of_imK (by simp [pt0, qt0]; norm_num),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [p0, q0]; norm_num),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [pt0, qt0]; norm_num),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [p0, qt0]),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [p0, qt0]),
    (isAdlerYamilovSystem_iff _ _ _ _).mpr fun _ _ ↦ by rw [isAdlerYamilovQuad_iff]; simp,
    (isAdlerYamilovSystem_iff _ _ _ _).mpr fun _ _ ↦ by rw [isAdlerYamilovQuad_iff]; simp,
    ⟨fun _ _ ↦ hstep, fun _ _ ↦ hstep⟩⟩

/-- Full-lattice non-vacuity witness for Case 2 (`IsAYBaecklund2`) on $\mathbb{Z} \times \mathbb{Z}$
over `Quaternion ℝ`: genuinely noncommuting solutions $(p, q)$ and $(\tilde{p}, \tilde{q})$ of
`IsAdlerYamilovSystem` related by `IsAYBaecklund2` with $a(n) \ne \epsilon$ and all four
resolvent denominators nonvanishing. -/
theorem exists_noncomm_quaternion_isAYBaecklund2 :
    ∃ (a b : ℤ → Quaternion ℝ) (eps : Quaternion ℝ) (p q ptilde qtilde : ℤ → ℤ → Quaternion ℝ),
      (∀ n : ℤ, a n ∈ Subring.center (Quaternion ℝ)) ∧
        (∀ m : ℤ, b m ∈ Subring.center (Quaternion ℝ)) ∧
        eps ∈ Subring.center (Quaternion ℝ) ∧
        a 0 ≠ eps ∧
        (∀ n m : ℤ, p n m * q n m ≠ q n m * p n m) ∧
        (∀ n m : ℤ, ptilde n m * qtilde n m ≠ qtilde n m * ptilde n m) ∧
        (∀ n m : ℤ, 1 + p n m * q (n + 1) (m + 1) ≠ 0) ∧
        (∀ n m : ℤ, 1 + ptilde n m * qtilde (n + 1) (m + 1) ≠ 0) ∧
        (∀ n m : ℤ, 1 + ptilde n m * q (n + 1) m ≠ 0) ∧
        (∀ n m : ℤ, 1 + ptilde n m * q n (m + 1) ≠ 0) ∧
        IsAdlerYamilovSystem a b p q ∧
        IsAdlerYamilovSystem a b ptilde qtilde ∧
        IsAYBaecklund2 a b eps p q ptilde qtilde := by
  let p0 : Quaternion ℝ := ⟨0, -1, 2, 0⟩
  let q0 : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let pt0 : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qt0 : Quaternion ℝ := ⟨0, 2, -1, 0⟩
  have hv : 1 + pt0 * q0 = ⟨1, 0, 0, 1⟩ := by ext <;> simp [pt0, q0]
  have hstep : IsAYBaecklundStep2 4 0 p0 q0 q0 pt0 pt0 qt0 := by
    rw [isAYBaecklundStep2_iff, sub_zero]
    refine ⟨?_, ?_⟩
    · rw [hv, quat_four_mul_add_k_inv]
      ext <;> simp [p0, pt0]
      norm_num
    · rw [mem_center_comm quat_four_center q0, mul_assoc, hv, quat_four_mul_add_k_inv]
      ext <;> simp [q0, qt0]
      norm_num
  refine ⟨fun _ ↦ 4, fun _ ↦ 4, 0, fun _ _ ↦ p0, fun _ _ ↦ q0,
    fun _ _ ↦ pt0, fun _ _ ↦ qt0,
    fun _ ↦ quat_four_center, fun _ ↦ quat_four_center, Subring.zero_mem _,
    quat_ne_zero_of_re (by rw [quat_four]; norm_num),
    fun _ _ ↦ quat_not_comm_of_imK (by simp [p0, q0]; norm_num),
    fun _ _ ↦ quat_not_comm_of_imK (by simp [pt0, qt0]; norm_num),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [p0, q0]; norm_num),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [pt0, qt0]; norm_num),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [pt0, q0]),
    fun _ _ ↦ quat_ne_zero_of_re (by simp [pt0, q0]),
    (isAdlerYamilovSystem_iff _ _ _ _).mpr fun _ _ ↦ by rw [isAdlerYamilovQuad_iff]; simp,
    (isAdlerYamilovSystem_iff _ _ _ _).mpr fun _ _ ↦ by rw [isAdlerYamilovQuad_iff]; simp,
    ⟨fun _ _ ↦ hstep, fun _ _ ↦ hstep⟩⟩

end CommutativeAndQuaternionWitnesses

end Papers.arxiv_2507_11670
