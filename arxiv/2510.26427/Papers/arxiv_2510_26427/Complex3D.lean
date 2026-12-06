module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Sushch, "On a semi-discrete model
   of Maxwell's equations in three and two dimensions", arXiv:2510.26427 (v1),
   https://arxiv.org/abs/2510.26427, DOI: https://doi.org/10.3390/sym17122123. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Three-Dimensional Discrete Exterior Calculus Complex

Formalization of the three-dimensional combinatorial cochain complex $K(3)$ and its discrete
exterior calculus operators from Section 2 of Volodymyr Sushch, *On a semi-discrete model of
Maxwell's equations in three and two dimensions* (`arXiv:2510.26427v1`).

## Main declarations

- `Papers.arxiv_2510_26427.Grid3`: integer lattice $\mathbb{Z}^3$ indexing the cells of $C(3)$.
- `Papers.arxiv_2510_26427.Form3D0`, `Form3D1`, `Form3D2`, `Form3D3`: real-valued discrete
  $r$-forms ($r = 0, 1, 2, 3$) on $K(3)$.
- `Papers.arxiv_2510_26427.dc0`, `dc1`, `dc2`: discrete coboundary operators $d^c$ satisfying
  $d^c \circ d^c = 0$ (`dc1_dc0`, `dc2_dc1`), packaged into `cochainComplex3D`.
- `Papers.arxiv_2510_26427.cup00`, `cup01`, `cup10`, `cup02`, `cup11`, `cup20`, `cup03`,
  `cup12`, `cup21`, `cup30`: discrete cup products satisfying the graded Leibniz rule
  (`dc1_cup00`, `dc2_cup01`, `dc2_cup10`, `dc3_cup02`, `dc3_cup11`, `dc3_cup20`).
- `Papers.arxiv_2510_26427.star0`, `star1`, `star2`, `star3` and `starInv0`, `starInv1`,
  `starInv2`, `starInv3`: discrete Hodge star and its inverse, commuting with $d^c$ via $\ast\ast$
  (`dc0_star3_star0`, `dc1_star2_star1`, `dc2_star1_star2`).
- `Papers.arxiv_2510_26427.inner0`, `inner1`, `inner2`, `inner3`, `deltac1`, `deltac2`,
  `deltac3`, and `laplacian0`, `laplacian1`, `laplacian2`, `laplacian3`: discrete inner product,
  codifferential $\delta^c$, discrete integration-by-parts identity (`inner1_dc0_eq`,
  `inner2_dc1_eq`, `inner3_dc2_eq`), and discrete Laplacian
  $\Delta^c = d^c \delta^c + \delta^c d^c$.

## Source correspondence

- `Maxwell_arxiv.tex`, Section 2, Eqs. (2.2)–(2.22) (`Maxwell_arxiv.tex:180–389`).
-/

public section

namespace Papers.arxiv_2510_26427

/-- Integer grid $\mathbb{Z}^3$ indexing the vertices, edges, faces, and cubes of $C(3)$. -/
abbrev Grid3 := ℤ × ℤ × ℤ

/-- Forward shift $\tau_1(k, s, m) = (k + 1, s, m)$ along the first coordinate. -/
@[expose] def tau1 (p : Grid3) : Grid3 := (p.1 + 1, p.2.1, p.2.2)

/-- Forward shift $\tau_2(k, s, m) = (k, s + 1, m)$ along the second coordinate. -/
@[expose] def tau2 (p : Grid3) : Grid3 := (p.1, p.2.1 + 1, p.2.2)

/-- Forward shift $\tau_3(k, s, m) = (k, s, m + 1)$ along the third coordinate. -/
@[expose] def tau3 (p : Grid3) : Grid3 := (p.1, p.2.1, p.2.2 + 1)

/-- Backward shift $\sigma_1(k, s, m) = (k - 1, s, m)$ along the first coordinate. -/
@[expose] def sigma1 (p : Grid3) : Grid3 := (p.1 - 1, p.2.1, p.2.2)

/-- Backward shift $\sigma_2(k, s, m) = (k, s - 1, m)$ along the second coordinate. -/
@[expose] def sigma2 (p : Grid3) : Grid3 := (p.1, p.2.1 - 1, p.2.2)

/-- Backward shift $\sigma_3(k, s, m) = (k, s, m - 1)$ along the third coordinate. -/
@[expose] def sigma3 (p : Grid3) : Grid3 := (p.1, p.2.1, p.2.2 - 1)

@[simp] theorem tau1_apply (k s m : ℤ) : tau1 (k, s, m) = (k + 1, s, m) := rfl
@[simp] theorem tau2_apply (k s m : ℤ) : tau2 (k, s, m) = (k, s + 1, m) := rfl
@[simp] theorem tau3_apply (k s m : ℤ) : tau3 (k, s, m) = (k, s, m + 1) := rfl
@[simp] theorem sigma1_apply (k s m : ℤ) : sigma1 (k, s, m) = (k - 1, s, m) := rfl
@[simp] theorem sigma2_apply (k s m : ℤ) : sigma2 (k, s, m) = (k, s - 1, m) := rfl
@[simp] theorem sigma3_apply (k s m : ℤ) : sigma3 (k, s, m) = (k, s, m - 1) := rfl

@[simp] theorem tau1_sigma1 (p : Grid3) : tau1 (sigma1 p) = p := by
  rcases p with ⟨k, s, m⟩; simp

@[simp] theorem sigma1_tau1 (p : Grid3) : sigma1 (tau1 p) = p := by
  rcases p with ⟨k, s, m⟩; simp

@[simp] theorem tau2_sigma2 (p : Grid3) : tau2 (sigma2 p) = p := by
  rcases p with ⟨k, s, m⟩; simp

@[simp] theorem sigma2_tau2 (p : Grid3) : sigma2 (tau2 p) = p := by
  rcases p with ⟨k, s, m⟩; simp

@[simp] theorem tau3_sigma3 (p : Grid3) : tau3 (sigma3 p) = p := by
  rcases p with ⟨k, s, m⟩; simp

@[simp] theorem sigma3_tau3 (p : Grid3) : sigma3 (tau3 p) = p := by
  rcases p with ⟨k, s, m⟩; simp

theorem tau1_tau2 (p : Grid3) : tau1 (tau2 p) = tau2 (tau1 p) := by
  rcases p with ⟨k, s, m⟩; rfl

theorem tau1_tau3 (p : Grid3) : tau1 (tau3 p) = tau3 (tau1 p) := by
  rcases p with ⟨k, s, m⟩; rfl

theorem tau2_tau3 (p : Grid3) : tau2 (tau3 p) = tau3 (tau2 p) := by
  rcases p with ⟨k, s, m⟩; rfl

theorem sigma1_sigma2 (p : Grid3) : sigma1 (sigma2 p) = sigma2 (sigma1 p) := by
  rcases p with ⟨k, s, m⟩; rfl

theorem sigma1_sigma3 (p : Grid3) : sigma1 (sigma3 p) = sigma3 (sigma1 p) := by
  rcases p with ⟨k, s, m⟩; rfl

theorem sigma2_sigma3 (p : Grid3) : sigma2 (sigma3 p) = sigma3 (sigma2 p) := by
  rcases p with ⟨k, s, m⟩; rfl

/-- Discrete $0$-form $\Phi = \sum_{k,s,m} \Phi_{k,s,m} x^{k,s,m} \in K^0(3)$. -/
abbrev Form3D0 := Grid3 → ℝ

/-- Discrete $1$-form $A = \sum_{k,s,m} (A^1_{k,s,m} e_1^{k,s,m} + A^2_{k,s,m} e_2^{k,s,m} +
A^3_{k,s,m} e_3^{k,s,m}) \in K^1(3)$. -/
@[ext]
structure Form3D1 where
  /-- Component along $e_1^{k,s,m}$. -/
  c1 : Grid3 → ℝ
  /-- Component along $e_2^{k,s,m}$. -/
  c2 : Grid3 → ℝ
  /-- Component along $e_3^{k,s,m}$. -/
  c3 : Grid3 → ℝ

/-- Discrete $2$-form $B = \sum_{k,s,m} (B^{12}_{k,s,m} e_{12}^{k,s,m} +
B^{13}_{k,s,m} e_{13}^{k,s,m} + B^{23}_{k,s,m} e_{23}^{k,s,m}) \in K^2(3)$. -/
@[ext]
structure Form3D2 where
  /-- Component along $e_{12}^{k,s,m}$. -/
  c12 : Grid3 → ℝ
  /-- Component along $e_{13}^{k,s,m}$. -/
  c13 : Grid3 → ℝ
  /-- Component along $e_{23}^{k,s,m}$. -/
  c23 : Grid3 → ℝ

/-- Discrete $3$-form $\Psi = \sum_{k,s,m} \Psi_{k,s,m} V^{k,s,m} \in K^3(3)$. -/
abbrev Form3D3 := Grid3 → ℝ

instance : Zero Form3D1 where
  zero := ⟨0, 0, 0⟩

instance : Add Form3D1 where
  add A B := ⟨A.c1 + B.c1, A.c2 + B.c2, A.c3 + B.c3⟩

instance : Neg Form3D1 where
  neg A := ⟨-A.c1, -A.c2, -A.c3⟩

instance : Sub Form3D1 where
  sub A B := ⟨A.c1 - B.c1, A.c2 - B.c2, A.c3 - B.c3⟩

instance : SMul ℕ Form3D1 where
  smul n A := ⟨n • A.c1, n • A.c2, n • A.c3⟩

instance : SMul ℤ Form3D1 where
  smul n A := ⟨n • A.c1, n • A.c2, n • A.c3⟩

instance : SMul ℝ Form3D1 where
  smul r A := ⟨r • A.c1, r • A.c2, r • A.c3⟩

@[simp] theorem Form3D1.zero_c1 : (0 : Form3D1).c1 = 0 := rfl
@[simp] theorem Form3D1.zero_c2 : (0 : Form3D1).c2 = 0 := rfl
@[simp] theorem Form3D1.zero_c3 : (0 : Form3D1).c3 = 0 := rfl
@[simp] theorem Form3D1.add_c1 (A B : Form3D1) : (A + B).c1 = A.c1 + B.c1 := rfl
@[simp] theorem Form3D1.add_c2 (A B : Form3D1) : (A + B).c2 = A.c2 + B.c2 := rfl
@[simp] theorem Form3D1.add_c3 (A B : Form3D1) : (A + B).c3 = A.c3 + B.c3 := rfl
@[simp] theorem Form3D1.neg_c1 (A : Form3D1) : (-A).c1 = -A.c1 := rfl
@[simp] theorem Form3D1.neg_c2 (A : Form3D1) : (-A).c2 = -A.c2 := rfl
@[simp] theorem Form3D1.neg_c3 (A : Form3D1) : (-A).c3 = -A.c3 := rfl
@[simp] theorem Form3D1.sub_c1 (A B : Form3D1) : (A - B).c1 = A.c1 - B.c1 := rfl
@[simp] theorem Form3D1.sub_c2 (A B : Form3D1) : (A - B).c2 = A.c2 - B.c2 := rfl
@[simp] theorem Form3D1.sub_c3 (A B : Form3D1) : (A - B).c3 = A.c3 - B.c3 := rfl
@[simp] theorem Form3D1.smul_c1 (r : ℝ) (A : Form3D1) : (r • A).c1 = r • A.c1 := rfl
@[simp] theorem Form3D1.smul_c2 (r : ℝ) (A : Form3D1) : (r • A).c2 = r • A.c2 := rfl
@[simp] theorem Form3D1.smul_c3 (r : ℝ) (A : Form3D1) : (r • A).c3 = r • A.c3 := rfl

instance : AddCommGroup Form3D1 where
  add_assoc A B C := by ext <;> apply add_assoc
  zero_add A := by ext <;> apply zero_add
  add_zero A := by ext <;> apply add_zero
  nsmul n A := n • A
  nsmul_zero A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).nsmul_zero _) p
  nsmul_succ n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).nsmul_succ _ _) p
  zsmul n A := n • A
  zsmul_zero' A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).zsmul_zero' _) p
  zsmul_succ' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).zsmul_succ' _ _) p
  zsmul_neg' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).zsmul_neg' _ _) p
  neg_add_cancel A := by ext <;> apply neg_add_cancel
  add_comm A B := by ext <;> apply add_comm
  sub_eq_add_neg A B := by ext <;> apply sub_eq_add_neg

instance : Module ℝ Form3D1 where
  one_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).one_smul _) p
  mul_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).mul_smul _ _ _) p
  smul_zero r := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).smul_zero _) p
  smul_add r A B := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).smul_add _ _ _) p
  add_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).add_smul _ _ _) p
  zero_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).zero_smul _) p

instance : Zero Form3D2 where
  zero := ⟨0, 0, 0⟩

instance : Add Form3D2 where
  add A B := ⟨A.c12 + B.c12, A.c13 + B.c13, A.c23 + B.c23⟩

instance : Neg Form3D2 where
  neg A := ⟨-A.c12, -A.c13, -A.c23⟩

instance : Sub Form3D2 where
  sub A B := ⟨A.c12 - B.c12, A.c13 - B.c13, A.c23 - B.c23⟩

instance : SMul ℕ Form3D2 where
  smul n A := ⟨n • A.c12, n • A.c13, n • A.c23⟩

instance : SMul ℤ Form3D2 where
  smul n A := ⟨n • A.c12, n • A.c13, n • A.c23⟩

instance : SMul ℝ Form3D2 where
  smul r A := ⟨r • A.c12, r • A.c13, r • A.c23⟩

@[simp] theorem Form3D2.zero_c12 : (0 : Form3D2).c12 = 0 := rfl
@[simp] theorem Form3D2.zero_c13 : (0 : Form3D2).c13 = 0 := rfl
@[simp] theorem Form3D2.zero_c23 : (0 : Form3D2).c23 = 0 := rfl
@[simp] theorem Form3D2.add_c12 (A B : Form3D2) : (A + B).c12 = A.c12 + B.c12 := rfl
@[simp] theorem Form3D2.add_c13 (A B : Form3D2) : (A + B).c13 = A.c13 + B.c13 := rfl
@[simp] theorem Form3D2.add_c23 (A B : Form3D2) : (A + B).c23 = A.c23 + B.c23 := rfl
@[simp] theorem Form3D2.neg_c12 (A : Form3D2) : (-A).c12 = -A.c12 := rfl
@[simp] theorem Form3D2.neg_c13 (A : Form3D2) : (-A).c13 = -A.c13 := rfl
@[simp] theorem Form3D2.neg_c23 (A : Form3D2) : (-A).c23 = -A.c23 := rfl
@[simp] theorem Form3D2.sub_c12 (A B : Form3D2) : (A - B).c12 = A.c12 - B.c12 := rfl
@[simp] theorem Form3D2.sub_c13 (A B : Form3D2) : (A - B).c13 = A.c13 - B.c13 := rfl
@[simp] theorem Form3D2.sub_c23 (A B : Form3D2) : (A - B).c23 = A.c23 - B.c23 := rfl
@[simp] theorem Form3D2.smul_c12 (r : ℝ) (A : Form3D2) : (r • A).c12 = r • A.c12 := rfl
@[simp] theorem Form3D2.smul_c13 (r : ℝ) (A : Form3D2) : (r • A).c13 = r • A.c13 := rfl
@[simp] theorem Form3D2.smul_c23 (r : ℝ) (A : Form3D2) : (r • A).c23 = r • A.c23 := rfl

instance : AddCommGroup Form3D2 where
  add_assoc A B C := by ext <;> apply add_assoc
  zero_add A := by ext <;> apply zero_add
  add_zero A := by ext <;> apply add_zero
  nsmul n A := n • A
  nsmul_zero A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).nsmul_zero _) p
  nsmul_succ n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).nsmul_succ _ _) p
  zsmul n A := n • A
  zsmul_zero' A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).zsmul_zero' _) p
  zsmul_succ' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).zsmul_succ' _ _) p
  zsmul_neg' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid3 → ℝ)).zsmul_neg' _ _) p
  neg_add_cancel A := by ext <;> apply neg_add_cancel
  add_comm A B := by ext <;> apply add_comm
  sub_eq_add_neg A B := by ext <;> apply sub_eq_add_neg

instance : Module ℝ Form3D2 where
  one_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).one_smul _) p
  mul_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).mul_smul _ _ _) p
  smul_zero r := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).smul_zero _) p
  smul_add r A B := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).smul_add _ _ _) p
  add_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).add_smul _ _ _) p
  zero_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid3 → ℝ)).zero_smul _) p

/-- Forward finite-difference operator $(\Delta_k f)(k, s, m) = f(k + 1, s, m) - f(k, s, m)$. -/
@[expose] def delta1 : (Grid3 → ℝ) →ₗ[ℝ] (Grid3 → ℝ) where
  toFun f p := f (tau1 p) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' r f := by ext p; simp; ring

/-- Forward finite-difference operator $(\Delta_s f)(k, s, m) = f(k, s + 1, m) - f(k, s, m)$. -/
@[expose] def delta2 : (Grid3 → ℝ) →ₗ[ℝ] (Grid3 → ℝ) where
  toFun f p := f (tau2 p) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' r f := by ext p; simp; ring

/-- Forward finite-difference operator $(\Delta_m f)(k, s, m) = f(k, s, m + 1) - f(k, s, m)$. -/
@[expose] def delta3 : (Grid3 → ℝ) →ₗ[ℝ] (Grid3 → ℝ) where
  toFun f p := f (tau3 p) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' r f := by ext p; simp; ring

@[simp] theorem delta1_apply (f : Grid3 → ℝ) (p : Grid3) : delta1 f p = f (tau1 p) - f p := rfl
@[simp] theorem delta2_apply (f : Grid3 → ℝ) (p : Grid3) : delta2 f p = f (tau2 p) - f p := rfl
@[simp] theorem delta3_apply (f : Grid3 → ℝ) (p : Grid3) : delta3 f p = f (tau3 p) - f p := rfl

theorem delta1_delta2 (f : Grid3 → ℝ) : delta1 (delta2 f) = delta2 (delta1 f) := by
  ext p; simp [tau1_tau2]; ring

theorem delta1_delta3 (f : Grid3 → ℝ) : delta1 (delta3 f) = delta3 (delta1 f) := by
  ext p; simp [tau1_tau3]; ring

theorem delta2_delta3 (f : Grid3 → ℝ) : delta2 (delta3 f) = delta3 (delta2 f) := by
  ext p; simp [tau2_tau3]; ring

theorem delta1_mul (f g : Grid3 → ℝ) (p : Grid3) :
    delta1 (fun q => f q * g q) p = delta1 f p * g (tau1 p) + f p * delta1 g p := by
  simp; ring

theorem delta2_mul (f g : Grid3 → ℝ) (p : Grid3) :
    delta2 (fun q => f q * g q) p = delta2 f p * g (tau2 p) + f p * delta2 g p := by
  simp; ring

theorem delta3_mul (f g : Grid3 → ℝ) (p : Grid3) :
    delta3 (fun q => f q * g q) p = delta3 f p * g (tau3 p) + f p * delta3 g p := by
  simp; ring

/-- Discrete exterior derivative $d^c : K^0(3) \to K^1(3)$. -/
@[expose] def dc0 : Form3D0 →ₗ[ℝ] Form3D1 where
  toFun Φ := ⟨delta1 Φ, delta2 Φ, delta3 Φ⟩
  map_add' Φ Ψ := by ext <;> simp <;> ring
  map_smul' r Φ := by ext <;> simp <;> ring

/-- Discrete exterior derivative $d^c : K^1(3) \to K^2(3)$. -/
@[expose] def dc1 : Form3D1 →ₗ[ℝ] Form3D2 where
  toFun A := ⟨delta1 A.c2 - delta2 A.c1, delta1 A.c3 - delta3 A.c1, delta2 A.c3 - delta3 A.c2⟩
  map_add' A B := by ext <;> simp <;> ring
  map_smul' r A := by ext <;> simp <;> ring

/-- Discrete exterior derivative $d^c : K^2(3) \to K^3(3)$. -/
@[expose] def dc2 : Form3D2 →ₗ[ℝ] Form3D3 where
  toFun B := delta1 B.c23 - delta2 B.c13 + delta3 B.c12
  map_add' A B := by ext p; simp; ring
  map_smul' r A := by ext p; simp; ring

@[simp] theorem dc0_c1 (Φ : Form3D0) : (dc0 Φ).c1 = delta1 Φ := rfl
@[simp] theorem dc0_c2 (Φ : Form3D0) : (dc0 Φ).c2 = delta2 Φ := rfl
@[simp] theorem dc0_c3 (Φ : Form3D0) : (dc0 Φ).c3 = delta3 Φ := rfl
@[simp] theorem dc1_c12 (A : Form3D1) : (dc1 A).c12 = delta1 A.c2 - delta2 A.c1 := rfl
@[simp] theorem dc1_c13 (A : Form3D1) : (dc1 A).c13 = delta1 A.c3 - delta3 A.c1 := rfl
@[simp] theorem dc1_c23 (A : Form3D1) : (dc1 A).c23 = delta2 A.c3 - delta3 A.c2 := rfl
@[simp] theorem dc2_apply (B : Form3D2) :
    dc2 B = delta1 B.c23 - delta2 B.c13 + delta3 B.c12 := rfl

/-- Nilpotency $d^c(d^c \Phi) = 0$ on discrete $0$-forms. -/
theorem dc1_dc0 (Φ : Form3D0) : dc1 (dc0 Φ) = 0 := by
  ext p
  · simp [delta1_delta2]
  · simp [delta1_delta3]
  · simp [delta2_delta3]

/-- Nilpotency $d^c(d^c A) = 0$ on discrete $1$-forms. -/
theorem dc2_dc1 (A : Form3D1) : dc2 (dc1 A) = 0 := by
  ext p
  have h12 := congr_fun (delta1_delta2 A.c3) p
  have h13 := congr_fun (delta1_delta3 A.c2) p
  have h23 := congr_fun (delta2_delta3 A.c1) p
  simp only [dc2_apply, dc1_c23, dc1_c13, dc1_c12, Pi.sub_apply, Pi.add_apply, Pi.zero_apply,
    map_sub]
  linarith

/-- Discrete cochain complex $K(3) = K^0(3) \oplus K^1(3) \oplus K^2(3) \oplus K^3(3)$ realized as a
`CochainComplex (ModuleCat ℝ) ℕ`. -/
noncomputable def cochainComplex3D : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun n => match n with
      | 0 => ModuleCat.of ℝ Form3D0
      | 1 => ModuleCat.of ℝ Form3D1
      | 2 => ModuleCat.of ℝ Form3D2
      | 3 => ModuleCat.of ℝ Form3D3
      | _ + 4 => ModuleCat.of ℝ PUnit)
    (fun n => match n with
      | 0 => ModuleCat.ofHom dc0
      | 1 => ModuleCat.ofHom dc1
      | 2 => ModuleCat.ofHom dc2
      | _ + 3 => 0)
    (fun n => by
      rcases n with _ | _ | _ | n
      · dsimp only
        ext Φ
        · exact congr_fun (congr_arg Form3D2.c12 (dc1_dc0 Φ)) _
        · exact congr_fun (congr_arg Form3D2.c13 (dc1_dc0 Φ)) _
        · exact congr_fun (congr_arg Form3D2.c23 (dc1_dc0 Φ)) _
      · dsimp only
        ext A
        exact congr_fun (dc2_dc1 A) _
      · dsimp only
        rfl
      · dsimp only
        rfl)

/-- Cup product $K^0(3) \times K^0(3) \to K^0(3)$. -/
@[expose] def cup00 (Φ Ψ : Form3D0) : Form3D0 := fun p => Φ p * Ψ p

/-- Cup product $K^0(3) \times K^1(3) \to K^1(3)$. -/
@[expose] def cup01 (Φ : Form3D0) (A : Form3D1) : Form3D1 where
  c1 p := Φ p * A.c1 p
  c2 p := Φ p * A.c2 p
  c3 p := Φ p * A.c3 p

/-- Cup product $K^1(3) \times K^0(3) \to K^1(3)$. -/
@[expose] def cup10 (A : Form3D1) (Φ : Form3D0) : Form3D1 where
  c1 p := A.c1 p * Φ (tau1 p)
  c2 p := A.c2 p * Φ (tau2 p)
  c3 p := A.c3 p * Φ (tau3 p)

/-- Cup product $K^0(3) \times K^2(3) \to K^2(3)$. -/
@[expose] def cup02 (Φ : Form3D0) (B : Form3D2) : Form3D2 where
  c12 p := Φ p * B.c12 p
  c13 p := Φ p * B.c13 p
  c23 p := Φ p * B.c23 p

/-- Cup product $K^2(3) \times K^0(3) \to K^2(3)$. -/
@[expose] def cup20 (B : Form3D2) (Φ : Form3D0) : Form3D2 where
  c12 p := B.c12 p * Φ (tau1 (tau2 p))
  c13 p := B.c13 p * Φ (tau1 (tau3 p))
  c23 p := B.c23 p * Φ (tau2 (tau3 p))

/-- Cup product $K^1(3) \times K^1(3) \to K^2(3)$. -/
@[expose] def cup11 (A B : Form3D1) : Form3D2 where
  c12 p := A.c1 p * B.c2 (tau1 p) - A.c2 p * B.c1 (tau2 p)
  c13 p := A.c1 p * B.c3 (tau1 p) - A.c3 p * B.c1 (tau3 p)
  c23 p := A.c2 p * B.c3 (tau2 p) - A.c3 p * B.c2 (tau3 p)

/-- Cup product $K^0(3) \times K^3(3) \to K^3(3)$. -/
@[expose] def cup03 (Φ : Form3D0) (Ψ : Form3D3) : Form3D3 := fun p => Φ p * Ψ p

/-- Cup product $K^3(3) \times K^0(3) \to K^3(3)$. -/
@[expose] def cup30 (Ψ : Form3D3) (Φ : Form3D0) : Form3D3 := fun p => Ψ p * Φ (tau1 (tau2 (tau3 p)))

/-- Cup product $K^1(3) \times K^2(3) \to K^3(3)$. -/
@[expose] def cup12 (A : Form3D1) (B : Form3D2) : Form3D3 := fun p =>
  A.c1 p * B.c23 (tau1 p) - A.c2 p * B.c13 (tau2 p) + A.c3 p * B.c12 (tau3 p)

/-- Cup product $K^2(3) \times K^1(3) \to K^3(3)$. -/
@[expose] def cup21 (B : Form3D2) (A : Form3D1) : Form3D3 := fun p =>
  B.c12 p * A.c3 (tau1 (tau2 p)) - B.c13 p * A.c2 (tau1 (tau3 p)) + B.c23 p * A.c1 (tau2 (tau3 p))

@[simp] theorem cup00_apply (Φ Ψ : Form3D0) (p : Grid3) : cup00 Φ Ψ p = Φ p * Ψ p := rfl
@[simp] theorem cup01_c1 (Φ : Form3D0) (A : Form3D1) (p : Grid3) :
    (cup01 Φ A).c1 p = Φ p * A.c1 p := rfl
@[simp] theorem cup01_c2 (Φ : Form3D0) (A : Form3D1) (p : Grid3) :
    (cup01 Φ A).c2 p = Φ p * A.c2 p := rfl
@[simp] theorem cup01_c3 (Φ : Form3D0) (A : Form3D1) (p : Grid3) :
    (cup01 Φ A).c3 p = Φ p * A.c3 p := rfl
@[simp] theorem cup10_c1 (A : Form3D1) (Φ : Form3D0) (p : Grid3) :
    (cup10 A Φ).c1 p = A.c1 p * Φ (tau1 p) := rfl
@[simp] theorem cup10_c2 (A : Form3D1) (Φ : Form3D0) (p : Grid3) :
    (cup10 A Φ).c2 p = A.c2 p * Φ (tau2 p) := rfl
@[simp] theorem cup10_c3 (A : Form3D1) (Φ : Form3D0) (p : Grid3) :
    (cup10 A Φ).c3 p = A.c3 p * Φ (tau3 p) := rfl
@[simp] theorem cup02_c12 (Φ : Form3D0) (B : Form3D2) (p : Grid3) :
    (cup02 Φ B).c12 p = Φ p * B.c12 p := rfl
@[simp] theorem cup02_c13 (Φ : Form3D0) (B : Form3D2) (p : Grid3) :
    (cup02 Φ B).c13 p = Φ p * B.c13 p := rfl
@[simp] theorem cup02_c23 (Φ : Form3D0) (B : Form3D2) (p : Grid3) :
    (cup02 Φ B).c23 p = Φ p * B.c23 p := rfl
@[simp] theorem cup20_c12 (B : Form3D2) (Φ : Form3D0) (p : Grid3) :
    (cup20 B Φ).c12 p = B.c12 p * Φ (tau1 (tau2 p)) := rfl
@[simp] theorem cup20_c13 (B : Form3D2) (Φ : Form3D0) (p : Grid3) :
    (cup20 B Φ).c13 p = B.c13 p * Φ (tau1 (tau3 p)) := rfl
@[simp] theorem cup20_c23 (B : Form3D2) (Φ : Form3D0) (p : Grid3) :
    (cup20 B Φ).c23 p = B.c23 p * Φ (tau2 (tau3 p)) := rfl
@[simp] theorem cup11_c12 (A B : Form3D1) (p : Grid3) :
    (cup11 A B).c12 p = A.c1 p * B.c2 (tau1 p) - A.c2 p * B.c1 (tau2 p) := rfl
@[simp] theorem cup11_c13 (A B : Form3D1) (p : Grid3) :
    (cup11 A B).c13 p = A.c1 p * B.c3 (tau1 p) - A.c3 p * B.c1 (tau3 p) := rfl
@[simp] theorem cup11_c23 (A B : Form3D1) (p : Grid3) :
    (cup11 A B).c23 p = A.c2 p * B.c3 (tau2 p) - A.c3 p * B.c2 (tau3 p) := rfl
@[simp] theorem cup03_apply (Φ : Form3D0) (Ψ : Form3D3) (p : Grid3) :
    cup03 Φ Ψ p = Φ p * Ψ p := rfl
@[simp] theorem cup30_apply (Ψ : Form3D3) (Φ : Form3D0) (p : Grid3) :
    cup30 Ψ Φ p = Ψ p * Φ (tau1 (tau2 (tau3 p))) := rfl
@[simp] theorem cup12_apply (A : Form3D1) (B : Form3D2) (p : Grid3) :
    cup12 A B p = A.c1 p * B.c23 (tau1 p) - A.c2 p * B.c13 (tau2 p) + A.c3 p * B.c12 (tau3 p) := rfl
@[simp] theorem cup21_apply (B : Form3D2) (A : Form3D1) (p : Grid3) :
    cup21 B A p = B.c12 p * A.c3 (tau1 (tau2 p)) - B.c13 p * A.c2 (tau1 (tau3 p)) +
      B.c23 p * A.c1 (tau2 (tau3 p)) := rfl

/-- Discrete Leibniz rule $d^c(\Phi \cup \Psi) = d^c \Phi \cup \Psi + \Phi \cup d^c \Psi$ for
$0$-forms $\Phi, \Psi$. -/
theorem dc1_cup00 (Φ Ψ : Form3D0) :
    dc0 (cup00 Φ Ψ) = cup10 (dc0 Φ) Ψ + cup01 Φ (dc0 Ψ) := by
  ext p <;> simp <;> ring

/-- Discrete Leibniz rule $d^c(\Phi \cup A) = d^c \Phi \cup A + \Phi \cup d^c A$ for a $0$-form
$\Phi$ and $1$-form $A$. -/
theorem dc2_cup01 (Φ : Form3D0) (A : Form3D1) :
    dc1 (cup01 Φ A) = cup11 (dc0 Φ) A + cup02 Φ (dc1 A) := by
  cases A; ext p <;> simp <;> ring

/-- Discrete Leibniz rule $d^c(A \cup \Phi) = d^c A \cup \Phi - A \cup d^c \Phi$ for a $1$-form
$A$ and $0$-form $\Phi$. -/
theorem dc2_cup10 (A : Form3D1) (Φ : Form3D0) :
    dc1 (cup10 A Φ) = cup20 (dc1 A) Φ - cup11 A (dc0 Φ) := by
  cases A
  ext p
  · simp [tau1_tau2]; ring
  · simp [tau1_tau3]; ring
  · simp [tau2_tau3]; ring

/-- Discrete Leibniz rule $d^c(\Phi \cup B) = d^c \Phi \cup B + \Phi \cup d^c B$ for a $0$-form
$\Phi$ and $2$-form $B$. -/
theorem dc3_cup02 (Φ : Form3D0) (B : Form3D2) :
    dc2 (cup02 Φ B) = cup12 (dc0 Φ) B + cup03 Φ (dc2 B) := by
  cases B; ext p; simp; ring

/-- Discrete Leibniz rule $d^c(A \cup B) = d^c A \cup B - A \cup d^c B$ for $1$-forms $A, B$. -/
theorem dc3_cup11 (A B : Form3D1) :
    dc2 (cup11 A B) = cup21 (dc1 A) B - cup12 A (dc1 B) := by
  ext p
  simp [tau1_tau2, tau1_tau3, tau2_tau3]
  ring

/-- Discrete Leibniz rule $d^c(B \cup \Phi) = d^c B \cup \Phi + B \cup d^c \Phi$ for a $2$-form
$B$ and $0$-form $\Phi$. -/
theorem dc3_cup20 (B : Form3D2) (Φ : Form3D0) :
    dc2 (cup20 B Φ) = cup30 (dc2 B) Φ + cup21 B (dc0 Φ) := by
  cases B
  ext p
  simp [tau1_tau2, tau1_tau3, tau2_tau3]
  ring

/-- Discrete Hodge star $\ast : K^0(3) \to K^3(3)$, $(\ast \Phi)_{k,s,m} = \Phi_{k,s,m}$. -/
@[expose] def star0 : Form3D0 →ₗ[ℝ] Form3D3 where
  toFun Φ := Φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Discrete Hodge star $\ast : K^1(3) \to K^2(3)$ sending
$(A^1, A^2, A^3) \mapsto (A^3_{k,s,\sigma m}, -A^2_{k,\sigma s,m}, A^1_{\sigma k,s,m})$. -/
@[expose] def star1 : Form3D1 →ₗ[ℝ] Form3D2 where
  toFun A := ⟨fun p => A.c3 (sigma3 p), fun p => -A.c2 (sigma2 p), fun p => A.c1 (sigma1 p)⟩
  map_add' A B := by ext <;> simp; ring
  map_smul' r A := by ext <;> simp

/-- Discrete Hodge star $\ast : K^2(3) \to K^1(3)$ sending
$(B^{12}, B^{13}, B^{23}) \mapsto (B^{23}_{k,\sigma s,\sigma m}, -B^{13}_{\sigma k,s,\sigma m},
B^{12}_{\sigma k,\sigma s,m})$. -/
@[expose] def star2 : Form3D2 →ₗ[ℝ] Form3D1 where
  toFun B := ⟨fun p => B.c23 (sigma2 (sigma3 p)), fun p => -B.c13 (sigma1 (sigma3 p)),
    fun p => B.c12 (sigma1 (sigma2 p))⟩
  map_add' A B := by ext <;> simp; ring
  map_smul' r A := by ext <;> simp

/-- Discrete Hodge star $\ast : K^3(3) \to K^0(3)$,
$(\ast \Psi)_{k,s,m} = \Psi_{\sigma k,\sigma s,\sigma m}$. -/
@[expose] def star3 : Form3D3 →ₗ[ℝ] Form3D0 where
  toFun Ψ p := Ψ (sigma1 (sigma2 (sigma3 p)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem star0_apply (Φ : Form3D0) (p : Grid3) : star0 Φ p = Φ p := rfl
@[simp] theorem star1_c12 (A : Form3D1) (p : Grid3) : (star1 A).c12 p = A.c3 (sigma3 p) := rfl
@[simp] theorem star1_c13 (A : Form3D1) (p : Grid3) : (star1 A).c13 p = -A.c2 (sigma2 p) := rfl
@[simp] theorem star1_c23 (A : Form3D1) (p : Grid3) : (star1 A).c23 p = A.c1 (sigma1 p) := rfl
@[simp] theorem star2_c1 (B : Form3D2) (p : Grid3) :
    (star2 B).c1 p = B.c23 (sigma2 (sigma3 p)) := rfl
@[simp] theorem star2_c2 (B : Form3D2) (p : Grid3) :
    (star2 B).c2 p = -B.c13 (sigma1 (sigma3 p)) := rfl
@[simp] theorem star2_c3 (B : Form3D2) (p : Grid3) :
    (star2 B).c3 p = B.c12 (sigma1 (sigma2 p)) := rfl
@[simp] theorem star3_apply (Ψ : Form3D3) (p : Grid3) :
    star3 Ψ p = Ψ (sigma1 (sigma2 (sigma3 p))) := rfl

/-- Inverse discrete Hodge star $\ast^{-1} : K^3(3) \to K^0(3)$. -/
@[expose] def starInv0 : Form3D3 →ₗ[ℝ] Form3D0 where
  toFun Ψ := Ψ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse discrete Hodge star $\ast^{-1} : K^2(3) \to K^1(3)$. -/
@[expose] def starInv1 : Form3D2 →ₗ[ℝ] Form3D1 where
  toFun B := ⟨fun p => B.c23 (tau1 p), fun p => -B.c13 (tau2 p), fun p => B.c12 (tau3 p)⟩
  map_add' A B := by ext <;> simp; ring
  map_smul' r A := by ext <;> simp

/-- Inverse discrete Hodge star $\ast^{-1} : K^1(3) \to K^2(3)$. -/
@[expose] def starInv2 : Form3D1 →ₗ[ℝ] Form3D2 where
  toFun A := ⟨fun p => A.c3 (tau1 (tau2 p)), fun p => -A.c2 (tau1 (tau3 p)),
    fun p => A.c1 (tau2 (tau3 p))⟩
  map_add' A B := by ext <;> simp; ring
  map_smul' r A := by ext <;> simp

/-- Inverse discrete Hodge star $\ast^{-1} : K^0(3) \to K^3(3)$. -/
@[expose] def starInv3 : Form3D0 →ₗ[ℝ] Form3D3 where
  toFun Φ p := Φ (tau1 (tau2 (tau3 p)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem starInv0_apply (Ψ : Form3D3) (p : Grid3) : starInv0 Ψ p = Ψ p := rfl
@[simp] theorem starInv1_c1 (B : Form3D2) (p : Grid3) : (starInv1 B).c1 p = B.c23 (tau1 p) := rfl
@[simp] theorem starInv1_c2 (B : Form3D2) (p : Grid3) : (starInv1 B).c2 p = -B.c13 (tau2 p) := rfl
@[simp] theorem starInv1_c3 (B : Form3D2) (p : Grid3) : (starInv1 B).c3 p = B.c12 (tau3 p) := rfl
@[simp] theorem starInv2_c12 (A : Form3D1) (p : Grid3) :
    (starInv2 A).c12 p = A.c3 (tau1 (tau2 p)) := rfl
@[simp] theorem starInv2_c13 (A : Form3D1) (p : Grid3) :
    (starInv2 A).c13 p = -A.c2 (tau1 (tau3 p)) := rfl
@[simp] theorem starInv2_c23 (A : Form3D1) (p : Grid3) :
    (starInv2 A).c23 p = A.c1 (tau2 (tau3 p)) := rfl
@[simp] theorem starInv3_apply (Φ : Form3D0) (p : Grid3) :
    starInv3 Φ p = Φ (tau1 (tau2 (tau3 p))) := rfl

@[simp] theorem starInv0_star0 (Φ : Form3D0) : starInv0 (star0 Φ) = Φ := rfl
@[simp] theorem star0_starInv0 (Ψ : Form3D3) : star0 (starInv0 Ψ) = Ψ := rfl

@[simp] theorem starInv1_star1 (A : Form3D1) : starInv1 (star1 A) = A := by
  cases A; ext p <;> simp

@[simp] theorem star1_starInv1 (B : Form3D2) : star1 (starInv1 B) = B := by
  cases B; ext p <;> simp

@[simp] theorem starInv2_star2 (B : Form3D2) : starInv2 (star2 B) = B := by
  cases B
  ext p
  · simp [tau1_tau2]
  · simp [tau1_tau3]
  · simp [tau2_tau3]

@[simp] theorem star2_starInv2 (A : Form3D1) : star2 (starInv2 A) = A := by
  cases A
  ext p
  · simp [sigma2_sigma3]
  · simp [sigma1_sigma3]
  · simp [sigma1_sigma2]

@[simp] theorem starInv3_star3 (Ψ : Form3D3) : starInv3 (star3 Ψ) = Ψ := by
  ext p; simp [tau1_tau2, tau1_tau3, tau2_tau3]

@[simp] theorem star3_starInv3 (Φ : Form3D0) : star3 (starInv3 Φ) = Φ := by
  ext p; simp [sigma1_sigma2, sigma1_sigma3, sigma2_sigma3]

/-- Double Hodge star $\ast\ast$ on $0$-forms shifts all indices by $(-1, -1, -1)$. -/
theorem star3_star0_apply (Φ : Form3D0) (p : Grid3) :
    star3 (star0 Φ) p = Φ (sigma1 (sigma2 (sigma3 p))) := rfl

/-- Double Hodge star $\ast\ast$ on $1$-forms shifts all indices by $(-1, -1, -1)$. -/
theorem star2_star1_eq (A : Form3D1) :
    star2 (star1 A) = ⟨fun p => A.c1 (sigma1 (sigma2 (sigma3 p))),
      fun p => A.c2 (sigma1 (sigma2 (sigma3 p))),
      fun p => A.c3 (sigma1 (sigma2 (sigma3 p)))⟩ := by
  ext p
  · rcases p with ⟨k, s, m⟩; simp
  · rcases p with ⟨k, s, m⟩; simp
  · rcases p with ⟨k, s, m⟩; simp

/-- Double Hodge star $\ast\ast$ on $2$-forms shifts all indices by $(-1, -1, -1)$. -/
theorem star1_star2_eq (B : Form3D2) :
    star1 (star2 B) = ⟨fun p => B.c12 (sigma1 (sigma2 (sigma3 p))),
      fun p => B.c13 (sigma1 (sigma2 (sigma3 p))),
      fun p => B.c23 (sigma1 (sigma2 (sigma3 p)))⟩ := by
  ext p
  · rcases p with ⟨k, s, m⟩; simp
  · rcases p with ⟨k, s, m⟩; simp
  · rcases p with ⟨k, s, m⟩; simp

/-- Double Hodge star $\ast\ast$ on $3$-forms shifts all indices by $(-1, -1, -1)$. -/
theorem star0_star3_apply (Ψ : Form3D3) (p : Grid3) :
    star0 (star3 Ψ) p = Ψ (sigma1 (sigma2 (sigma3 p))) := rfl

/-- Commutation $d^c(\ast\ast \Phi) = \ast\ast(d^c \Phi)$ for any discrete $0$-form $\Phi$. -/
theorem dc0_star3_star0 (Φ : Form3D0) : dc0 (star3 (star0 Φ)) = star2 (star1 (dc0 Φ)) := by
  ext p
  · rcases p with ⟨k, s, m⟩; simp [star2_star1_eq]
  · rcases p with ⟨k, s, m⟩; simp [star2_star1_eq]
  · rcases p with ⟨k, s, m⟩; simp [star2_star1_eq]

/-- Commutation $d^c(\ast\ast A) = \ast\ast(d^c A)$ for any discrete $1$-form $A$. -/
theorem dc1_star2_star1 (A : Form3D1) : dc1 (star2 (star1 A)) = star1 (star2 (dc1 A)) := by
  ext p
  · rcases p with ⟨k, s, m⟩; simp [star2_star1_eq, star1_star2_eq]
  · rcases p with ⟨k, s, m⟩; simp [star2_star1_eq, star1_star2_eq]
  · rcases p with ⟨k, s, m⟩; simp [star2_star1_eq, star1_star2_eq]

/-- Commutation $d^c(\ast\ast B) = \ast\ast(d^c B)$ for any discrete $2$-form $B$. -/
theorem dc2_star1_star2 (B : Form3D2) : dc2 (star1 (star2 B)) = star0 (star3 (dc2 B)) := by
  ext p
  rcases p with ⟨k, s, m⟩
  simp [star1_star2_eq]

/-- Evaluation $\langle V, \Psi \rangle = \sum_{k=1}^N \sum_{s=1}^S \sum_{m=1}^M \Psi_{k,s,m}$
of a $3$-form $\Psi$ over the finite unit chain
$V = \sum_{k=1}^N \sum_{s=1}^S \sum_{m=1}^M V_{k,s,m}$. -/
@[expose] def evalVolume (N S M : ℕ) (Ψ : Form3D3) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
    Ψ (k, s, m)

@[simp] theorem evalVolume_apply (N S M : ℕ) (Ψ : Form3D3) :
    evalVolume N S M Ψ =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        Ψ (k, s, m) := rfl

/-- Discrete inner product $(\Phi, \Omega)_V = \langle V, \Phi \cup \ast \Omega \rangle$ for
$0$-forms. -/
@[expose] def inner0 (N S M : ℕ) (Φ Ω : Form3D0) : ℝ :=
  evalVolume N S M (cup03 Φ (star0 Ω))

/-- Discrete inner product $(\Phi, \Omega)_V = \langle V, \Phi \cup \ast \Omega \rangle$ for
$1$-forms. -/
@[expose] def inner1 (N S M : ℕ) (Φ Ω : Form3D1) : ℝ :=
  evalVolume N S M (cup12 Φ (star1 Ω))

/-- Discrete inner product $(\Phi, \Omega)_V = \langle V, \Phi \cup \ast \Omega \rangle$ for
$2$-forms. -/
@[expose] def inner2 (N S M : ℕ) (Φ Ω : Form3D2) : ℝ :=
  evalVolume N S M (cup21 Φ (star2 Ω))

/-- Discrete inner product $(\Phi, \Omega)_V = \langle V, \Phi \cup \ast \Omega \rangle$ for
$3$-forms. -/
@[expose] def inner3 (N S M : ℕ) (Φ Ω : Form3D3) : ℝ :=
  evalVolume N S M (cup30 Φ (star3 Ω))

theorem inner0_eq_sum (N S M : ℕ) (Φ Ω : Form3D0) :
    inner0 N S M Φ Ω =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        Φ (k, s, m) * Ω (k, s, m) := rfl

theorem inner1_eq_sum (N S M : ℕ) (Φ Ω : Form3D1) :
    inner1 N S M Φ Ω =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        (Φ.c1 (k, s, m) * Ω.c1 (k, s, m) + Φ.c2 (k, s, m) * Ω.c2 (k, s, m) +
          Φ.c3 (k, s, m) * Ω.c3 (k, s, m)) := by
  unfold inner1 evalVolume
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun m _ => ?_
  simp

theorem inner2_eq_sum (N S M : ℕ) (Φ Ω : Form3D2) :
    inner2 N S M Φ Ω =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        (Φ.c12 (k, s, m) * Ω.c12 (k, s, m) + Φ.c13 (k, s, m) * Ω.c13 (k, s, m) +
          Φ.c23 (k, s, m) * Ω.c23 (k, s, m)) := by
  unfold inner2 evalVolume
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun m _ => ?_
  simp

theorem inner3_eq_sum (N S M : ℕ) (Φ Ω : Form3D3) :
    inner3 N S M Φ Ω =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        Φ (k, s, m) * Ω (k, s, m) := by
  unfold inner3 evalVolume
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun m _ => ?_
  simp

/-- Boundary pairing $\langle \partial V, B \rangle$ of a $2$-form $B$ against the boundary
$\partial V$ of the finite box chain $V$. -/
def evalBoundary2 (N S M : ℕ) (B : Form3D2) : ℝ :=
  (∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
    (B.c23 ((N : ℤ) + 1, s, m) - B.c23 (1, s, m))) -
  (∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ m ∈ Finset.Icc (1 : ℤ) M,
    (B.c13 (k, (S : ℤ) + 1, m) - B.c13 (k, 1, m))) +
  (∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S,
    (B.c12 (k, s, (M : ℤ) + 1) - B.c12 (k, s, 1)))

private theorem sum_Icc_diff (n : ℕ) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) n, (f (i + 1) - f i) = f ((n : ℤ) + 1) - f 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc (1 : ℤ) (n + 1 : ℕ) =
        insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : ((n : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) n := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- Discrete Stokes identity $\langle V, d^c B \rangle = \langle \partial V, B \rangle$ for any
$2$-form $B \in K^2(3)$. -/
theorem evalVolume_dc2 (N S M : ℕ) (B : Form3D2) :
    evalVolume N S M (dc2 B) = evalBoundary2 N S M B := by
  unfold evalVolume evalBoundary2 dc2
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, delta1_apply,
    delta2_apply, delta3_apply, tau1_apply, tau2_apply, tau3_apply]
  have h1 : (∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
      (B.c23 (k + 1, s, m) - B.c23 (k, s, m))) =
      ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        (B.c23 ((N : ℤ) + 1, s, m) - B.c23 (1, s, m)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact sum_Icc_diff N (fun k => B.c23 (k, s, m))
  have h2 : (∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
      (B.c13 (k, s + 1, m) - B.c13 (k, s, m))) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ m ∈ Finset.Icc (1 : ℤ) M,
        (B.c13 (k, (S : ℤ) + 1, m) - B.c13 (k, 1, m)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact sum_Icc_diff S (fun s => B.c13 (k, s, m))
  have h3 : (∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S, ∑ m ∈ Finset.Icc (1 : ℤ) M,
      (B.c12 (k, s, m + 1) - B.c12 (k, s, m))) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, ∑ s ∈ Finset.Icc (1 : ℤ) S,
        (B.c12 (k, s, (M : ℤ) + 1) - B.c12 (k, s, 1)) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    exact sum_Icc_diff M (fun m => B.c12 (k, s, m))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

/-- Discrete codifferential $\delta^c = -\ast^{-1} d^c \ast : K^1(3) \to K^0(3)$. -/
@[expose] def deltac1 : Form3D1 →ₗ[ℝ] Form3D0 :=
  -(starInv0 ∘ₗ dc2 ∘ₗ star1)

/-- Discrete codifferential $\delta^c = \ast^{-1} d^c \ast : K^2(3) \to K^1(3)$. -/
@[expose] def deltac2 : Form3D2 →ₗ[ℝ] Form3D1 :=
  starInv1 ∘ₗ dc1 ∘ₗ star2

/-- Discrete codifferential $\delta^c = -\ast^{-1} d^c \ast : K^3(3) \to K^2(3)$. -/
@[expose] def deltac3 : Form3D3 →ₗ[ℝ] Form3D2 :=
  -(starInv2 ∘ₗ dc0 ∘ₗ star3)

theorem deltac1_def : deltac1 = -(starInv0 ∘ₗ dc2 ∘ₗ star1) := rfl
theorem deltac2_def : deltac2 = starInv1 ∘ₗ dc1 ∘ₗ star2 := rfl

theorem deltac1_apply (A : Form3D1) (p : Grid3) :
    deltac1 A p = -(delta1 (fun q => A.c1 (sigma1 q)) p + delta2 (fun q => A.c2 (sigma2 q)) p +
      delta3 (fun q => A.c3 (sigma3 q)) p) := by
  rcases p with ⟨k, s, m⟩
  simp [deltac1]
  ring

theorem deltac2_c1 (B : Form3D2) (p : Grid3) :
    (deltac2 B).c1 p = delta2 (fun q => B.c12 (sigma2 q)) p +
      delta3 (fun q => B.c13 (sigma3 q)) p := by
  rcases p with ⟨k, s, m⟩
  simp [deltac2]
  ring

theorem deltac2_c2 (B : Form3D2) (p : Grid3) :
    (deltac2 B).c2 p = -delta1 (fun q => B.c12 (sigma1 q)) p +
      delta3 (fun q => B.c23 (sigma3 q)) p := by
  rcases p with ⟨k, s, m⟩
  simp [deltac2]
  ring

theorem deltac2_c3 (B : Form3D2) (p : Grid3) :
    (deltac2 B).c3 p = -delta1 (fun q => B.c13 (sigma1 q)) p -
      delta2 (fun q => B.c23 (sigma2 q)) p := by
  rcases p with ⟨k, s, m⟩
  simp [deltac2]
  ring

theorem deltac3_c12 (Ψ : Form3D3) (p : Grid3) :
    (deltac3 Ψ).c12 p = -delta3 (fun q => Ψ (sigma3 q)) p := by
  rcases p with ⟨k, s, m⟩
  simp [deltac3]

theorem deltac3_c13 (Ψ : Form3D3) (p : Grid3) :
    (deltac3 Ψ).c13 p = delta2 (fun q => Ψ (sigma2 q)) p := by
  rcases p with ⟨k, s, m⟩
  simp [deltac3]

theorem deltac3_c23 (Ψ : Form3D3) (p : Grid3) :
    (deltac3 Ψ).c23 p = -delta1 (fun q => Ψ (sigma1 q)) p := by
  rcases p with ⟨k, s, m⟩
  simp [deltac3]

/-- Discrete integration-by-parts identity
$(d^c \Phi, \Omega)_V = \langle \partial V, \Phi \cup \ast \Omega \rangle +
(\Phi, \delta^c \Omega)_V$ for $\Phi \in K^0(3)$ and $\Omega \in K^1(3)$. -/
theorem inner1_dc0_eq (N S M : ℕ) (Φ : Form3D0) (Ω : Form3D1) :
    inner1 N S M (dc0 Φ) Ω =
      evalBoundary2 N S M (cup02 Φ (star1 Ω)) + inner0 N S M Φ (deltac1 Ω) := by
  have hleib := dc3_cup02 Φ (star1 Ω)
  have hstokes := evalVolume_dc2 N S M (cup02 Φ (star1 Ω))
  rw [hleib] at hstokes
  have hvol : evalVolume N S M (cup12 (dc0 Φ) (star1 Ω) + cup03 Φ (dc2 (star1 Ω))) =
      inner1 N S M (dc0 Φ) Ω - inner0 N S M Φ (deltac1 Ω) := by
    unfold inner1 inner0 evalVolume deltac1
    simp only [Pi.add_apply, Finset.sum_add_distrib, LinearMap.neg_apply, LinearMap.comp_apply,
      star0_apply, starInv0_apply, cup03_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      sub_neg_eq_add]
  linarith

/-- Discrete integration-by-parts identity
$(d^c \Phi, \Omega)_V = \langle \partial V, \Phi \cup \ast \Omega \rangle +
(\Phi, \delta^c \Omega)_V$ for $\Phi \in K^1(3)$ and $\Omega \in K^2(3)$. -/
theorem inner2_dc1_eq (N S M : ℕ) (Φ : Form3D1) (Ω : Form3D2) :
    inner2 N S M (dc1 Φ) Ω =
      evalBoundary2 N S M (cup11 Φ (star2 Ω)) + inner1 N S M Φ (deltac2 Ω) := by
  have hleib := dc3_cup11 Φ (star2 Ω)
  have hstokes := evalVolume_dc2 N S M (cup11 Φ (star2 Ω))
  rw [hleib] at hstokes
  have hstar : star1 (deltac2 Ω) = dc1 (star2 Ω) := by
    unfold deltac2
    simp only [LinearMap.comp_apply, star1_starInv1]
  have hvol : evalVolume N S M (cup21 (dc1 Φ) (star2 Ω) - cup12 Φ (dc1 (star2 Ω))) =
      inner2 N S M (dc1 Φ) Ω - inner1 N S M Φ (deltac2 Ω) := by
    unfold inner2 inner1 evalVolume
    rw [← hstar]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  linarith

/-- Discrete integration-by-parts identity
$(d^c \Phi, \Omega)_V = \langle \partial V, \Phi \cup \ast \Omega \rangle +
(\Phi, \delta^c \Omega)_V$ for $\Phi \in K^2(3)$ and $\Omega \in K^3(3)$. -/
theorem inner3_dc2_eq (N S M : ℕ) (Φ : Form3D2) (Ω : Form3D3) :
    inner3 N S M (dc2 Φ) Ω =
      evalBoundary2 N S M (cup20 Φ (star3 Ω)) + inner2 N S M Φ (deltac3 Ω) := by
  have hleib := dc3_cup20 Φ (star3 Ω)
  have hstokes := evalVolume_dc2 N S M (cup20 Φ (star3 Ω))
  rw [hleib] at hstokes
  have hstar : star2 (deltac3 Ω) = -(dc0 (star3 Ω)) := by
    unfold deltac3
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, star2_starInv2]
  have hvol : evalVolume N S M (cup30 (dc2 Φ) (star3 Ω) + cup21 Φ (dc0 (star3 Ω))) =
      inner3 N S M (dc2 Φ) Ω - inner2 N S M Φ (deltac3 Ω) := by
    unfold inner3 inner2 evalVolume
    have hneg : cup21 Φ (star2 (deltac3 Ω)) = -cup21 Φ (dc0 (star3 Ω)) := by
      rw [hstar]
      ext p
      simp [cup21_apply]
      ring
    rw [hneg]
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sub_neg_eq_add]
  linarith

/-- Discrete Laplacian $\Delta^c = \delta^c d^c : K^0(3) \to K^0(3)$ on $0$-forms (where
$\delta^c \Phi = 0$). -/
@[expose] def laplacian0 : Form3D0 →ₗ[ℝ] Form3D0 :=
  deltac1 ∘ₗ dc0

theorem laplacian0_apply (Φ : Form3D0) : laplacian0 Φ = deltac1 (dc0 Φ) := rfl

/-- Discrete Laplacian $\Delta^c = d^c \delta^c + \delta^c d^c : K^1(3) \to K^1(3)$ on $1$-forms. -/
@[expose] def laplacian1 : Form3D1 →ₗ[ℝ] Form3D1 :=
  dc0 ∘ₗ deltac1 + deltac2 ∘ₗ dc1

theorem laplacian1_def : laplacian1 = dc0 ∘ₗ deltac1 + deltac2 ∘ₗ dc1 := rfl

/-- Discrete Laplacian $\Delta^c = d^c \delta^c + \delta^c d^c : K^2(3) \to K^2(3)$ on $2$-forms. -/
def laplacian2 : Form3D2 →ₗ[ℝ] Form3D2 :=
  dc1 ∘ₗ deltac2 + deltac3 ∘ₗ dc2

/-- Discrete Laplacian $\Delta^c = d^c \delta^c : K^3(3) \to K^3(3)$ on $3$-forms (where
$d^c \Psi = 0$). -/
def laplacian3 : Form3D3 →ₗ[ℝ] Form3D3 :=
  dc2 ∘ₗ deltac3

attribute [nolint defsWithUnderscore] Grid3 tau1 tau2 tau3 sigma1 sigma2 sigma3
  Form3D0 Form3D1.c1 Form3D1.c2 Form3D1.c3 Form3D2.c12 Form3D2.c13 Form3D2.c23 Form3D3
  instZeroForm3D1 instAddForm3D1 instNegForm3D1 instSubForm3D1
  instSMulNatForm3D1 instSMulIntForm3D1 instSMulRealForm3D1
  instAddCommGroupForm3D1 instModuleRealForm3D1
  instZeroForm3D2 instAddForm3D2 instNegForm3D2 instSubForm3D2
  instSMulNatForm3D2 instSMulIntForm3D2 instSMulRealForm3D2
  instAddCommGroupForm3D2 instModuleRealForm3D2
  delta1 delta2 delta3 dc0 dc1 dc2 cochainComplex3D
  cup00 cup01 cup10 cup02 cup20 cup11 cup03 cup30 cup12 cup21
  star0 star1 star2 star3 starInv0 starInv1 starInv2 starInv3
  evalVolume inner0 inner1 inner2 inner3 evalBoundary2
  deltac1 deltac2 deltac3 laplacian0 laplacian1 laplacian2 laplacian3

end Papers.arxiv_2510_26427
