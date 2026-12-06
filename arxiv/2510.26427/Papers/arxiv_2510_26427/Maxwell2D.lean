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

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two-Dimensional Semi-Discrete Maxwell's Equations on $K(2)$

Formalization of the two-dimensional discrete exterior calculus complex $K(2)$ and the
semi-discrete reduction of Maxwell's equations on the combinatorial plane from Section 4 of
Volodymyr Sushch, *On a semi-discrete model of Maxwell's equations in three and two dimensions*
(`arXiv:2510.26427v1`).

## Main declarations

- `Papers.arxiv_2510_26427.Grid2`, `Form2D0`, `Form2D1`, `Form2D2`: integer lattice $\mathbb{Z}^2$
  and real-valued discrete $r$-forms ($r = 0, 1, 2$) on $K(2)$.
- `Papers.arxiv_2510_26427.dc2D0`, `dc2D1`, `cochainComplex2D`: 2D discrete coboundary
  operators satisfying $d^c \circ d^c = 0$ (`dc2D1_dc2D0`).
- `Papers.arxiv_2510_26427.star2D0`, `star2D1`, `star2D2`, `starInv2D0`, `starInv2D1`,
  `starInv2D2`: 2D discrete Hodge star and inverse, satisfying $d^c(\ast\ast A) = -\ast\ast(d^c A)$
  (`dc2D0_star2D2_star2D0`, `dc2D1_star2D1_star2D1`).
- `Papers.arxiv_2510_26427.IsSemiDiscreteMaxwell2D`: 2D semi-discrete Maxwell's equations,
  together with component-wise equivalences (`faraday_2d_iff_components`,
  `gauss_electric_2d_iff`, `ampere_2d_iff_components`) and constitutive relations
  (`constitutive_D_2d_iff`, `constitutive_B_2d_iff`).
- `Papers.arxiv_2510_26427.electric_wave_eq_2d` and `electric_wave_eq_2d_components`:
  charge-free 2D semi-discrete wave equation for the electric $1$-form $E$ and its five-point
  stencil component system, with sign counterexamples
  (`electric_wave_eq_2d_paper_sign_counterexample`,
  `electric_wave_eq_2d_components_paper_sign_counterexample`) and non-vacuity witness
  (`electric_wave_eq_2d_nonvacuous`).

## Source correspondence

- `Maxwell_arxiv.tex`, Section 4, Eqs. (4.1)–(4.9) (`Maxwell_arxiv.tex:684–748`).
-/

public section

namespace Papers.arxiv_2510_26427

/-- Two-dimensional integer grid $\mathbb{Z}^2$ indexing the cells of $C(2)$. -/
abbrev Grid2 := ℤ × ℤ

/-- Forward shift $\tau_1(k, s) = (k + 1, s)$ on $\mathbb{Z}^2$. -/
@[expose] def tau2D1 (p : Grid2) : Grid2 := (p.1 + 1, p.2)

/-- Forward shift $\tau_2(k, s) = (k, s + 1)$ on $\mathbb{Z}^2$. -/
@[expose] def tau2D2 (p : Grid2) : Grid2 := (p.1, p.2 + 1)

/-- Backward shift $\sigma_1(k, s) = (k - 1, s)$ on $\mathbb{Z}^2$. -/
@[expose] def sigma2D1 (p : Grid2) : Grid2 := (p.1 - 1, p.2)

/-- Backward shift $\sigma_2(k, s) = (k, s - 1)$ on $\mathbb{Z}^2$. -/
@[expose] def sigma2D2 (p : Grid2) : Grid2 := (p.1, p.2 - 1)

@[simp] theorem tau2D1_apply (k s : ℤ) : tau2D1 (k, s) = (k + 1, s) := rfl
@[simp] theorem tau2D2_apply (k s : ℤ) : tau2D2 (k, s) = (k, s + 1) := rfl
@[simp] theorem sigma2D1_apply (k s : ℤ) : sigma2D1 (k, s) = (k - 1, s) := rfl
@[simp] theorem sigma2D2_apply (k s : ℤ) : sigma2D2 (k, s) = (k, s - 1) := rfl

@[simp] theorem tau2D1_sigma2D1 (p : Grid2) : tau2D1 (sigma2D1 p) = p := by
  rcases p with ⟨k, s⟩; simp

@[simp] theorem sigma2D1_tau2D1 (p : Grid2) : sigma2D1 (tau2D1 p) = p := by
  rcases p with ⟨k, s⟩; simp

@[simp] theorem tau2D2_sigma2D2 (p : Grid2) : tau2D2 (sigma2D2 p) = p := by
  rcases p with ⟨k, s⟩; simp

@[simp] theorem sigma2D2_tau2D2 (p : Grid2) : sigma2D2 (tau2D2 p) = p := by
  rcases p with ⟨k, s⟩; simp

theorem tau2D1_tau2D2 (p : Grid2) : tau2D1 (tau2D2 p) = tau2D2 (tau2D1 p) := by
  rcases p with ⟨k, s⟩; rfl

theorem sigma2D1_sigma2D2 (p : Grid2) : sigma2D1 (sigma2D2 p) = sigma2D2 (sigma2D1 p) := by
  rcases p with ⟨k, s⟩; rfl

/-- Discrete $0$-form $H = \sum_{k,s} H_{k,s} x^{k,s} \in K^0(2)$. -/
abbrev Form2D0 := Grid2 → ℝ

/-- Discrete $1$-form $E = \sum_{k,s} (E^1_{k,s} e_1^{k,s} + E^2_{k,s} e_2^{k,s}) \in K^1(2)$. -/
@[ext]
structure Form2D1 where
  /-- Component along $e_1^{k,s}$. -/
  c1 : Grid2 → ℝ
  /-- Component along $e_2^{k,s}$. -/
  c2 : Grid2 → ℝ

/-- Discrete $2$-form $B = \sum_{k,s} B_{k,s} V^{k,s} \in K^2(2)$. -/
abbrev Form2D2 := Grid2 → ℝ

instance : Zero Form2D1 where
  zero := ⟨0, 0⟩

instance : Add Form2D1 where
  add A B := ⟨A.c1 + B.c1, A.c2 + B.c2⟩

instance : Neg Form2D1 where
  neg A := ⟨-A.c1, -A.c2⟩

instance : Sub Form2D1 where
  sub A B := ⟨A.c1 - B.c1, A.c2 - B.c2⟩

instance : SMul ℕ Form2D1 where
  smul n A := ⟨n • A.c1, n • A.c2⟩

instance : SMul ℤ Form2D1 where
  smul n A := ⟨n • A.c1, n • A.c2⟩

instance : SMul ℝ Form2D1 where
  smul r A := ⟨r • A.c1, r • A.c2⟩

@[simp] theorem Form2D1.zero_c1 : (0 : Form2D1).c1 = 0 := rfl
@[simp] theorem Form2D1.zero_c2 : (0 : Form2D1).c2 = 0 := rfl
@[simp] theorem Form2D1.add_c1 (A B : Form2D1) : (A + B).c1 = A.c1 + B.c1 := rfl
@[simp] theorem Form2D1.add_c2 (A B : Form2D1) : (A + B).c2 = A.c2 + B.c2 := rfl
@[simp] theorem Form2D1.neg_c1 (A : Form2D1) : (-A).c1 = -A.c1 := rfl
@[simp] theorem Form2D1.neg_c2 (A : Form2D1) : (-A).c2 = -A.c2 := rfl
@[simp] theorem Form2D1.sub_c1 (A B : Form2D1) : (A - B).c1 = A.c1 - B.c1 := rfl
@[simp] theorem Form2D1.sub_c2 (A B : Form2D1) : (A - B).c2 = A.c2 - B.c2 := rfl
@[simp] theorem Form2D1.smul_c1 (r : ℝ) (A : Form2D1) : (r • A).c1 = r • A.c1 := rfl
@[simp] theorem Form2D1.smul_c2 (r : ℝ) (A : Form2D1) : (r • A).c2 = r • A.c2 := rfl

instance : AddCommGroup Form2D1 where
  add_assoc A B C := by ext <;> apply add_assoc
  zero_add A := by ext <;> apply zero_add
  add_zero A := by ext <;> apply add_zero
  nsmul n A := n • A
  nsmul_zero A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid2 → ℝ)).nsmul_zero _) p
  nsmul_succ n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid2 → ℝ)).nsmul_succ _ _) p
  zsmul n A := n • A
  zsmul_zero' A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid2 → ℝ)).zsmul_zero' _) p
  zsmul_succ' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid2 → ℝ)).zsmul_succ' _ _) p
  zsmul_neg' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (Grid2 → ℝ)).zsmul_neg' _ _) p
  neg_add_cancel A := by ext <;> apply neg_add_cancel
  add_comm A B := by ext <;> apply add_comm
  sub_eq_add_neg A B := by ext <;> apply sub_eq_add_neg

instance : Module ℝ Form2D1 where
  one_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid2 → ℝ)).one_smul _) p
  mul_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid2 → ℝ)).mul_smul _ _ _) p
  smul_zero r := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid2 → ℝ)).smul_zero _) p
  smul_add r A B := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid2 → ℝ)).smul_add _ _ _) p
  add_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid2 → ℝ)).add_smul _ _ _) p
  zero_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (Grid2 → ℝ)).zero_smul _) p

/-- 2D forward difference $(\Delta_k f)(k, s) = f(k + 1, s) - f(k, s)$. -/
@[expose] def delta2D1 : (Grid2 → ℝ) →ₗ[ℝ] (Grid2 → ℝ) where
  toFun f p := f (tau2D1 p) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' r f := by ext p; simp; ring

/-- 2D forward difference $(\Delta_s f)(k, s) = f(k, s + 1) - f(k, s)$. -/
@[expose] def delta2D2 : (Grid2 → ℝ) →ₗ[ℝ] (Grid2 → ℝ) where
  toFun f p := f (tau2D2 p) - f p
  map_add' f g := by ext p; simp; ring
  map_smul' r f := by ext p; simp; ring

@[simp] theorem delta2D1_apply (f : Grid2 → ℝ) (p : Grid2) :
    delta2D1 f p = f (tau2D1 p) - f p := rfl
@[simp] theorem delta2D2_apply (f : Grid2 → ℝ) (p : Grid2) :
    delta2D2 f p = f (tau2D2 p) - f p := rfl

theorem delta2D1_delta2D2 (f : Grid2 → ℝ) : delta2D1 (delta2D2 f) = delta2D2 (delta2D1 f) := by
  ext p; simp [tau2D1_tau2D2]; ring

/-- 2D discrete exterior derivative $d^c : K^0(2) \to K^1(2)$. -/
@[expose] def dc2D0 : Form2D0 →ₗ[ℝ] Form2D1 where
  toFun H := ⟨delta2D1 H, delta2D2 H⟩
  map_add' H₁ H₂ := by ext <;> simp <;> ring
  map_smul' r H := by ext <;> simp <;> ring

/-- 2D discrete exterior derivative $d^c : K^1(2) \to K^2(2)$. -/
@[expose] def dc2D1 : Form2D1 →ₗ[ℝ] Form2D2 where
  toFun E := delta2D1 E.c2 - delta2D2 E.c1
  map_add' E₁ E₂ := by ext p; simp; ring
  map_smul' r E := by ext p; simp; ring

@[simp] theorem dc2D0_c1 (H : Form2D0) : (dc2D0 H).c1 = delta2D1 H := rfl
@[simp] theorem dc2D0_c2 (H : Form2D0) : (dc2D0 H).c2 = delta2D2 H := rfl
@[simp] theorem dc2D1_apply (E : Form2D1) : dc2D1 E = delta2D1 E.c2 - delta2D2 E.c1 := rfl

/-- Nilpotency $d^c(d^c H) = 0$ on 2D discrete $0$-forms. -/
theorem dc2D1_dc2D0 (H : Form2D0) : dc2D1 (dc2D0 H) = 0 := by
  ext p; simp [delta2D1_delta2D2]

/-- Two-dimensional discrete cochain complex $K(2) = K^0(2) \oplus K^1(2) \oplus K^2(2)$ as a
`CochainComplex (ModuleCat ℝ) ℕ`. -/
noncomputable def cochainComplex2D : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun n => match n with
      | 0 => ModuleCat.of ℝ Form2D0
      | 1 => ModuleCat.of ℝ Form2D1
      | 2 => ModuleCat.of ℝ Form2D2
      | _ + 3 => ModuleCat.of ℝ PUnit)
    (fun n => match n with
      | 0 => ModuleCat.ofHom dc2D0
      | 1 => ModuleCat.ofHom dc2D1
      | _ + 2 => 0)
    (fun n => by
      rcases n with _ | _ | n
      · dsimp only
        ext H
        exact congr_fun (dc2D1_dc2D0 H) _
      · dsimp only
        rfl
      · dsimp only
        rfl)

/-- 2D discrete Hodge star $\ast : K^0(2) \to K^2(2)$, $(\ast H)_{k,s} = H_{k,s}$. -/
@[expose] def star2D0 : Form2D0 →ₗ[ℝ] Form2D2 where
  toFun H := H
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 2D discrete Hodge star $\ast : K^1(2) \to K^1(2)$,
$\ast(E^1, E^2)_{k,s} = (-E^2_{k,\sigma s}, E^1_{\sigma k,s})$. -/
@[expose] def star2D1 : Form2D1 →ₗ[ℝ] Form2D1 where
  toFun E := ⟨fun p => -E.c2 (sigma2D2 p), fun p => E.c1 (sigma2D1 p)⟩
  map_add' E₁ E₂ := by ext <;> simp; ring
  map_smul' r E := by ext <;> simp

/-- 2D discrete Hodge star $\ast : K^2(2) \to K^0(2)$,
$(\ast B)_{k,s} = B_{\sigma k,\sigma s}$. -/
@[expose] def star2D2 : Form2D2 →ₗ[ℝ] Form2D0 where
  toFun B p := B (sigma2D1 (sigma2D2 p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem star2D0_apply (H : Form2D0) (p : Grid2) : star2D0 H p = H p := rfl
@[simp] theorem star2D1_c1 (E : Form2D1) (p : Grid2) :
    (star2D1 E).c1 p = -E.c2 (sigma2D2 p) := rfl
@[simp] theorem star2D1_c2 (E : Form2D1) (p : Grid2) :
    (star2D1 E).c2 p = E.c1 (sigma2D1 p) := rfl
@[simp] theorem star2D2_apply (B : Form2D2) (p : Grid2) :
    star2D2 B p = B (sigma2D1 (sigma2D2 p)) := rfl

/-- Inverse 2D discrete Hodge star $\ast^{-1} : K^2(2) \to K^0(2)$. -/
@[expose] def starInv2D0 : Form2D2 →ₗ[ℝ] Form2D0 where
  toFun B := B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse 2D discrete Hodge star $\ast^{-1} : K^1(2) \to K^1(2)$. -/
@[expose] def starInv2D1 : Form2D1 →ₗ[ℝ] Form2D1 where
  toFun E := ⟨fun p => E.c2 (tau2D1 p), fun p => -E.c1 (tau2D2 p)⟩
  map_add' E₁ E₂ := by ext <;> simp; ring
  map_smul' r E := by ext <;> simp

/-- Inverse 2D discrete Hodge star $\ast^{-1} : K^0(2) \to K^2(2)$. -/
@[expose] def starInv2D2 : Form2D0 →ₗ[ℝ] Form2D2 where
  toFun H p := H (tau2D1 (tau2D2 p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem starInv2D0_apply (B : Form2D2) (p : Grid2) : starInv2D0 B p = B p := rfl
@[simp] theorem starInv2D1_c1 (E : Form2D1) (p : Grid2) :
    (starInv2D1 E).c1 p = E.c2 (tau2D1 p) := rfl
@[simp] theorem starInv2D1_c2 (E : Form2D1) (p : Grid2) :
    (starInv2D1 E).c2 p = -E.c1 (tau2D2 p) := rfl
@[simp] theorem starInv2D2_apply (H : Form2D0) (p : Grid2) :
    starInv2D2 H p = H (tau2D1 (tau2D2 p)) := rfl

@[simp] theorem starInv2D0_star2D0 (H : Form2D0) : starInv2D0 (star2D0 H) = H := rfl
@[simp] theorem star2D0_starInv2D0 (B : Form2D2) : star2D0 (starInv2D0 B) = B := rfl

@[simp] theorem starInv2D1_star2D1 (E : Form2D1) : starInv2D1 (star2D1 E) = E := by
  cases E; ext p <;> simp

@[simp] theorem star2D1_starInv2D1 (E : Form2D1) : star2D1 (starInv2D1 E) = E := by
  cases E; ext p <;> simp

@[simp] theorem starInv2D2_star2D2 (B : Form2D2) : starInv2D2 (star2D2 B) = B := by
  ext p; simp [tau2D1_tau2D2]

@[simp] theorem star2D2_starInv2D2 (H : Form2D0) : star2D2 (starInv2D2 H) = H := by
  ext p; simp [sigma2D1_sigma2D2]

/-- Double Hodge star $\ast\ast$ on 2D $0$-forms shifts indices by $(-1, -1)$ with $+1$ sign. -/
theorem star2D2_star2D0_apply (H : Form2D0) (p : Grid2) :
    star2D2 (star2D0 H) p = H (sigma2D1 (sigma2D2 p)) := rfl

/-- Double Hodge star $\ast\ast$ on 2D $1$-forms shifts indices by $(-1, -1)$ with $-1$ sign. -/
theorem star2D1_star2D1_eq (E : Form2D1) :
    star2D1 (star2D1 E) =
      ⟨fun p => -E.c1 (sigma2D1 (sigma2D2 p)), fun p => -E.c2 (sigma2D1 (sigma2D2 p))⟩ := by
  cases E
  ext p
  · simp
  · simp [sigma2D1_sigma2D2]

/-- Double Hodge star $\ast\ast$ on 2D $2$-forms shifts indices by $(-1, -1)$ with $+1$ sign. -/
theorem star2D0_star2D2_apply (B : Form2D2) (p : Grid2) :
    star2D0 (star2D2 B) p = B (sigma2D1 (sigma2D2 p)) := rfl

/-- Anticommutation $d^c(\ast\ast H) = -\ast\ast(d^c H)$ on 2D discrete $0$-forms. -/
theorem dc2D0_star2D2_star2D0 (H : Form2D0) :
    dc2D0 (star2D2 (star2D0 H)) = -star2D1 (star2D1 (dc2D0 H)) := by
  ext p
  · rcases p with ⟨k, s⟩; simp [star2D1_star2D1_eq]
  · rcases p with ⟨k, s⟩; simp [star2D1_star2D1_eq]

/-- Anticommutation $d^c(\ast\ast E) = -\ast\ast(d^c E)$ on 2D discrete $1$-forms. -/
theorem dc2D1_star2D1_star2D1 (E : Form2D1) :
    dc2D1 (star2D1 (star2D1 E)) = -star2D0 (star2D2 (dc2D1 E)) := by
  ext p
  rcases p with ⟨k, s⟩
  simp [star2D1_star2D1_eq]
  ring

/-- 2D discrete codifferential $\delta^c = -\ast^{-1} d^c \ast : K^1(2) \to K^0(2)$. -/
def deltac2D1 : Form2D1 →ₗ[ℝ] Form2D0 :=
  -(starInv2D0 ∘ₗ dc2D1 ∘ₗ star2D1)

/-- 2D discrete codifferential $\delta^c = \ast^{-1} d^c \ast : K^2(2) \to K^1(2)$. -/
def deltac2D2 : Form2D2 →ₗ[ℝ] Form2D1 :=
  starInv2D1 ∘ₗ dc2D0 ∘ₗ star2D2

/-- 2D discrete Laplacian $\Delta^c = d^c \delta^c + \delta^c d^c : K^1(2) \to K^1(2)$. -/
def laplacian2D1 : Form2D1 →ₗ[ℝ] Form2D1 :=
  dc2D0 ∘ₗ deltac2D1 + deltac2D2 ∘ₗ dc2D1

/-- Pointwise time derivative $\frac{dH}{dt}$ of a time-dependent 2D $0$-form. -/
@[expose] noncomputable def dt2D0 (H : ℝ → Form2D0) (t : ℝ) : Form2D0 :=
  fun p => deriv (fun s => H s p) t

/-- Pointwise time derivative $\frac{dE}{dt}$ of a time-dependent 2D $1$-form. -/
@[expose] noncomputable def dt2D1 (E : ℝ → Form2D1) (t : ℝ) : Form2D1 where
  c1 p := deriv (fun s => (E s).c1 p) t
  c2 p := deriv (fun s => (E s).c2 p) t

/-- Pointwise time derivative $\frac{dB}{dt}$ of a time-dependent 2D $2$-form. -/
@[expose] noncomputable def dt2D2 (B : ℝ → Form2D2) (t : ℝ) : Form2D2 :=
  fun p => deriv (fun s => B s p) t

/-- Semi-discrete Maxwell's equations in two dimensions:
$d^c E = -\frac{dB}{dt}$, $d^c H = \frac{dD}{dt} + J$, and $d^c D = Q$. -/
structure IsSemiDiscreteMaxwell2D (E : ℝ → Form2D1) (H : ℝ → Form2D0)
    (D : ℝ → Form2D1) (B : ℝ → Form2D2) (J : ℝ → Form2D1) (Q : ℝ → Form2D2) : Prop where
  /-- 2D semi-discrete Faraday law $d^c E = -\frac{dB}{dt}$. -/
  faraday : ∀ t, dc2D1 (E t) = -dt2D2 B t
  /-- 2D semi-discrete Ampère law $d^c H = \frac{dD}{dt} + J$. -/
  ampere : ∀ t, dc2D0 (H t) = dt2D1 D t + J t
  /-- 2D discrete electric Gauss law $d^c D = Q$. -/
  gaussElectric : ∀ t, dc2D1 (D t) = Q t

/-- Pointwise differentiability in time of a 2D discrete $0$-form. -/
def Differentiable2D0 (H : ℝ → Form2D0) : Prop :=
  ∀ p, Differentiable ℝ (fun t => H t p)

/-- Pointwise differentiability in time of a 2D discrete $1$-form. -/
def Differentiable2D1 (E : ℝ → Form2D1) : Prop :=
  (∀ p, Differentiable ℝ (fun t => (E t).c1 p)) ∧
    (∀ p, Differentiable ℝ (fun t => (E t).c2 p))

/-- Pointwise differentiability in time of a 2D discrete $2$-form. -/
def Differentiable2D2 (B : ℝ → Form2D2) : Prop :=
  ∀ p, Differentiable ℝ (fun t => B t p)

private theorem deriv_const_mul_fun (a : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => a * f s) t = a * deriv f t := by
  exact deriv_const_mul a (hf t)

private theorem deriv_const_mul_neg_fun (a : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (fun s => a * -f s) t = -a * deriv f t := by
  have h1 : (fun s => a * -f s) = fun s => (-a) * f s := by ext s; ring
  rw [h1, deriv_const_mul (-a) (hf t), neg_mul]

private theorem deriv_neg_fun (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => -f s) t = -deriv f t := by
  have h1 : (fun s => -f s) = fun s => (-1 : ℝ) * f s := by ext s; ring
  rw [h1]
  have h2 : deriv (fun s => (-1 : ℝ) * f s) t = (-1 : ℝ) * deriv f t := by
    by_cases hf : DifferentiableAt ℝ f t
    · exact deriv_const_mul (-1 : ℝ) hf
    · rw [deriv_zero_of_not_differentiableAt hf]
      have hnot : ¬ DifferentiableAt ℝ (fun s => (-1 : ℝ) * f s) t := by
        intro hmul
        have h3 : f = fun s => (-1 : ℝ) * ((-1 : ℝ) * f s) := by ext s; ring
        rw [h3] at hf
        exact hf (hmul.const_mul (-1 : ℝ))
      rw [deriv_zero_of_not_differentiableAt hnot, mul_zero]
  linarith

private theorem deriv_sub_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) : deriv (fun s => f s - g s) t = deriv f t - deriv g t := by
  exact deriv_sub (hf t) (hg t)

private theorem deriv_add_fun {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) : deriv (fun s => f s + g s) t = deriv f t + deriv g t := by
  exact deriv_add (hf t) (hg t)

/-- Two-dimensional semi-discrete wave equation for the electric $1$-form $E$ in a charge-free
region ($Q = 0$) with $\mu_0 \varepsilon_0 = 1 / c^2$:
$\Delta^c E - \frac{1}{c^2} \frac{d^2(\ast\ast E)}{dt^2} = \mu_0 \ast \frac{dJ}{dt}$. -/
theorem electric_wave_eq_2d {E D J : ℝ → Form2D1} {H : ℝ → Form2D0} {B : ℝ → Form2D2}
    {ε₀ μ₀ c : ℝ} (hε : ε₀ ≠ 0) (hc : μ₀ * ε₀ = 1 / c ^ 2)
    (hmax : IsSemiDiscreteMaxwell2D E H D B J 0)
    (hD : ∀ t, D t = ε₀ • star2D1 (E t))
    (hB : ∀ t, B t = μ₀ • star2D0 (H t))
    (hE : Differentiable2D1 E) (hEdt : Differentiable2D1 (dt2D1 E))
    (hH : Differentiable2D0 H) (hJ : Differentiable2D1 J) (t : ℝ) :
    laplacian2D1 (E t) - (1 / c ^ 2) • dt2D1 (dt2D1 (fun s => star2D1 (star2D1 (E s)))) t =
      μ₀ • star2D1 (dt2D1 J t) := by
  have hdelE : deltac2D1 (E t) = 0 := by
    have hg := hmax.gaussElectric t
    rw [hD t, map_smul] at hg
    simp only [Pi.zero_apply] at hg
    have hzero : dc2D1 (star2D1 (E t)) = 0 := (smul_eq_zero.mp hg).resolve_left hε
    unfold deltac2D1
    simp [hzero]
  have hlap : laplacian2D1 (E t) = deltac2D2 (dc2D1 (E t)) := by
    unfold laplacian2D1
    simp [hdelE]
  have hdtB : dt2D2 B t = μ₀ • star2D0 (dt2D0 H t) := by
    ext p
    have hBp : (fun s => B s p) = fun s => μ₀ * H s p := by
      ext s; simp [hB s]
    simp only [dt2D2, hBp, Form2D2, Pi.smul_apply, star2D0_apply, smul_eq_mul, dt2D0]
    exact deriv_const_mul_fun μ₀ (hH p) t
  have hfar := hmax.faraday t
  rw [hdtB] at hfar
  have hstep1 : deltac2D2 (dc2D1 (E t)) = μ₀ • star2D1 (dc2D0 (dt2D0 H t)) := by
    rw [hfar]
    unfold deltac2D2
    simp only [map_neg, map_smul, LinearMap.comp_apply]
    have hcomm : dc2D0 (star2D2 (star2D0 (dt2D0 H t))) =
        -star2D1 (star2D1 (dc2D0 (dt2D0 H t))) :=
      dc2D0_star2D2_star2D0 (dt2D0 H t)
    rw [hcomm]
    simp [starInv2D1_star2D1]
  have hdtD_c1 : ∀ p, (fun s => (dt2D1 D s).c1 p) =
      fun s => -ε₀ * (dt2D1 E s).c2 (sigma2D2 p) := by
    intro p; ext s
    have hDp : (fun u => (D u).c1 p) = fun u => ε₀ * -(E u).c2 (sigma2D2 p) := by
      ext u; simp [hD u]
    change deriv (fun u => (D u).c1 p) s = -ε₀ * (dt2D1 E s).c2 (sigma2D2 p)
    rw [hDp]
    exact deriv_const_mul_neg_fun ε₀ (hE.2 (sigma2D2 p)) s
  have hdtD_c2 : ∀ p, (fun s => (dt2D1 D s).c2 p) =
      fun s => ε₀ * (dt2D1 E s).c1 (sigma2D1 p) := by
    intro p; ext s
    have hDp : (fun u => (D u).c2 p) = fun u => ε₀ * (E u).c1 (sigma2D1 p) := by
      ext u; simp [hD u]
    change deriv (fun u => (D u).c2 p) s = ε₀ * (dt2D1 E s).c1 (sigma2D1 p)
    rw [hDp]
    exact deriv_const_mul_fun ε₀ (hE.1 (sigma2D1 p)) s
  have hdtH : dc2D0 (dt2D0 H t) = dt2D1 (dt2D1 D) t + dt2D1 J t := by
    have hamp : ∀ s, dc2D0 (H s) = dt2D1 D s + J s := hmax.ampere
    have hdiffD : Differentiable2D1 (dt2D1 D) := by
      refine ⟨fun p => ?_, fun p => ?_⟩
      · rw [hdtD_c1 p]; exact (hEdt.2 (sigma2D2 p)).const_mul (-ε₀)
      · rw [hdtD_c2 p]; exact (hEdt.1 (sigma2D1 p)).const_mul ε₀
    ext p
    · have hc1 : (fun s => (dc2D0 (H s)).c1 p) =
          fun s => (dt2D1 D s).c1 p + (J s).c1 p := by
        ext s; exact congr_fun (congr_arg Form2D1.c1 (hamp s)) p
      have hderiv := congr_arg (fun f => deriv f t) hc1
      simp only [dc2D0_c1, delta2D1_apply] at hderiv
      rw [deriv_sub_fun (hH (tau2D1 p)) (hH p) t,
        deriv_add_fun (hdiffD.1 p) (hJ.1 p) t] at hderiv
      exact hderiv
    · have hc2 : (fun s => (dc2D0 (H s)).c2 p) =
          fun s => (dt2D1 D s).c2 p + (J s).c2 p := by
        ext s; exact congr_fun (congr_arg Form2D1.c2 (hamp s)) p
      have hderiv := congr_arg (fun f => deriv f t) hc2
      simp only [dc2D0_c2, delta2D2_apply] at hderiv
      rw [deriv_sub_fun (hH (tau2D2 p)) (hH p) t,
        deriv_add_fun (hdiffD.2 p) (hJ.2 p) t] at hderiv
      exact hderiv
  have hdtD2 : dt2D1 (dt2D1 D) t = ε₀ • star2D1 (dt2D1 (dt2D1 E) t) := by
    ext p
    · have h1 : (fun s => (dt2D1 D s).c1 p) =
          fun s => -ε₀ * (dt2D1 E s).c2 (sigma2D2 p) := by
        ext s
        have hDp : (fun u => (D u).c1 p) = fun u => ε₀ * -(E u).c2 (sigma2D2 p) := by
          ext u; simp [hD u]
        simp only [dt2D1, hDp]
        exact deriv_const_mul_neg_fun ε₀ (hE.2 (sigma2D2 p)) s
      change deriv (fun s => (dt2D1 D s).c1 p) t =
        (ε₀ • star2D1 (dt2D1 (dt2D1 E) t)).c1 p
      rw [h1, deriv_const_mul_fun (-ε₀) (hEdt.2 (sigma2D2 p)) t]
      simp only [neg_mul, Form2D1.smul_c1, Pi.smul_apply, star2D1_c1, smul_eq_mul, mul_neg,
        neg_inj, mul_eq_mul_left_iff]
      left; rfl
    · have h2 : (fun s => (dt2D1 D s).c2 p) =
          fun s => ε₀ * (dt2D1 E s).c1 (sigma2D1 p) := by
        ext s
        have hDp : (fun u => (D u).c2 p) = fun u => ε₀ * (E u).c1 (sigma2D1 p) := by
          ext u; simp [hD u]
        simp only [dt2D1, hDp]
        exact deriv_const_mul_fun ε₀ (hE.1 (sigma2D1 p)) s
      change deriv (fun s => (dt2D1 D s).c2 p) t =
        (ε₀ • star2D1 (dt2D1 (dt2D1 E) t)).c2 p
      rw [h2, deriv_const_mul_fun ε₀ (hEdt.1 (sigma2D1 p)) t]
      simp only [Form2D1.smul_c2, Pi.smul_apply, star2D1_c2, smul_eq_mul, mul_eq_mul_left_iff]
      left; rfl
  have hstar2dt : dt2D1 (dt2D1 (fun s => star2D1 (star2D1 (E s)))) t =
      star2D1 (star2D1 (dt2D1 (dt2D1 E) t)) := by
    ext p
    · have h1 : (fun s => (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c1 p) =
          fun s => -(dt2D1 E s).c1 (sigma2D1 (sigma2D2 p)) := by
        ext s
        have hsp : (fun u => (star2D1 (star2D1 (E u))).c1 p) =
            fun u => -(E u).c1 (sigma2D1 (sigma2D2 p)) := by
          ext u; simp [star2D1_star2D1_eq]
        simp only [dt2D1, hsp]
        exact deriv_neg_fun _ s
      change deriv (fun s => (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c1 p) t =
        (star2D1 (star2D1 (dt2D1 (dt2D1 E) t))).c1 p
      rw [h1, deriv_neg_fun _ t]
      simp [star2D1_star2D1_eq]
      rfl
    · have h2 : (fun s => (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c2 p) =
          fun s => -(dt2D1 E s).c2 (sigma2D1 (sigma2D2 p)) := by
        ext s
        have hsp : (fun u => (star2D1 (star2D1 (E u))).c2 p) =
            fun u => -(E u).c2 (sigma2D1 (sigma2D2 p)) := by
          ext u; simp [star2D1_star2D1_eq]
        simp only [dt2D1, hsp]
        exact deriv_neg_fun _ s
      change deriv (fun s => (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c2 p) t =
        (star2D1 (star2D1 (dt2D1 (dt2D1 E) t))).c2 p
      rw [h2, deriv_neg_fun _ t]
      simp [star2D1_star2D1_eq]
      rfl
  rw [hlap, hstep1, hdtH, hdtD2, hstar2dt, ← hc]
  ext p
  · simp [star2D1_star2D1_eq]; ring
  · simp [star2D1_star2D1_eq]; ring

/-- Component-wise five-point stencil form of the 2D semi-discrete wave equation for the
electric field $E = (E^1, E^2)$. -/
theorem electric_wave_eq_2d_components {E D J : ℝ → Form2D1} {H : ℝ → Form2D0} {B : ℝ → Form2D2}
    {ε₀ μ₀ c : ℝ} (hε : ε₀ ≠ 0) (hc : μ₀ * ε₀ = 1 / c ^ 2)
    (hmax : IsSemiDiscreteMaxwell2D E H D B J 0)
    (hD : ∀ t, D t = ε₀ • star2D1 (E t))
    (hB : ∀ t, B t = μ₀ • star2D0 (H t))
    (hE : Differentiable2D1 E) (hEdt : Differentiable2D1 (dt2D1 E))
    (hH : Differentiable2D0 H) (hJ : Differentiable2D1 J) (t : ℝ) (k s : ℤ) :
    (4 * (E t).c1 (k, s) - (E t).c1 (k - 1, s) - (E t).c1 (k, s - 1) -
      (E t).c1 (k + 1, s) - (E t).c1 (k, s + 1) +
      (1 / c ^ 2) * (dt2D1 (dt2D1 E) t).c1 (k - 1, s - 1) =
      -μ₀ * (dt2D1 J t).c2 (k, s - 1)) ∧
    (4 * (E t).c2 (k, s) - (E t).c2 (k - 1, s) - (E t).c2 (k, s - 1) -
      (E t).c2 (k + 1, s) - (E t).c2 (k, s + 1) +
      (1 / c ^ 2) * (dt2D1 (dt2D1 E) t).c2 (k - 1, s - 1) =
      μ₀ * (dt2D1 J t).c1 (k - 1, s)) := by
  have hwave := electric_wave_eq_2d hε hc hmax hD hB hE hEdt hH hJ t
  have hdt1 : (dt2D1 (dt2D1 (fun u => star2D1 (star2D1 (E u)))) t).c1 (k, s) =
      -(dt2D1 (dt2D1 E) t).c1 (k - 1, s - 1) := by
    have h1 : (fun u => (dt2D1 (fun w => star2D1 (star2D1 (E w))) u).c1 (k, s)) =
        fun u => -(dt2D1 E u).c1 (k - 1, s - 1) := by
      ext u
      have hsp : (fun w => (star2D1 (star2D1 (E w))).c1 (k, s)) =
          fun w => -(E w).c1 (k - 1, s - 1) := by
        ext w; simp [star2D1_star2D1_eq]
      simp only [dt2D1, hsp]
      exact deriv_neg_fun _ u
    change deriv (fun u => (dt2D1 (fun w => star2D1 (star2D1 (E w))) u).c1 (k, s)) t =
      -(dt2D1 (dt2D1 E) t).c1 (k - 1, s - 1)
    rw [h1]
    exact deriv_neg_fun _ t
  have hdt2 : (dt2D1 (dt2D1 (fun u => star2D1 (star2D1 (E u)))) t).c2 (k, s) =
      -(dt2D1 (dt2D1 E) t).c2 (k - 1, s - 1) := by
    have h2 : (fun u => (dt2D1 (fun w => star2D1 (star2D1 (E w))) u).c2 (k, s)) =
        fun u => -(dt2D1 E u).c2 (k - 1, s - 1) := by
      ext u
      have hsp : (fun w => (star2D1 (star2D1 (E w))).c2 (k, s)) =
          fun w => -(E w).c2 (k - 1, s - 1) := by
        ext w; simp [star2D1_star2D1_eq]
      simp only [dt2D1, hsp]
      exact deriv_neg_fun _ u
    change deriv (fun u => (dt2D1 (fun w => star2D1 (star2D1 (E w))) u).c2 (k, s)) t =
      -(dt2D1 (dt2D1 E) t).c2 (k - 1, s - 1)
    rw [h2]
    exact deriv_neg_fun _ t
  have hw1 := congr_fun (congr_arg Form2D1.c1 hwave) (k, s)
  have hw2 := congr_fun (congr_arg Form2D1.c2 hwave) (k, s)
  simp only [Form2D1.sub_c1, Form2D1.sub_c2, Form2D1.smul_c1, Form2D1.smul_c2, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hdt1, hdt2, one_div] at hw1 hw2
  simp [laplacian2D1, deltac2D1, deltac2D2] at hw1 hw2
  simp only [one_div]
  refine ⟨?_, ?_⟩ <;> linarith

/-- Counterexample showing that the plus sign $+\frac{1}{c^2}\frac{d^2(\ast\ast E)}{dt^2}$
printed in `Maxwell_arxiv.tex:740` fails on an explicit charge-free 2D Maxwell solution
($E(t) = (\cos t, 0)$, $H = 0$, $B = 0$, $D(t) = (0, \cos t)$, $J(t) = (0, \sin t)$,
$\varepsilon_0 = \mu_0 = c = 1$): at $t = 0$, the plus-sign left-hand side evaluates to $+1$
whereas $\mu_0 \ast \frac{dJ}{dt}(0)$ evaluates to $-1$. -/
theorem electric_wave_eq_2d_paper_sign_counterexample :
    ∃ (E D J : ℝ → Form2D1) (H : ℝ → Form2D0) (B : ℝ → Form2D2),
      IsSemiDiscreteMaxwell2D E H D B J 0 ∧
      (∀ t, D t = (1 : ℝ) • star2D1 (E t)) ∧
      (∀ t, B t = (1 : ℝ) • star2D0 (H t)) ∧
      Differentiable2D1 E ∧ Differentiable2D1 (dt2D1 E) ∧
      Differentiable2D0 H ∧ Differentiable2D1 J ∧
      (laplacian2D1 (E 0) +
        (1 / (1 : ℝ) ^ 2) • dt2D1 (dt2D1 (fun s => star2D1 (star2D1 (E s)))) 0) ≠
        (1 : ℝ) • star2D1 (dt2D1 J 0) := by
  let E : ℝ → Form2D1 := fun t => ⟨fun _ => Real.cos t, fun _ => 0⟩
  let H : ℝ → Form2D0 := fun _ _ => 0
  let B : ℝ → Form2D2 := fun _ _ => 0
  let D : ℝ → Form2D1 := fun t => ⟨fun _ => 0, fun _ => Real.cos t⟩
  let J : ℝ → Form2D1 := fun t => ⟨fun _ => 0, fun _ => Real.sin t⟩
  have hdtD : ∀ t, dt2D1 D t = ⟨fun _ => 0, fun _ => -Real.sin t⟩ := by
    intro t
    ext p
    · simp [D, dt2D1]
    · simp [D, dt2D1, Real.deriv_cos]
  have hdtE : ∀ t, dt2D1 E t = ⟨fun _ => -Real.sin t, fun _ => 0⟩ := by
    intro t
    ext p
    · simp [E, dt2D1, Real.deriv_cos]
    · simp [E, dt2D1]
  have hdtJ : ∀ t, dt2D1 J t = ⟨fun _ => 0, fun _ => Real.cos t⟩ := by
    intro t
    ext p
    · simp [J, dt2D1]
    · simp [J, dt2D1, Real.deriv_sin]
  refine ⟨E, D, J, H, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · ext p
      simp [E, B, dc2D1, delta2D1, delta2D2, dt2D2]
    · ext p
      · simp [H, J, dc2D0, delta2D1, hdtD t]
      · simp [H, J, dc2D0, delta2D2, hdtD t]
    · ext p
      simp [D, dc2D1, delta2D1, delta2D2]
  · intro t
    ext p
    · simp [E, D, star2D1]
    · simp [E, D, star2D1]
  · intro t
    ext p
    simp [H, B, star2D0]
  · refine ⟨fun _ => Real.differentiable_cos, fun _ => differentiable_const 0⟩
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have hc : (fun t => (dt2D1 E t).c1 ‹_›) = fun t => -Real.sin t := by
        ext t; simp [hdtE t]
      rw [hc]
      exact Real.differentiable_sin.neg
    · have hc : (fun t => (dt2D1 E t).c2 ‹_›) = fun _ => 0 := by
        ext t; simp [hdtE t]
      rw [hc]
      exact differentiable_const 0
  · exact fun _ => differentiable_const 0
  · refine ⟨fun _ => differentiable_const 0, fun _ => Real.differentiable_sin⟩
  · intro heq
    have hc1 := congr_fun (congr_arg Form2D1.c1 heq) (0, 0)
    have hstar2 : ∀ s, (star2D1 (star2D1 (E s))).c1 (0, 0) = -Real.cos s := by
      intro s; simp [E, star2D1_star2D1_eq]
    have hdt_star2_1 : ∀ s, (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c1 (0, 0) =
        Real.sin s := by
      intro s
      change deriv (fun u => (star2D1 (star2D1 (E u))).c1 (0, 0)) s = Real.sin s
      have hfn : (fun u => (star2D1 (star2D1 (E u))).c1 (0, 0)) = fun u => -Real.cos u := by
        ext u; exact hstar2 u
      rw [hfn, deriv_neg_fun, Real.deriv_cos, neg_neg]
    have hdt_star2_2 :
        (dt2D1 (dt2D1 (fun u => star2D1 (star2D1 (E u)))) 0).c1 (0, 0) = 1 := by
      change deriv (fun s => (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c1 (0, 0)) 0 = 1
      have hfn : (fun s => (dt2D1 (fun u => star2D1 (star2D1 (E u))) s).c1 (0, 0)) =
          fun s => Real.sin s := by
        ext s; exact hdt_star2_1 s
      rw [hfn, Real.deriv_sin, Real.cos_zero]
    simp only [Form2D1.add_c1, Form2D1.smul_c1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hdt_star2_2, hdtJ 0] at hc1
    simp [E, laplacian2D1, deltac2D1, deltac2D2, star2D1] at hc1
    linarith

/-- Component-wise difference-differential equivalence for 2D Faraday's law
$d^c E = -\frac{dB}{dt}$. -/
theorem faraday_2d_iff_components (E : ℝ → Form2D1) (B : ℝ → Form2D2) :
    (∀ t, dc2D1 (E t) = -dt2D2 B t) ↔
      (∀ t (k s : ℤ),
        delta2D1 (E t).c2 (k, s) - delta2D2 (E t).c1 (k, s) = -dt2D2 B t (k, s)) :=
  ⟨fun h t k s => congr_fun (h t) (k, s), fun h t => by ext ⟨k, s⟩; exact h t k s⟩

/-- Component-wise representation of 2D discrete electric Gauss's law $d^c D = Q$. -/
theorem gauss_electric_2d_iff (D : ℝ → Form2D1) (Q : ℝ → Form2D2) :
    (∀ t, dc2D1 (D t) = Q t) ↔
      (∀ t (k s : ℤ),
        delta2D1 (D t).c2 (k, s) - delta2D2 (D t).c1 (k, s) = Q t (k, s)) :=
  ⟨fun h t k s => congr_fun (h t) (k, s), fun h t => by ext ⟨k, s⟩; exact h t k s⟩

/-- Component-wise difference-differential equivalence for 2D Ampère's law
$d^c H = \frac{dD}{dt} + J$. -/
theorem ampere_2d_iff_components (H : ℝ → Form2D0) (D J : ℝ → Form2D1) :
    (∀ t, dc2D0 (H t) = dt2D1 D t + J t) ↔
      (∀ t (k s : ℤ),
        delta2D1 (H t) (k, s) = (dt2D1 D t).c1 (k, s) + (J t).c1 (k, s) ∧
        delta2D2 (H t) (k, s) = (dt2D1 D t).c2 (k, s) + (J t).c2 (k, s)) :=
  ⟨fun h t k s => ⟨congr_fun (congr_arg Form2D1.c1 (h t)) (k, s),
    congr_fun (congr_arg Form2D1.c2 (h t)) (k, s)⟩,
    fun h t => by ext ⟨k, s⟩; exacts [(h t k s).1, (h t k s).2]⟩

/-- Component-wise form of the 2D electric constitutive relation $D = \varepsilon_0 \ast E$. -/
theorem constitutive_D_2d_iff (E D : ℝ → Form2D1) (ε₀ : ℝ) :
    (∀ t, D t = ε₀ • star2D1 (E t)) ↔
      (∀ t (k s : ℤ),
        (D t).c1 (k, s) = -ε₀ * (E t).c2 (k, s - 1) ∧
        (D t).c2 (k, s) = ε₀ * (E t).c1 (k - 1, s)) := by
  refine ⟨fun h t k s => ?_, fun h t => ?_⟩
  · have h1 := congr_fun (congr_arg Form2D1.c1 (h t)) (k, s)
    have h2 := congr_fun (congr_arg Form2D1.c2 (h t)) (k, s)
    simp only [Form2D1.smul_c1, Form2D1.smul_c2, Pi.smul_apply, star2D1_c1, star2D1_c2,
      sigma2D2_apply, sigma2D1_apply, smul_eq_mul] at h1 h2
    exact ⟨by linarith, h2⟩
  · ext ⟨k, s⟩
    · simp only [Form2D1.smul_c1, Pi.smul_apply, star2D1_c1, sigma2D2_apply, smul_eq_mul]
      linarith [(h t k s).1]
    · simp only [Form2D1.smul_c2, Pi.smul_apply, star2D1_c2, sigma2D1_apply, smul_eq_mul]
      exact (h t k s).2

/-- Component-wise form of the 2D magnetic constitutive relation $B = \mu_0 \ast H$. -/
theorem constitutive_B_2d_iff (H : ℝ → Form2D0) (B : ℝ → Form2D2) (μ₀ : ℝ) :
    (∀ t, B t = μ₀ • star2D0 (H t)) ↔ (∀ t (k s : ℤ), B t (k, s) = μ₀ * H t (k, s)) :=
  ⟨fun h t k s => congr_fun (h t) (k, s), fun h t => by ext ⟨k, s⟩; exact h t k s⟩

/-- Component-level counterexample showing that the minus sign
$-\frac{1}{c^2}\frac{d^2 E^1_{\sigma k, \sigma s}}{dt^2}$ printed in the five-point stencil
of `Maxwell_arxiv.tex:744–745` fails at $t = 0$, $(k, s) = (0, 0)$ on the explicit charge-free
2D Maxwell solution ($E(t) = (\cos t, 0)$, $H = 0$, $B = 0$, $D(t) = (0, \cos t)$,
$J(t) = (0, \sin t)$, $\varepsilon_0 = \mu_0 = c = 1$): $\mathrm{LHS} = +1 \neq -1 =
\mathrm{RHS}$. -/
theorem electric_wave_eq_2d_components_paper_sign_counterexample :
    ∃ (E D J : ℝ → Form2D1) (H : ℝ → Form2D0) (B : ℝ → Form2D2),
      IsSemiDiscreteMaxwell2D E H D B J 0 ∧
      (∀ t, D t = (1 : ℝ) • star2D1 (E t)) ∧
      (∀ t, B t = (1 : ℝ) • star2D0 (H t)) ∧
      Differentiable2D1 E ∧ Differentiable2D1 (dt2D1 E) ∧
      Differentiable2D0 H ∧ Differentiable2D1 J ∧
      4 * (E 0).c1 (0, 0) - (E 0).c1 (0 - 1, 0) - (E 0).c1 (0, 0 - 1) -
        (E 0).c1 (0 + 1, 0) - (E 0).c1 (0, 0 + 1) -
        (1 / (1 : ℝ) ^ 2) * (dt2D1 (dt2D1 E) 0).c1 (0 - 1, 0 - 1) ≠
        -(1 : ℝ) * (dt2D1 J 0).c2 (0, 0 - 1) := by
  let E : ℝ → Form2D1 := fun t => ⟨fun _ => Real.cos t, fun _ => 0⟩
  let H : ℝ → Form2D0 := fun _ _ => 0
  let B : ℝ → Form2D2 := fun _ _ => 0
  let D : ℝ → Form2D1 := fun t => ⟨fun _ => 0, fun _ => Real.cos t⟩
  let J : ℝ → Form2D1 := fun t => ⟨fun _ => 0, fun _ => Real.sin t⟩
  have hdtD : ∀ t, dt2D1 D t = ⟨fun _ => 0, fun _ => -Real.sin t⟩ := fun t => by
    ext p <;> simp [D, dt2D1, Real.deriv_cos]
  have hdtE : ∀ t, dt2D1 E t = ⟨fun _ => -Real.sin t, fun _ => 0⟩ := fun t => by
    ext p <;> simp [E, dt2D1, Real.deriv_cos]
  have hdtJ : ∀ t, dt2D1 J t = ⟨fun _ => 0, fun _ => Real.cos t⟩ := fun t => by
    ext p <;> simp [J, dt2D1, Real.deriv_sin]
  refine ⟨E, D, J, H, B, ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_, fun t => ?_,
    ⟨fun _ => Real.differentiable_cos, fun _ => differentiable_const 0⟩,
    ⟨fun p => ?_, fun p => ?_⟩, fun _ => differentiable_const 0,
    ⟨fun _ => differentiable_const 0, fun _ => Real.differentiable_sin⟩, ?_⟩
  · ext p; simp [E, B, dc2D1, delta2D1, delta2D2, dt2D2]
  · ext p <;> simp [H, J, dc2D0, delta2D1, delta2D2, hdtD t]
  · ext p; simp [D, dc2D1, delta2D1, delta2D2]
  · ext p <;> simp [E, D, star2D1]
  · ext p; simp [H, B, star2D0]
  · simp [hdtE]
  · simp [hdtE]
  · have hdt2E : (dt2D1 (dt2D1 E) 0).c1 (0 - 1, 0 - 1) = -1 := by
      change deriv (fun s => (dt2D1 E s).c1 (0 - 1, 0 - 1)) 0 = -1
      simp [hdtE, deriv_neg_fun, Real.deriv_sin]
    rw [hdt2E, hdtJ 0]; simp [E]; norm_num

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for
`electric_wave_eq_2d` with $\varepsilon_0 = \mu_0 = c = 1$ and non-vanishing fields
$E, H, D, B, J$. -/
theorem electric_wave_eq_2d_nonvacuous :
    ∃ (E D J : ℝ → Form2D1) (H : ℝ → Form2D0) (B : ℝ → Form2D2) (ε₀ μ₀ c : ℝ),
      ε₀ > 0 ∧ μ₀ > 0 ∧ c > 0 ∧ μ₀ * ε₀ = 1 / c ^ 2 ∧
      IsSemiDiscreteMaxwell2D E H D B J 0 ∧
      (∀ t, D t = ε₀ • star2D1 (E t)) ∧
      (∀ t, B t = μ₀ • star2D0 (H t)) ∧
      Differentiable2D1 E ∧ Differentiable2D1 (dt2D1 E) ∧
      Differentiable2D0 H ∧ Differentiable2D1 J ∧
      E ≠ 0 ∧ H ≠ 0 ∧ D ≠ 0 ∧ B ≠ 0 ∧ J ≠ 0 := by
  let E : ℝ → Form2D1 := fun t => ⟨fun _ => 0, fun p => (p.1 : ℝ) * Real.sin t⟩
  let H : ℝ → Form2D0 := fun t _ => Real.cos t
  let B : ℝ → Form2D2 := fun t _ => Real.cos t
  let D : ℝ → Form2D1 := fun t => ⟨fun p => -(p.1 : ℝ) * Real.sin t, fun _ => 0⟩
  let J : ℝ → Form2D1 := fun t => ⟨fun p => (p.1 : ℝ) * Real.cos t, fun _ => 0⟩
  have hdtE : ∀ t, dt2D1 E t = ⟨fun _ => 0, fun p => (p.1 : ℝ) * Real.cos t⟩ :=
    fun t => by ext p <;> simp [E, dt2D1, Real.deriv_sin]
  have hdtD : ∀ t, dt2D1 D t = ⟨fun p => -(p.1 : ℝ) * Real.cos t, fun _ => 0⟩ :=
    fun t => by ext p <;> simp [D, dt2D1, Real.deriv_sin]
  have hdtB : ∀ t, dt2D2 B t = fun _ => -Real.sin t :=
    fun t => by ext p; simp [B, dt2D2, Real.deriv_cos]
  have hsin : ∃ t, Real.sin t ≠ 0 := by
    by_contra h; push Not at h
    have hd : deriv Real.sin 0 = 0 := by simp [show Real.sin = 0 from funext h]
    rw [Real.deriv_sin, Real.cos_zero] at hd; norm_num at hd
  rcases hsin with ⟨t₀, ht₀⟩
  refine ⟨E, D, J, H, B, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_, fun t => ?_,
    ⟨fun _ => differentiable_const 0, fun p => Real.differentiable_sin.const_mul (p.1 : ℝ)⟩,
    ⟨fun p => ?_, fun p => ?_⟩, fun _ => Real.differentiable_cos,
    ⟨fun p => Real.differentiable_cos.const_mul (p.1 : ℝ), fun _ => differentiable_const 0⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨k, s⟩; simp [E, dc2D1, delta2D1, delta2D2, hdtB t]; ring
  · ext ⟨k, s⟩ <;> simp [H, J, dc2D0, delta2D1, delta2D2, hdtD t]
  · ext ⟨k, s⟩; simp [D, dc2D1, delta2D1, delta2D2]
  · ext ⟨k, s⟩ <;> simp [E, D, star2D1]
  · ext ⟨k, s⟩; simp [H, B, star2D0]
  · simp [hdtE]
  · simp [hdtE, Real.differentiable_cos.const_mul]
  · intro h; exact ht₀ (by simpa [E] using congr_arg (fun f => (f t₀).c2 (1, 0)) h)
  · intro h; have hc := congr_arg (fun f => f 0 (0, 0)) h; simp [H] at hc
  · intro h; exact ht₀ (by simpa [D] using congr_arg (fun f => (f t₀).c1 (1, 0)) h)
  · intro h; have hc := congr_arg (fun f => f 0 (0, 0)) h; simp [B] at hc
  · intro h; have hc := congr_arg (fun f => (f 0).c1 (1, 0)) h; simp [J] at hc

attribute [nolint defsWithUnderscore] Grid2 tau2D1 tau2D2 sigma2D1 sigma2D2
  Form2D0 Form2D1.c1 Form2D1.c2 Form2D2
  instZeroForm2D1 instAddForm2D1 instNegForm2D1 instSubForm2D1
  instSMulNatForm2D1 instSMulIntForm2D1 instSMulRealForm2D1
  instAddCommGroupForm2D1 instModuleRealForm2D1
  delta2D1 delta2D2 dc2D0 dc2D1 cochainComplex2D
  star2D0 star2D1 star2D2 starInv2D0 starInv2D1 starInv2D2
  deltac2D1 deltac2D2 laplacian2D1 dt2D0 dt2D1 dt2D2
  Differentiable2D0 Differentiable2D1 Differentiable2D2

end Papers.arxiv_2510_26427
