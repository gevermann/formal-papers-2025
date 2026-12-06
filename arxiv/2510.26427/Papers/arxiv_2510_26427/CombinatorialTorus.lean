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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2510_26427.Maxwell2D

/-!
# Semi-Discrete Maxwell's Equations on the Combinatorial Torus

Formalization of the combinatorial torus $C(T)$, its cochain complex $K(T)$, the matrix formulation
of the charge-free natural-unit semi-discrete Maxwell system, rank-3 constraint reduction,
spectral decomposition, and general analytical solution from Section 4 of Volodymyr Sushch,
*On a semi-discrete model of Maxwell's equations in three and two dimensions*
(`arXiv:2510.26427v1`).

## Main declarations

- `Papers.arxiv_2510_26427.TorusIdx`, `TorusForm0`, `TorusForm1`, `TorusForm2`: periodic
  $2 \times 2$ cell index $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ and discrete
  $r$-forms ($r = 0, 1, 2$) on $K(T)$.
- `Papers.arxiv_2510_26427.dcTorus0`, `dcTorus1`, `cochainComplexTorus`: discrete coboundary
  operators on $K(T)$ with $d^c \circ d^c = 0$ (`dcTorus1_dcTorus0`), intertwined with $K(2)$ via
  periodic embedding (`torusToForm2D0`, `torusToForm2D1`, `torusToForm2D2`).
- `Papers.arxiv_2510_26427.IsSemiDiscreteMaxwellTorus` and `maxwellTorus_iff_matrix_ode`:
  semi-discrete Maxwell's equations on $C(T)$ and matrix ODE equivalence (full torus
  completeness and 2D equivalence live in `CombinatorialTorusSolution.lean`).
- `Papers.arxiv_2510_26427.matM`, `matM1`, `matM1_rank`, `lift9To12`, `matM2`: $12 \times 12$
  evolution matrix $\mathcal{M}$, rank-$3$ constraint matrix $\mathcal{M}_1$, and reduced
  $9 \times 9$ system matrix $\mathcal{M}_2$.
- `Papers.arxiv_2510_26427.matM2_charpoly`, `matM2_det_sub_smul_one`, `vecH1`–`vecH9`,
  `torusGeneralSolution9`, `torusGeneralSolution9_solves_ode`, `torusGeneralSolution9_complete`:
  characteristic polynomial, eigenbasis, and complete analytical general solution on $C(T)$.

## Source correspondence

- `Maxwell_arxiv.tex`, Section 4, Eqs. (4.10)–(4.21) (`Maxwell_arxiv.tex:760–940`).
-/

public section

namespace Papers.arxiv_2510_26427

/-- Cell index $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ of the $2 \times 2$
combinatorial torus $C(T)$. -/
abbrev TorusIdx := ZMod 2 × ZMod 2

/-- Forward shift $\tau_1$ modulo $2$ along the first torus coordinate. -/
@[expose] def tauT1 (p : TorusIdx) : TorusIdx := (p.1 + 1, p.2)

/-- Forward shift $\tau_2$ modulo $2$ along the second torus coordinate. -/
@[expose] def tauT2 (p : TorusIdx) : TorusIdx := (p.1, p.2 + 1)

@[simp] theorem tauT1_apply (p : TorusIdx) : tauT1 p = (p.1 + 1, p.2) := rfl
@[simp] theorem tauT2_apply (p : TorusIdx) : tauT2 p = (p.1, p.2 + 1) := rfl

/-- Discrete $0$-form $H \in K^0(T)$ on the combinatorial torus. -/
abbrev TorusForm0 := TorusIdx → ℝ

/-- Discrete $1$-form $E \in K^1(T)$ on the combinatorial torus. -/
@[ext]
structure TorusForm1 where
  /-- Component along horizontal edges $e_1^{k,s}$. -/
  c1 : TorusIdx → ℝ
  /-- Component along vertical edges $e_2^{k,s}$. -/
  c2 : TorusIdx → ℝ

/-- Discrete $2$-form $B \in K^2(T)$ on the combinatorial torus. -/
abbrev TorusForm2 := TorusIdx → ℝ

instance : Zero TorusForm1 where
  zero := ⟨0, 0⟩

instance : Add TorusForm1 where
  add A B := ⟨A.c1 + B.c1, A.c2 + B.c2⟩

instance : Neg TorusForm1 where
  neg A := ⟨-A.c1, -A.c2⟩

instance : Sub TorusForm1 where
  sub A B := ⟨A.c1 - B.c1, A.c2 - B.c2⟩

instance : SMul ℕ TorusForm1 where
  smul n A := ⟨n • A.c1, n • A.c2⟩

instance : SMul ℤ TorusForm1 where
  smul n A := ⟨n • A.c1, n • A.c2⟩

instance : SMul ℝ TorusForm1 where
  smul r A := ⟨r • A.c1, r • A.c2⟩

@[simp] theorem TorusForm1.zero_c1 : (0 : TorusForm1).c1 = 0 := rfl
@[simp] theorem TorusForm1.zero_c2 : (0 : TorusForm1).c2 = 0 := rfl
@[simp] theorem TorusForm1.add_c1 (A B : TorusForm1) : (A + B).c1 = A.c1 + B.c1 := rfl
@[simp] theorem TorusForm1.add_c2 (A B : TorusForm1) : (A + B).c2 = A.c2 + B.c2 := rfl
@[simp] theorem TorusForm1.neg_c1 (A : TorusForm1) : (-A).c1 = -A.c1 := rfl
@[simp] theorem TorusForm1.neg_c2 (A : TorusForm1) : (-A).c2 = -A.c2 := rfl
@[simp] theorem TorusForm1.sub_c1 (A B : TorusForm1) : (A - B).c1 = A.c1 - B.c1 := rfl
@[simp] theorem TorusForm1.sub_c2 (A B : TorusForm1) : (A - B).c2 = A.c2 - B.c2 := rfl
@[simp] theorem TorusForm1.smul_c1 (r : ℝ) (A : TorusForm1) : (r • A).c1 = r • A.c1 := rfl
@[simp] theorem TorusForm1.smul_c2 (r : ℝ) (A : TorusForm1) : (r • A).c2 = r • A.c2 := rfl

instance : AddCommGroup TorusForm1 where
  add_assoc A B C := by ext <;> apply add_assoc
  zero_add A := by ext <;> apply zero_add
  add_zero A := by ext <;> apply add_zero
  nsmul n A := n • A
  nsmul_zero A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (TorusIdx → ℝ)).nsmul_zero _) p
  nsmul_succ n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (TorusIdx → ℝ)).nsmul_succ _ _) p
  zsmul n A := n • A
  zsmul_zero' A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (TorusIdx → ℝ)).zsmul_zero' _) p
  zsmul_succ' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (TorusIdx → ℝ)).zsmul_succ' _ _) p
  zsmul_neg' n A := by
    ext p <;> exact congr_fun ((inferInstance : AddCommGroup (TorusIdx → ℝ)).zsmul_neg' _ _) p
  neg_add_cancel A := by ext <;> apply neg_add_cancel
  add_comm A B := by ext <;> apply add_comm
  sub_eq_add_neg A B := by ext <;> apply sub_eq_add_neg

instance : Module ℝ TorusForm1 where
  one_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (TorusIdx → ℝ)).one_smul _) p
  mul_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (TorusIdx → ℝ)).mul_smul _ _ _) p
  smul_zero r := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (TorusIdx → ℝ)).smul_zero _) p
  smul_add r A B := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (TorusIdx → ℝ)).smul_add _ _ _) p
  add_smul r s A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (TorusIdx → ℝ)).add_smul _ _ _) p
  zero_smul A := by
    ext p <;> exact congr_fun ((inferInstance : Module ℝ (TorusIdx → ℝ)).zero_smul _) p

/-- Quotient projection $\mathbb{Z}^2 \to \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
implementing the boundary identifications of $C(T)$. -/
@[expose] def gridToTorus (p : Grid2) : TorusIdx := ((p.1 : ZMod 2), (p.2 : ZMod 2))

@[simp] theorem gridToTorus_apply (p : Grid2) :
    gridToTorus p = ((p.1 : ZMod 2), (p.2 : ZMod 2)) := rfl

/-- Periodic lift of a torus $0$-form to $K^0(2)$. -/
@[expose] def torusToForm2D0 : TorusForm0 →ₗ[ℝ] Form2D0 where
  toFun H p := H (gridToTorus p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Periodic lift of a torus $1$-form to $K^1(2)$. -/
@[expose] def torusToForm2D1 : TorusForm1 →ₗ[ℝ] Form2D1 where
  toFun E := ⟨fun p => E.c1 (gridToTorus p), fun p => E.c2 (gridToTorus p)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Periodic lift of a torus $2$-form to $K^2(2)$. -/
@[expose] def torusToForm2D2 : TorusForm2 →ₗ[ℝ] Form2D2 where
  toFun B p := B (gridToTorus p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem torusToForm2D0_apply (H : TorusForm0) (p : Grid2) :
    torusToForm2D0 H p = H (gridToTorus p) := rfl

@[simp] theorem torusToForm2D1_c1 (E : TorusForm1) (p : Grid2) :
    (torusToForm2D1 E).c1 p = E.c1 (gridToTorus p) := rfl

@[simp] theorem torusToForm2D1_c2 (E : TorusForm1) (p : Grid2) :
    (torusToForm2D1 E).c2 p = E.c2 (gridToTorus p) := rfl

@[simp] theorem torusToForm2D2_apply (B : TorusForm2) (p : Grid2) :
    torusToForm2D2 B p = B (gridToTorus p) := rfl

/-- Verification of the boundary identifications on $C(T)$
(Eq. (4.10), `Maxwell_arxiv.tex:760–763`). -/
theorem torus_boundary_identifications (H : TorusForm0) (E : TorusForm1) :
    (torusToForm2D0 H (1, 1) = torusToForm2D0 H (3, 1) ∧
     torusToForm2D0 H (1, 1) = torusToForm2D0 H (1, 3) ∧
     torusToForm2D0 H (1, 1) = torusToForm2D0 H (3, 3) ∧
     torusToForm2D0 H (1, 2) = torusToForm2D0 H (3, 2) ∧
     torusToForm2D0 H (2, 1) = torusToForm2D0 H (2, 3)) ∧
    ((torusToForm2D1 E).c1 (1, 1) = (torusToForm2D1 E).c1 (1, 3) ∧
     (torusToForm2D1 E).c1 (2, 1) = (torusToForm2D1 E).c1 (2, 3) ∧
     (torusToForm2D1 E).c2 (1, 1) = (torusToForm2D1 E).c2 (3, 1) ∧
     (torusToForm2D1 E).c2 (1, 2) = (torusToForm2D1 E).c2 (3, 2)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> rfl

/-- Discrete exterior derivative $d^c : K^0(T) \to K^1(T)$. -/
@[expose] def dcTorus0 : TorusForm0 →ₗ[ℝ] TorusForm1 where
  toFun H := ⟨fun p => H (tauT1 p) - H p, fun p => H (tauT2 p) - H p⟩
  map_add' H₁ H₂ := by ext <;> simp <;> ring
  map_smul' r H := by ext <;> simp <;> ring

/-- Discrete exterior derivative $d^c : K^1(T) \to K^2(T)$. -/
@[expose] def dcTorus1 : TorusForm1 →ₗ[ℝ] TorusForm2 where
  toFun E p := (E.c2 (tauT1 p) - E.c2 p) - (E.c1 (tauT2 p) - E.c1 p)
  map_add' E₁ E₂ := by ext p; simp; ring
  map_smul' r E := by ext p; simp; ring

@[simp] theorem dcTorus0_c1 (H : TorusForm0) (p : TorusIdx) :
    (dcTorus0 H).c1 p = H (tauT1 p) - H p := rfl

@[simp] theorem dcTorus0_c2 (H : TorusForm0) (p : TorusIdx) :
    (dcTorus0 H).c2 p = H (tauT2 p) - H p := rfl

@[simp] theorem dcTorus1_apply (E : TorusForm1) (p : TorusIdx) :
    dcTorus1 E p = (E.c2 (tauT1 p) - E.c2 p) - (E.c1 (tauT2 p) - E.c1 p) := rfl

/-- Nilpotency $d^c(d^c H) = 0$ on $K(T)$. -/
theorem dcTorus1_dcTorus0 (H : TorusForm0) : dcTorus1 (dcTorus0 H) = 0 := by
  ext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [dcTorus0, dcTorus1, tauT1, tauT2] <;> ring

/-- Combinatorial torus cochain complex $K(T) = K^0(T) \oplus K^1(T) \oplus K^2(T)$. -/
noncomputable def cochainComplexTorus : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun n => match n with
      | 0 => ModuleCat.of ℝ TorusForm0
      | 1 => ModuleCat.of ℝ TorusForm1
      | 2 => ModuleCat.of ℝ TorusForm2
      | _ + 3 => ModuleCat.of ℝ PUnit)
    (fun n => match n with
      | 0 => ModuleCat.ofHom dcTorus0
      | 1 => ModuleCat.ofHom dcTorus1
      | _ + 2 => 0)
    (fun n => by
      rcases n with _ | _ | n
      · dsimp only
        ext
        exact congr_fun (dcTorus1_dcTorus0 _) _
      · dsimp only
        rfl
      · dsimp only
        rfl)

/-- Discrete Hodge star $\ast : K^0(T) \to K^2(T)$ on the combinatorial torus. -/
@[expose] def starTorus0 : TorusForm0 →ₗ[ℝ] TorusForm2 where
  toFun H := H
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Discrete Hodge star $\ast : K^1(T) \to K^1(T)$ on the combinatorial torus. -/
@[expose] def starTorus1 : TorusForm1 →ₗ[ℝ] TorusForm1 where
  toFun E := ⟨fun p => -E.c2 (tauT2 p), fun p => E.c1 (tauT1 p)⟩
  map_add' E₁ E₂ := by ext <;> simp; ring
  map_smul' r E := by ext <;> simp

/-- Discrete Hodge star $\ast : K^2(T) \to K^0(T)$ on the combinatorial torus. -/
@[expose] def starTorus2 : TorusForm2 →ₗ[ℝ] TorusForm0 where
  toFun B p := B (tauT1 (tauT2 p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem starTorus0_apply (H : TorusForm0) (p : TorusIdx) :
    starTorus0 H p = H p := rfl

@[simp] theorem starTorus1_c1 (E : TorusForm1) (p : TorusIdx) :
    (starTorus1 E).c1 p = -E.c2 (tauT2 p) := rfl

@[simp] theorem starTorus1_c2 (E : TorusForm1) (p : TorusIdx) :
    (starTorus1 E).c2 p = E.c1 (tauT1 p) := rfl

@[simp] theorem starTorus2_apply (B : TorusForm2) (p : TorusIdx) :
    starTorus2 B p = B (tauT1 (tauT2 p)) := rfl

theorem torusToForm2D_dc0 (H : TorusForm0) :
    dc2D0 (torusToForm2D0 H) = torusToForm2D1 (dcTorus0 H) := by
  ext ⟨k, s⟩
  · simp [dc2D0_c1, delta2D1_apply, tau2D1_apply, torusToForm2D0, torusToForm2D1, dcTorus0, tauT1,
      gridToTorus]
  · simp [dc2D0_c2, delta2D2_apply, tau2D2_apply, torusToForm2D0, torusToForm2D1, dcTorus0, tauT2,
      gridToTorus]

theorem torusToForm2D_dc1 (E : TorusForm1) :
    dc2D1 (torusToForm2D1 E) = torusToForm2D2 (dcTorus1 E) := by
  ext ⟨k, s⟩
  simp [dc2D1_apply, delta2D1_apply, delta2D2_apply, tau2D1_apply, tau2D2_apply, torusToForm2D1,
    torusToForm2D2, dcTorus1, tauT1, tauT2, gridToTorus]

private lemma zmod2_sub_one (x : ZMod 2) : x - 1 = x + 1 := by
  fin_cases x <;> rfl

theorem torusToForm2D_star1 (E : TorusForm1) :
    star2D1 (torusToForm2D1 E) = torusToForm2D1 (starTorus1 E) := by
  ext ⟨k, s⟩
  · simp [star2D1_c1, sigma2D2_apply, torusToForm2D1, starTorus1, tauT2, gridToTorus,
      zmod2_sub_one]
  · simp [star2D1_c2, sigma2D1_apply, torusToForm2D1, starTorus1, tauT1, gridToTorus,
      zmod2_sub_one]

/-- Pointwise time derivative on $K^0(T)$. -/
@[expose] noncomputable def dtTorus0 (H : ℝ → TorusForm0) (t : ℝ) : TorusForm0 :=
  fun p => deriv (fun s => H s p) t

/-- Pointwise time derivative on $K^1(T)$. -/
@[expose] noncomputable def dtTorus1 (E : ℝ → TorusForm1) (t : ℝ) : TorusForm1 where
  c1 p := deriv (fun s => (E s).c1 p) t
  c2 p := deriv (fun s => (E s).c2 p) t

/-- Pointwise time derivative on $K^2(T)$. -/
@[expose] noncomputable def dtTorus2 (B : ℝ → TorusForm2) (t : ℝ) : TorusForm2 :=
  fun p => deriv (fun s => B s p) t

@[simp] theorem dtTorus0_apply (H : ℝ → TorusForm0) (t : ℝ) (p : TorusIdx) :
    dtTorus0 H t p = deriv (fun s => H s p) t := rfl

@[simp] theorem dtTorus1_c1 (E : ℝ → TorusForm1) (t : ℝ) (p : TorusIdx) :
    (dtTorus1 E t).c1 p = deriv (fun s => (E s).c1 p) t := rfl

@[simp] theorem dtTorus1_c2 (E : ℝ → TorusForm1) (t : ℝ) (p : TorusIdx) :
    (dtTorus1 E t).c2 p = deriv (fun s => (E s).c2 p) t := rfl

@[simp] theorem dtTorus2_apply (B : ℝ → TorusForm2) (t : ℝ) (p : TorusIdx) :
    dtTorus2 B t p = deriv (fun s => B s p) t := rfl

/-- Semi-discrete Maxwell's equations on the combinatorial torus $C(T)$
(Eqs. (4.11)–(4.13), `Maxwell_arxiv.tex:795–818`). -/
structure IsSemiDiscreteMaxwellTorus (E : ℝ → TorusForm1) (H : ℝ → TorusForm0)
    (D : ℝ → TorusForm1) (B : ℝ → TorusForm2) (J : ℝ → TorusForm1) (Q : ℝ → TorusForm2) : Prop where
  /-- Faraday's law on $C(T)$ (Eq. (4.11), `Maxwell_arxiv.tex:795–800`). -/
  faraday : ∀ t, dcTorus1 (E t) = -dtTorus2 B t
  /-- Ampère's law on $C(T)$ (Eq. (4.13), `Maxwell_arxiv.tex:809–818`). -/
  ampere : ∀ t, dcTorus0 (H t) = dtTorus1 D t + J t
  /-- Electric Gauss's law on $C(T)$ (Eq. (4.12), `Maxwell_arxiv.tex:802–807`). -/
  gaussElectric : ∀ t, dcTorus1 (D t) = Q t

/-- Pack $(E, H) \in K^1(T) \times K^0(T)$ into the $12$-component column vector
$[EH]^\top = [E^1_{1,1}, E^1_{2,1}, E^2_{1,2}, E^2_{1,1}, E^1_{1,2}, E^1_{2,2}, E^2_{2,2},
E^2_{2,1}, H_{1,1}, H_{2,1}, H_{1,2}, H_{2,2}]^\top$. -/
def packEH (E : TorusForm1) (H : TorusForm0) : Fin 12 → ℝ
  | 0 => E.c1 (1, 1)
  | 1 => E.c1 (0, 1)
  | 2 => E.c2 (1, 0)
  | 3 => E.c2 (1, 1)
  | 4 => E.c1 (1, 0)
  | 5 => E.c1 (0, 0)
  | 6 => E.c2 (0, 0)
  | 7 => E.c2 (0, 1)
  | 8 => H (1, 1)
  | 9 => H (0, 1)
  | 10 => H (1, 0)
  | 11 => H (0, 0)

/-- Unpack a $12$-component state vector into $(E, H) \in K^1(T) \times K^0(T)$. -/
@[expose] def unpackEH (x : Fin 12 → ℝ) : TorusForm1 × TorusForm0 :=
  (⟨fun p => match p with
      | (1, 1) => x 0
      | (0, 1) => x 1
      | (1, 0) => x 4
      | (0, 0) => x 5,
    fun p => match p with
      | (1, 0) => x 2
      | (1, 1) => x 3
      | (0, 0) => x 6
      | (0, 1) => x 7⟩,
   fun p => match p with
      | (1, 1) => x 8
      | (0, 1) => x 9
      | (1, 0) => x 10
      | (0, 0) => x 11)

@[simp] theorem unpackEH_packEH (E : TorusForm1) (H : TorusForm0) :
    unpackEH (packEH E H) = (E, H) := by
  ext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> rfl

@[simp] theorem packEH_unpackEH (x : Fin 12 → ℝ) :
    packEH (unpackEH x).1 (unpackEH x).2 = x := by
  ext i
  fin_cases i <;> rfl

theorem packEH_eq (E : TorusForm1) (H : TorusForm0) :
    packEH E H = ![E.c1 (1, 1), E.c1 (0, 1), E.c2 (1, 0), E.c2 (1, 1),
      E.c1 (1, 0), E.c1 (0, 0), E.c2 (0, 0), E.c2 (0, 1),
      H (1, 1), H (0, 1), H (1, 0), H (0, 0)] := by
  cases E
  ext i
  fin_cases i <;> rfl

theorem unpackEH_fst_c1 (x : Fin 12 → ℝ) (p : TorusIdx) :
    (unpackEH x).1.c1 p = match p with
      | (1, 1) => x 0 | (0, 1) => x 1 | (1, 0) => x 4 | (0, 0) => x 5 := rfl

theorem unpackEH_fst_c2 (x : Fin 12 → ℝ) (p : TorusIdx) :
    (unpackEH x).1.c2 p = match p with
      | (1, 0) => x 2 | (1, 1) => x 3 | (0, 0) => x 6 | (0, 1) => x 7 := rfl

theorem unpackEH_snd (x : Fin 12 → ℝ) (p : TorusIdx) :
    (unpackEH x).2 p = match p with
      | (1, 1) => x 8 | (0, 1) => x 9 | (1, 0) => x 10 | (0, 0) => x 11 := rfl

/-- The $12 \times 12$ evolution matrix $\mathcal{M}$ in
$\frac{d}{dt}[EH]^\top = \mathcal{M} [EH]^\top$ (Eq. (4.18), `Maxwell_arxiv.tex:865–867`). -/
def matM : Matrix (Fin 12) (Fin 12) ℝ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
    ![-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0]]

/-- The $4 \times 8$ Gauss-constraint matrix $\mathcal{M}_1$
(Eq. (4.19), `Maxwell_arxiv.tex:869–871`). -/
@[expose] def matM1 : Matrix (Fin 4) (Fin 8) ℝ :=
  ![![1, -1, -1, 1, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, -1, 1],
    ![0, 0, 1, -1, 1, -1, 0, 0],
    ![0, 0, 0, 0, -1, 1, 1, -1]]

/-- The $4 \times 12$ extension of $\mathcal{M}_1$ acting on $[EH]^\top$
(Eq. (4.19), `Maxwell_arxiv.tex:869–871`). -/
@[expose] def matM1Ext : Matrix (Fin 4) (Fin 12) ℝ :=
  ![![1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
    ![0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0]]

theorem matM1_eq :
    matM1 = ![![1, -1, -1, 1, 0, 0, 0, 0],
      ![-1, 1, 0, 0, 0, 0, -1, 1],
      ![0, 0, 1, -1, 1, -1, 0, 0],
      ![0, 0, 0, 0, -1, 1, 1, -1]] := rfl

theorem matM1Ext_eq :
    matM1Ext = ![![1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
      ![0, 0, 1, -1, 1, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0]] := rfl

/-- Equivalence between the charge-free natural-unit ($\varepsilon_0 = \mu_0 = 1$, $Q = 0$, $J = 0$)
torus Maxwell system and the matrix differential-algebraic system
$\frac{d}{dt}[EH]^\top = \mathcal{M}[EH]^\top$, $\mathcal{M}_1[EH]^\top = 0$
(Eqs. (4.16)–(4.19), `Maxwell_arxiv.tex:833–871`). -/
theorem maxwellTorus_iff_matrix_ode {E D : ℝ → TorusForm1} {H : ℝ → TorusForm0}
    {B : ℝ → TorusForm2} (hD : ∀ t, D t = starTorus1 (E t))
    (hB : ∀ t, B t = starTorus0 (H t)) :
    IsSemiDiscreteMaxwellTorus E H D B 0 0 ↔
      (∀ t (i : Fin 12), deriv (fun s => packEH (E s) (H s) i) t =
        (matM.mulVec (packEH (E t) (H t))) i) ∧
      (∀ t, matM1Ext.mulVec (packEH (E t) (H t)) = 0) := by
  have hB' : B = fun s => starTorus0 (H s) := funext hB
  have hD' : D = fun s => starTorus1 (E s) := funext hD
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hneg : ∀ (g : ℝ → ℝ) (t : ℝ), deriv (fun s => -g s) t = -deriv g t :=
    fun _ _ => deriv.neg
  constructor
  · intro hmax
    refine ⟨fun t i => ?_, fun t => ?_⟩
    · have hfar := hmax.faraday t
      have hamp := hmax.ampere t
      rw [hB'] at hfar
      rw [hD'] at hamp
      fin_cases i
      · have h := congr_fun (congr_arg TorusForm1.c2 hamp) (0, 1)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, zero_add, h11] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c2 hamp) (1, 1)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, h11] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c1 hamp) (1, 1)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, h11, hneg] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c1 hamp) (1, 0)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, zero_add, h11, hneg] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c2 hamp) (0, 0)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, zero_add] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c2 hamp) (1, 0)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, zero_add, h11] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c1 hamp) (0, 1)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, zero_add, h11, hneg] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun (congr_arg TorusForm1.c1 hamp) (0, 0)
        simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, add_zero, zero_add, hneg] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hfar (1, 1)
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, h11] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hfar (0, 1)
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, zero_add, h11] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hfar (1, 0)
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, zero_add, h11] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hfar (0, 0)
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, zero_add] at h
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
    · have hgauss := hmax.gaussElectric t
      rw [hD t] at hgauss
      ext r
      fin_cases r
      · have h := congr_fun hgauss (1, 1)
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add] at h
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hgauss (0, 1)
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add] at h
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hgauss (1, 0)
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add] at h
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
      · have h := congr_fun hgauss (0, 0)
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add] at h
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        linarith
  · rintro ⟨hode, halg⟩
    have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [hB']
      ext ⟨a, b⟩
      rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
      · have h := hode t 11
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, zero_add]
        linarith
      · have h := hode t 9
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, zero_add, h11]
        linarith
      · have h := hode t 10
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, zero_add, h11]
        linarith
      · have h := hode t 8
        simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus0, dtTorus2, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.neg_apply, h11]
        linarith
    · rw [hD']
      ext ⟨a, b⟩
      · rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
        · have h := hode t 7
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, zero_add, hneg]
          linarith
        · have h := hode t 6
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, zero_add, h11, hneg]
          linarith
        · have h := hode t 3
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, zero_add, h11, hneg]
          linarith
        · have h := hode t 2
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, h11, hneg]
          linarith
      · rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
        · have h := hode t 4
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, zero_add]
          linarith
        · have h := hode t 0
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, zero_add, h11]
          linarith
        · have h := hode t 5
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, zero_add, h11]
          linarith
        · have h := hode t 1
          simp [packEH, matM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
          simp only [dcTorus0, starTorus1, dtTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.zero_apply, add_zero, h11]
          linarith
    · rw [hD t]
      ext ⟨a, b⟩
      rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
      · have h := congr_fun (halg t) 3
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add]
        linarith
      · have h := congr_fun (halg t) 1
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add]
        linarith
      · have h := congr_fun (halg t) 2
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add]
        linarith
      · have h := congr_fun (halg t) 0
        simp [packEH, matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
        simp only [dcTorus1, starTorus1, tauT1, tauT2, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, h11, zero_add]
        linarith

private def rrefLeft43 : Matrix (Fin 4) (Fin 3) ℝ :=
  ![![1, -1, 0],
    ![-1, 0, 0],
    ![0, 1, 1],
    ![0, 0, -1]]

private def rrefRight38 : Matrix (Fin 3) (Fin 8) ℝ :=
  ![![1, -1, 0, 0, 0, 0, 1, -1],
    ![0, 0, 1, -1, 0, 0, 1, -1],
    ![0, 0, 0, 0, 1, -1, -1, 1]]

private def pivotLeft34 : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![1, 0, 1, 1],
    ![0, 0, 1, 1],
    ![0, 0, 0, -1]]

private def pivotRight83 : Matrix (Fin 8) (Fin 3) ℝ :=
  ![![1, 0, 0],
    ![0, 0, 0],
    ![0, 1, 0],
    ![0, 0, 0],
    ![0, 0, 1],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0]]

/-- The constraint matrix $\mathcal{M}_1$ has rank $3$. -/
theorem matM1_rank : matM1.rank = 3 := by
  have hfac : matM1 = rrefLeft43 * rrefRight38 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [matM1, rrefLeft43, rrefRight38, Fin.sum_univ_succ]
  have hinv : pivotLeft34 * matM1 * pivotRight83 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp_rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [matM1, pivotLeft34, pivotRight83, Fin.sum_univ_succ]
  have hle : matM1.rank ≤ 3 := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left rrefLeft43 rrefRight38).trans (Matrix.rank_le_width rrefLeft43)
  have hge : 3 ≤ matM1.rank := by
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 := by simp
    rw [← h1, ← hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

/-- Linear embedding $\mathbb{R}^9 \to \mathbb{R}^{12}$ parameterizing the kernel of
$\mathcal{M}_1$ via Eq. (4.20) (`Maxwell_arxiv.tex:910–914`):
$E^1_{1,1} = E^1_{2,1} - E^2_{2,2} + E^2_{2,1}$,
$E^2_{1,2} = E^2_{1,1} - E^2_{2,2} + E^2_{2,1}$,
$E^1_{1,2} = E^1_{2,2} + E^2_{2,2} - E^2_{2,1}$. -/
@[expose] def lift9To12 : (Fin 9 → ℝ) →ₗ[ℝ] (Fin 12 → ℝ) where
  toFun y := ![y 0 - y 3 + y 4, y 0, y 1 - y 3 + y 4, y 1, y 2 + y 3 - y 4,
    y 2, y 3, y 4, y 5, y 6, y 7, y 8]
  map_add' y z := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r y := by
    ext i
    fin_cases i <;> simp <;> ring

theorem lift9To12_apply (y : Fin 9 → ℝ) :
    lift9To12 y = ![y 0 - y 3 + y 4, y 0, y 1 - y 3 + y 4, y 1, y 2 + y 3 - y 4,
      y 2, y 3, y 4, y 5, y 6, y 7, y 8] := rfl

/-- Exact parameterization of the constraint $\mathcal{M}_1 [EH]^\top = 0$
(Eq. (4.20), `Maxwell_arxiv.tex:910–914`). -/
theorem ker_matM1Ext_iff (x : Fin 12 → ℝ) :
    matM1Ext.mulVec x = 0 ↔ ∃ y : Fin 9 → ℝ, x = lift9To12 y := by
  constructor
  · intro hx
    refine ⟨![x 1, x 3, x 5, x 6, x 7, x 8, x 9, x 10, x 11], ?_⟩
    have h0 := congr_fun hx 0
    have h1 := congr_fun hx 1
    have h2 := congr_fun hx 2
    have h3 := congr_fun hx 3
    simp [matM1Ext, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    ext i
    fin_cases i <;> simp [lift9To12] <;> linarith
  · rintro ⟨y, rfl⟩
    ext r
    fin_cases r <;>
      simp [matM1Ext, lift9To12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The reduced $9 \times 9$ system matrix $\mathcal{M}_2$
(Eq. (4.21), `Maxwell_arxiv.tex:917–940`). -/
def matM2 : Matrix (Fin 9) (Fin 9) ℝ :=
  ![![0, 0, 0, 0, 0, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 0, 0, 1, 0, -1, 0],
    ![0, 0, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 1],
    ![-1, 1, 1, 2, -3, 0, 0, 0, 0],
    ![-1, -1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, -1, -4, 3, 0, 0, 0, 0],
    ![1, -1, -1, 2, -1, 0, 0, 0, 0]]

/-- Intertwining $\mathcal{M} \cdot \mathrm{lift}(y) = \mathrm{lift}(\mathcal{M}_2 \cdot y)$
reducing the $12$-equation system Eq. (4.18) (`Maxwell_arxiv.tex:865–867`) to the $9$-equation
system Eq. (4.21) (`Maxwell_arxiv.tex:917–919`). -/
theorem matM_mulVec_lift9To12 (y : Fin 9 → ℝ) :
    matM.mulVec (lift9To12 y) = lift9To12 (matM2.mulVec y) := by
  ext i
  fin_cases i <;>
    simp [matM, matM2, lift9To12, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Eigenvector $\mathbf{h}_1 = [1, 0, 1, 0, 0, 0, 0, 0, 0]^\top$ for $\lambda = 0$. -/
def vecH1 : Fin 9 → ℝ := ![1, 0, 1, 0, 0, 0, 0, 0, 0]

/-- Eigenvector $\mathbf{h}_2 = [0, 1, 0, 1, 1, 0, 0, 0, 0]^\top$ for $\lambda = 0$. -/
def vecH2 : Fin 9 → ℝ := ![0, 1, 0, 1, 1, 0, 0, 0, 0]

/-- Eigenvector $\mathbf{h}_3 = [0, 0, 0, 0, 0, 1, 1, 1, 1]^\top$ for $\lambda = 0$. -/
def vecH3 : Fin 9 → ℝ := ![0, 0, 0, 0, 0, 1, 1, 1, 1]

/-- Eigenvector $\mathbf{h}_4 = [-1/2, -1/2, 1/2, 1/2, 1/2, 0, -1, 1, 0]^\top$ for
$\lambda = -2$. -/
noncomputable def vecH4 : Fin 9 → ℝ := ![-1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, -1, 1, 0]

/-- Corrected eigenvector $\mathbf{h}_5^* = [-1/2, 1/2, 1/2, -1/2, -1/2, -1, 0, 0, 1]^\top$ for
$\lambda = -2$. -/
noncomputable def vecH5 : Fin 9 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, -1, 0, 0, 1]

/-- Vector $\mathbf{h}_5^{\mathrm{paper}} = [-1/2, 1/2, 1/2, -1/2, -1/2, -1, 0, 0, 0]^\top$ as
printed in `Maxwell_arxiv.tex:956` (with $0$ instead of $1$ in the ninth coordinate). -/
noncomputable def vecH5Paper : Fin 9 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2, -1 / 2, -1, 0, 0, 0]

/-- Eigenvector $\mathbf{h}_6 = [1/2, 1/2, -1/2, -1/2, -1/2, 0, -1, 1, 0]^\top$ for
$\lambda = 2$. -/
@[expose] noncomputable def vecH6 : Fin 9 → ℝ :=
  ![1 / 2, 1 / 2, -1 / 2, -1 / 2, -1 / 2, 0, -1, 1, 0]

theorem vecH6_eq : vecH6 = ![1 / 2, 1 / 2, -1 / 2, -1 / 2, -1 / 2, 0, -1, 1, 0] := rfl

/-- Eigenvector $\mathbf{h}_7 = [1/2, -1/2, -1/2, 1/2, 1/2, -1, 0, 0, 1]^\top$ for
$\lambda = 2$. -/
noncomputable def vecH7 : Fin 9 → ℝ := ![1 / 2, -1 / 2, -1 / 2, 1 / 2, 1 / 2, -1, 0, 0, 1]

/-- Real part $\mathbf{h}_8 = [0, 0, 0, 0, 0, 1, -1, -1, 1]^\top$ of the complex eigenvector pair
$\mathbf{h}_8 \pm i\mathbf{h}_9$ for $\lambda = \pm 2\sqrt{2}i$. -/
def vecH8 : Fin 9 → ℝ := ![0, 0, 0, 0, 0, 1, -1, -1, 1]

/-- Imaginary part
$\mathbf{h}_9 = [-\sqrt{2}/2, -\sqrt{2}/2, \sqrt{2}/2, -\sqrt{2}/2, \sqrt{2}/2, 0, 0, 0, 0]^\top$
of the complex eigenvector pair $\mathbf{h}_8 \pm i\mathbf{h}_9$ for $\lambda = \pm 2\sqrt{2}i$. -/
noncomputable def vecH9 : Fin 9 → ℝ :=
  ![-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), Real.sqrt 2 / 2,
    -(Real.sqrt 2 / 2), Real.sqrt 2 / 2, 0, 0, 0, 0]

theorem matM2_mulVec_vecH1 : matM2.mulVec vecH1 = 0 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem matM2_mulVec_vecH2 : matM2.mulVec vecH2 = 0 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

theorem matM2_mulVec_vecH3 : matM2.mulVec vecH3 = 0 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH3, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem matM2_mulVec_vecH4 : matM2.mulVec vecH4 = (-2 : ℝ) • vecH4 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

theorem matM2_mulVec_vecH5 : matM2.mulVec vecH5 = (-2 : ℝ) • vecH5 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH5, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

/-- Counterexample showing `vecH5Paper` (`Maxwell_arxiv.tex:956`) is not an eigenvector of
$\mathcal{M}_2$ for $\lambda = -2$: entry $8$ (the ninth coordinate) gives $-2 \neq 0$. -/
theorem vecH5_paper_not_eigenvector :
    matM2.mulVec vecH5Paper ≠ (-2 : ℝ) • vecH5Paper ∧
      (matM2.mulVec vecH5Paper) 8 = -2 ∧ ((-2 : ℝ) • vecH5Paper) 8 = 0 := by
  have h08 : vecH5Paper 8 = 0 := by simp [vecH5Paper]
  have h8a : (matM2.mulVec vecH5Paper) 8 = -2 := by
    simp [matM2, vecH5Paper, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    norm_num
  have h8b : ((-2 : ℝ) • vecH5Paper) 8 = 0 := by simp [h08]
  refine ⟨fun h => ?_, h8a, h8b⟩
  have h8 := congr_fun h 8
  rw [h8a, h8b] at h8
  norm_num at h8

theorem matM2_mulVec_vecH6 : matM2.mulVec vecH6 = (2 : ℝ) • vecH6 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

theorem matM2_mulVec_vecH7 : matM2.mulVec vecH7 = (2 : ℝ) • vecH7 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH7, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

theorem matM2_mulVec_vecH8 : matM2.mulVec vecH8 = (2 * Real.sqrt 2) • vecH9 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i; fin_cases i <;>
    simp [matM2, vecH8, vecH9, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    linarith

theorem matM2_mulVec_vecH9 : matM2.mulVec vecH9 = (-(2 * Real.sqrt 2)) • vecH8 := by
  ext i; fin_cases i <;>
    simp [matM2, vecH8, vecH9, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

/-- The ordered basis $(\mathbf{h}_1, \dots, \mathbf{h}_9)$ of $\mathbb{R}^9$. -/
noncomputable def vecHBasis : Fin 9 → (Fin 9 → ℝ) :=
  ![vecH1, vecH2, vecH3, vecH4, vecH5, vecH6, vecH7, vecH8, vecH9]

/-- Change-of-basis matrix $P$ whose columns are $\mathbf{h}_1, \dots, \mathbf{h}_9$. -/
noncomputable def basisMat : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => vecHBasis j i

/-- Explicit inverse $P^{-1}$ of `basisMat`. -/
noncomputable def invBasisMat : Matrix (Fin 9) (Fin 9) ℝ :=
  ![![1 / 2, 0, 1 / 2, 0, 0, 0, 0, 0, 0],
    ![0, 1 / 2, 0, 0, 1 / 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1 / 4, 1 / 4, 1 / 4, 1 / 4],
    ![-1 / 4, -1 / 4, 1 / 4, 1 / 2, -1 / 4, 0, -1 / 4, 1 / 4, 0],
    ![-1 / 4, 1 / 4, 1 / 4, 0, -1 / 4, -1 / 4, 0, 0, 1 / 4],
    ![1 / 4, 1 / 4, -1 / 4, -1 / 2, 1 / 4, 0, -1 / 4, 1 / 4, 0],
    ![1 / 4, -1 / 4, -1 / 4, 0, 1 / 4, -1 / 4, 0, 0, 1 / 4],
    ![0, 0, 0, 0, 0, 1 / 4, -1 / 4, -1 / 4, 1 / 4],
    ![0, 0, 0, -(Real.sqrt 2 / 2), Real.sqrt 2 / 2, 0, 0, 0, 0]]

theorem invBasisMat_mul_basisMat : invBasisMat * basisMat = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [invBasisMat, basisMat, vecHBasis, vecH1, vecH2, vecH3, vecH4, vecH5, vecH6, vecH7,
      vecH8, vecH9, Matrix.of_apply, Fin.sum_univ_succ] <;>
    linarith

theorem basisMat_mul_invBasisMat : basisMat * invBasisMat = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [invBasisMat, basisMat, vecHBasis, vecH1, vecH2, vecH3, vecH4, vecH5, vecH6, vecH7,
      vecH8, vecH9, Matrix.of_apply, Fin.sum_univ_succ] <;>
    linarith

/-- Linear independence of the nine basis vectors $\mathbf{h}_1, \dots, \mathbf{h}_9$. -/
theorem linearIndependent_vecHBasis : LinearIndependent ℝ vecHBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : basisMat.mulVec c = 0 := by
    ext i
    have hi := congr_fun hc i
    simpa [basisMat, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.sum_univ_zero, mul_comm] using hi
  have hc' : (invBasisMat * basisMat).mulVec c = 0 := by
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
  rw [invBasisMat_mul_basisMat, Matrix.one_mulVec] at hc'
  intro j
  exact congr_fun hc' j

private noncomputable def blockDiagM2 : Matrix (Fin 9) (Fin 9) ℝ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -(2 * Real.sqrt 2)],
    ![0, 0, 0, 0, 0, 0, 0, 2 * Real.sqrt 2, 0]]

private theorem matM2_mul_basisMat : matM2 * basisMat = basisMat * blockDiagM2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [matM2, basisMat, blockDiagM2, vecHBasis, vecH1, vecH2, vecH3, vecH4, vecH5, vecH6,
      vecH7, vecH8, vecH9, Matrix.of_apply, Fin.sum_univ_succ] <;>
    linarith

private theorem invBasisMat_mul_matM2_mul_basisMat :
    invBasisMat * (matM2 * basisMat) = blockDiagM2 := by
  rw [matM2_mul_basisMat, ← Matrix.mul_assoc, invBasisMat_mul_basisMat, Matrix.one_mul]

/-- Monic characteristic polynomial of $\mathcal{M}_2$ in Mathlib's
$\det(\lambda I - \mathcal{M}_2)$ convention: $\det(\lambda I - \mathcal{M}_2) =
\lambda^3 (\lambda - 2)^2 (\lambda + 2)^2 (\lambda^2 + 8)$ (see `matM2_det_sub_smul_one` for the
paper's $\det(\mathcal{M}_2 - \lambda I)$ convention in `Maxwell_arxiv.tex:944`). -/
theorem matM2_charpoly :
    matM2.charpoly =
      Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 2) ^ 2 *
        (Polynomial.X + Polynomial.C 2) ^ 2 * (Polynomial.X ^ 2 + Polynomial.C 8) := by
  have hconj : matM2.charpoly = blockDiagM2.charpoly := by
    rw [← invBasisMat_mul_matM2_mul_basisMat, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      basisMat_mul_invBasisMat, Matrix.mul_one]
  rw [hconj]
  let d7 : Fin 7 → ℝ := ![0, 0, 0, -2, -2, 2, 2]
  let b2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(2 * Real.sqrt 2); 2 * Real.sqrt 2, 0]
  have hblocks :
      (Matrix.fromBlocks (Matrix.diagonal d7) 0 0 b2).reindex finSumFinEquiv finSumFinEquiv =
        blockDiagM2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockDiagM2, d7, b2, Matrix.reindex_apply, Matrix.fromBlocks] <;>
      rfl
  rw [← hblocks, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_diagonal]
  have hd7 : (∏ i : Fin 7, (Polynomial.X - Polynomial.C (d7 i))) =
      Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 2) ^ 2 *
        (Polynomial.X + Polynomial.C 2) ^ 2 := by
    simp only [d7, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, map_zero, sub_zero, map_neg, sub_neg_eq_add, mul_one]
    ring
  have hb2 : b2.charpoly = Polynomial.X ^ 2 + Polynomial.C 8 := by
    rw [Matrix.charpoly_fin_two]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hdet : b2.det = 8 := by
      simp [b2, Matrix.det_fin_two]
      linarith
    have htr : b2.trace = 0 := by simp [b2, Matrix.trace]
    rw [htr, hdet]
    simp
  rw [hd7, hb2]

/-- Characteristic polynomial of $\mathcal{M}_2$ in the paper's $\det(\mathcal{M}_2 - \lambda I)$
convention (`Maxwell_arxiv.tex:942–945`, where $\mathcal{M}_3$ is a typographical slip for
$\mathcal{M}_2$):
$\det(\mathcal{M}_2 - \lambda I) =
-\lambda^3 (\lambda - 2)^2 (\lambda + 2)^2 (\lambda^2 + 8)$. -/
theorem matM2_det_sub_smul_one :
    (matM2.map Polynomial.C -
      (Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin 9) (Fin 9) (Polynomial ℝ))).det =
      -(Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 2) ^ 2 *
        (Polynomial.X + Polynomial.C 2) ^ 2 * (Polynomial.X ^ 2 + Polynomial.C 8)) := by
  have hneg :
      matM2.map Polynomial.C -
        (Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin 9) (Fin 9) (Polynomial ℝ)) =
        -Matrix.charmatrix matM2 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  have hchar : (Matrix.charmatrix matM2).det = matM2.charpoly := rfl
  rw [hchar, matM2_charpoly, show (-1 : Polynomial ℝ) ^ 9 = -1 by norm_num, neg_one_mul]

/-- General nine-parameter analytical solution $[\tilde{E}H]^\top(t)$ of
$\frac{d}{dt}[\tilde{E}H]^\top = \mathcal{M}_2 [\tilde{E}H]^\top$
(Eq. (4.21), `Maxwell_arxiv.tex:917–919`). -/
noncomputable def torusGeneralSolution9 (c : Fin 9 → ℝ) (t : ℝ) : Fin 9 → ℝ :=
  c 0 • vecH1 + c 1 • vecH2 + c 2 • vecH3 +
    (c 3 * Real.exp (-2 * t)) • vecH4 +
    (c 4 * Real.exp (-2 * t)) • vecH5 +
    (c 5 * Real.exp (2 * t)) • vecH6 +
    (c 6 * Real.exp (2 * t)) • vecH7 +
    (c 7 * Real.cos (2 * Real.sqrt 2 * t) - c 8 * Real.sin (2 * Real.sqrt 2 * t)) • vecH8 +
    (c 7 * Real.sin (2 * Real.sqrt 2 * t) + c 8 * Real.cos (2 * Real.sqrt 2 * t)) • vecH9

@[simp] theorem torusGeneralSolution9_apply (c : Fin 9 → ℝ) (t : ℝ) (i : Fin 9) :
    torusGeneralSolution9 c t i =
      c 0 * vecH1 i + c 1 * vecH2 i + c 2 * vecH3 i +
      (c 3 * Real.exp (-2 * t)) * vecH4 i + (c 4 * Real.exp (-2 * t)) * vecH5 i +
      (c 5 * Real.exp (2 * t)) * vecH6 i + (c 6 * Real.exp (2 * t)) * vecH7 i +
      (c 7 * Real.cos (2 * Real.sqrt 2 * t) - c 8 * Real.sin (2 * Real.sqrt 2 * t)) * vecH8 i +
      (c 7 * Real.sin (2 * Real.sqrt 2 * t) + c 8 * Real.cos (2 * Real.sqrt 2 * t)) * vecH9 i := by
  simp [torusGeneralSolution9]

/-- General nine-parameter analytical solution $[EH]^\top(t)$ of the full $12$-component
combinatorial torus system (Eqs. (4.18)–(4.20), `Maxwell_arxiv.tex:865–914`). -/
@[expose] noncomputable def torusGeneralSolution12 (c : Fin 9 → ℝ) (t : ℝ) : Fin 12 → ℝ :=
  lift9To12 (torusGeneralSolution9 c t)

@[simp] theorem torusGeneralSolution12_apply (c : Fin 9 → ℝ) (t : ℝ) :
    torusGeneralSolution12 c t = lift9To12 (torusGeneralSolution9 c t) := rfl

/-- `torusGeneralSolution9` satisfies $\frac{d}{dt} y(t) = \mathcal{M}_2 y(t)$ for all
constants $c \in \mathbb{R}^9$ and all $t \in \mathbb{R}$. -/
theorem torusGeneralSolution9_solves_ode (c : Fin 9 → ℝ) (t : ℝ) (i : Fin 9) :
    deriv (fun s => torusGeneralSolution9 c s i) t =
      (matM2.mulVec (torusGeneralSolution9 c t)) i := by
  let ω := 2 * Real.sqrt 2
  have hd_em2 : HasDerivAt (fun s => c 3 * Real.exp (-2 * s))
      (-2 * (c 3 * Real.exp (-2 * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) t :=
      (Real.hasDerivAt_exp (-2 * t)).comp t h1
    convert h2.const_mul (c 3) using 1
    ring
  have hd_em2' : HasDerivAt (fun s => c 4 * Real.exp (-2 * s))
      (-2 * (c 4 * Real.exp (-2 * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) t :=
      (Real.hasDerivAt_exp (-2 * t)).comp t h1
    convert h2.const_mul (c 4) using 1
    ring
  have hd_ep2 : HasDerivAt (fun s => c 5 * Real.exp (2 * s))
      (2 * (c 5 * Real.exp (2 * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h1
    convert h2.const_mul (c 5) using 1
    ring
  have hd_ep2' : HasDerivAt (fun s => c 6 * Real.exp (2 * s))
      (2 * (c 6 * Real.exp (2 * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h1
    convert h2.const_mul (c 6) using 1
    ring
  have hd_cos : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t h1
    convert h2 using 1
    ring
  have hd_sin : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t h1
    convert h2 using 1
    ring
  have hd8 : HasDerivAt
      (fun s => c 7 * Real.cos (ω * s) - c 8 * Real.sin (ω * s))
      (-ω * (c 7 * Real.sin (ω * t) + c 8 * Real.cos (ω * t))) t := by
    have h2 := (hd_cos.const_mul (c 7)).fun_sub (hd_sin.const_mul (c 8))
    convert h2 using 1
    ring
  have hd9 : HasDerivAt
      (fun s => c 7 * Real.sin (ω * s) + c 8 * Real.cos (ω * s))
      (ω * (c 7 * Real.cos (ω * t) - c 8 * Real.sin (ω * t))) t := by
    have h2 := (hd_sin.const_mul (c 7)).fun_add (hd_cos.const_mul (c 8))
    convert h2 using 1
    ring
  have hfull : HasDerivAt (fun s => torusGeneralSolution9 c s i)
      ((-2 * (c 3 * Real.exp (-2 * t))) * vecH4 i +
       (-2 * (c 4 * Real.exp (-2 * t))) * vecH5 i +
       (2 * (c 5 * Real.exp (2 * t))) * vecH6 i +
       (2 * (c 6 * Real.exp (2 * t))) * vecH7 i +
       (-ω * (c 7 * Real.sin (ω * t) + c 8 * Real.cos (ω * t))) * vecH8 i +
       (ω * (c 7 * Real.cos (ω * t) - c 8 * Real.sin (ω * t))) * vecH9 i) t := by
    have hc0 := (hasDerivAt_const t (c 0 * vecH1 i))
    have hc1 := (hasDerivAt_const t (c 1 * vecH2 i))
    have hc2 := (hasDerivAt_const t (c 2 * vecH3 i))
    have h3 := hd_em2.mul_const (vecH4 i)
    have h4 := hd_em2'.mul_const (vecH5 i)
    have h5 := hd_ep2.mul_const (vecH6 i)
    have h6 := hd_ep2'.mul_const (vecH7 i)
    have h7 := hd8.mul_const (vecH8 i)
    have h8 := hd9.mul_const (vecH9 i)
    convert (((((((hc0.add hc1).add hc2).add h3).add h4).add h5).add h6).add h7).add h8 using 1
    · ext s; simp [torusGeneralSolution9, ω]
    · ring
  rw [hfull.deriv]
  have hrhs : matM2.mulVec (torusGeneralSolution9 c t) =
      (-2 * (c 3 * Real.exp (-2 * t))) • vecH4 +
      (-2 * (c 4 * Real.exp (-2 * t))) • vecH5 +
      (2 * (c 5 * Real.exp (2 * t))) • vecH6 +
      (2 * (c 6 * Real.exp (2 * t))) • vecH7 +
      (-ω * (c 7 * Real.sin (ω * t) + c 8 * Real.cos (ω * t))) • vecH8 +
      (ω * (c 7 * Real.cos (ω * t) - c 8 * Real.sin (ω * t))) • vecH9 := by
    simp only [torusGeneralSolution9, Matrix.mulVec_add, Matrix.mulVec_smul,
      matM2_mulVec_vecH1, matM2_mulVec_vecH2, matM2_mulVec_vecH3,
      matM2_mulVec_vecH4, matM2_mulVec_vecH5, matM2_mulVec_vecH6,
      matM2_mulVec_vecH7, matM2_mulVec_vecH8, matM2_mulVec_vecH9, smul_zero, zero_add,
      smul_smul, ω]
    module
  rw [hrhs]
  simp

/-- Completeness of the general analytical solution: every differentiable trajectory
$y : \mathbb{R} \to \mathbb{R}^9$ satisfying $\frac{d}{dt} y(t) = \mathcal{M}_2 y(t)$ equals
`torusGeneralSolution9 c` for a unique vector of constants $c \in \mathbb{R}^9$. -/
theorem torusGeneralSolution9_complete {y : ℝ → Fin 9 → ℝ}
    (hdiff : ∀ i t, DifferentiableAt ℝ (fun s => y s i) t)
    (hode : ∀ t i, deriv (fun s => y s i) t = (matM2.mulVec (y t)) i) :
    ∃! c : Fin 9 → ℝ, ∀ t, y t = torusGeneralSolution9 c t := by
  let z : ℝ → Fin 9 → ℝ := fun t => invBasisMat.mulVec (y t)
  have hz_diff : ∀ j t, DifferentiableAt ℝ (fun s => z s j) t := by
    intro j t
    simp only [z, Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ => (hdiff k t).const_mul _
  have hz_ode : ∀ t j, deriv (fun s => z s j) t = (blockDiagM2.mulVec (z t)) j := by
    intro t j
    have hlin : deriv (fun s => z s j) t =
        ∑ k : Fin 9, invBasisMat j k * deriv (fun s => y s k) t := by
      simp only [z, Matrix.mulVec, dotProduct]
      rw [deriv_fun_sum (fun k _ => (hdiff k t).const_mul _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact deriv_const_mul (invBasisMat j k) (hdiff k t)
    rw [hlin]
    have hblock : blockDiagM2 * invBasisMat = invBasisMat * matM2 := by
      have h1 := congr_arg (fun M => M * invBasisMat) invBasisMat_mul_matM2_mul_basisMat
      rw [Matrix.mul_assoc, Matrix.mul_assoc, basisMat_mul_invBasisMat, Matrix.mul_one] at h1
      exact h1.symm
    have hmul : (invBasisMat.mulVec (matM2.mulVec (y t))) j =
        (blockDiagM2.mulVec (z t)) j := by
      simp only [z, Matrix.mulVec_mulVec, hblock]
    rw [← hmul]
    simp only [Matrix.mulVec, dotProduct, hode]
  have hc0 : ∃ a0, ∀ t, z t 0 = a0 := by
    refine ⟨z 0 0, fun t => is_const_of_deriv_eq_zero (fun s => hz_diff 0 s) (fun s => ?_) t 0⟩
    rw [hz_ode s 0]
    simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hc1 : ∃ a1, ∀ t, z t 1 = a1 := by
    refine ⟨z 0 1, fun t => is_const_of_deriv_eq_zero (fun s => hz_diff 1 s) (fun s => ?_) t 0⟩
    rw [hz_ode s 1]
    simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hc2 : ∃ a2, ∀ t, z t 2 = a2 := by
    refine ⟨z 0 2, fun t => is_const_of_deriv_eq_zero (fun s => hz_diff 2 s) (fun s => ?_) t 0⟩
    rw [hz_ode s 2]
    simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hc3 : ∃ a3, ∀ t, z t 3 = a3 * Real.exp (-2 * t) := by
    let g : ℝ → ℝ := fun t => z t 3 * Real.exp (2 * t)
    have hg : ∀ t, g t = g 0 := by
      intro t
      refine is_const_of_deriv_eq_zero (fun s => ?_) (fun s => ?_) t 0
      · exact (hz_diff 3 s).fun_mul ((Real.differentiable_exp.differentiableAt).comp s
          ((differentiable_id.const_mul (2 : ℝ)).differentiableAt))
      · have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * s)) s := by
          have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
            simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * s) * 2) s :=
            (Real.hasDerivAt_exp (2 * s)).comp s h1
          convert h2 using 1
          ring
        have hprod := (hz_diff 3 s).hasDerivAt.fun_mul hexp
        rw [hprod.deriv, hz_ode s 3]
        simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
    refine ⟨g 0, fun t => ?_⟩
    have hgt := hg t
    simp only [g] at hgt
    calc z t 3 = (z t 3 * Real.exp (2 * t)) * Real.exp (-2 * t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ = g 0 * Real.exp (-2 * t) := by rw [hgt]
  have hc4 : ∃ a4, ∀ t, z t 4 = a4 * Real.exp (-2 * t) := by
    let g : ℝ → ℝ := fun t => z t 4 * Real.exp (2 * t)
    have hg : ∀ t, g t = g 0 := by
      intro t
      refine is_const_of_deriv_eq_zero (fun s => ?_) (fun s => ?_) t 0
      · exact (hz_diff 4 s).fun_mul ((Real.differentiable_exp.differentiableAt).comp s
          ((differentiable_id.const_mul (2 : ℝ)).differentiableAt))
      · have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * s)) s := by
          have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
            simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * s) * 2) s :=
            (Real.hasDerivAt_exp (2 * s)).comp s h1
          convert h2 using 1
          ring
        have hprod := (hz_diff 4 s).hasDerivAt.fun_mul hexp
        rw [hprod.deriv, hz_ode s 4]
        simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
    refine ⟨g 0, fun t => ?_⟩
    have hgt := hg t
    simp only [g] at hgt
    calc z t 4 = (z t 4 * Real.exp (2 * t)) * Real.exp (-2 * t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ = g 0 * Real.exp (-2 * t) := by rw [hgt]
  have hc5 : ∃ a5, ∀ t, z t 5 = a5 * Real.exp (2 * t) := by
    let g : ℝ → ℝ := fun t => z t 5 * Real.exp (-2 * t)
    have hg : ∀ t, g t = g 0 := by
      intro t
      refine is_const_of_deriv_eq_zero (fun s => ?_) (fun s => ?_) t 0
      · exact (hz_diff 5 s).fun_mul ((Real.differentiable_exp.differentiableAt).comp s
          ((differentiable_id.const_mul (-2 : ℝ)).differentiableAt))
      · have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * s)) s := by
          have h1 : HasDerivAt (fun u : ℝ => -2 * u) (-2) s := by
            simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * s) * -2) s :=
            (Real.hasDerivAt_exp (-2 * s)).comp s h1
          convert h2 using 1
          ring
        have hprod := (hz_diff 5 s).hasDerivAt.fun_mul hexp
        rw [hprod.deriv, hz_ode s 5]
        simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
    refine ⟨g 0, fun t => ?_⟩
    have hgt := hg t
    simp only [g] at hgt
    calc z t 5 = (z t 5 * Real.exp (-2 * t)) * Real.exp (2 * t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ = g 0 * Real.exp (2 * t) := by rw [hgt]
  have hc6 : ∃ a6, ∀ t, z t 6 = a6 * Real.exp (2 * t) := by
    let g : ℝ → ℝ := fun t => z t 6 * Real.exp (-2 * t)
    have hg : ∀ t, g t = g 0 := by
      intro t
      refine is_const_of_deriv_eq_zero (fun s => ?_) (fun s => ?_) t 0
      · exact (hz_diff 6 s).fun_mul ((Real.differentiable_exp.differentiableAt).comp s
          ((differentiable_id.const_mul (-2 : ℝ)).differentiableAt))
      · have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * s)) s := by
          have h1 : HasDerivAt (fun u : ℝ => -2 * u) (-2) s := by
            simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * s) * -2) s :=
            (Real.hasDerivAt_exp (-2 * s)).comp s h1
          convert h2 using 1
          ring
        have hprod := (hz_diff 6 s).hasDerivAt.fun_mul hexp
        rw [hprod.deriv, hz_ode s 6]
        simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
    refine ⟨g 0, fun t => ?_⟩
    have hgt := hg t
    simp only [g] at hgt
    calc z t 6 = (z t 6 * Real.exp (-2 * t)) * Real.exp (2 * t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ = g 0 * Real.exp (2 * t) := by rw [hgt]
  let ω := 2 * Real.sqrt 2
  have hc78 : ∃ a7 a8, ∀ t,
      z t 7 = a7 * Real.cos (ω * t) - a8 * Real.sin (ω * t) ∧
      z t 8 = a7 * Real.sin (ω * t) + a8 * Real.cos (ω * t) := by
    let u : ℝ → ℝ := fun t => z t 7 * Real.cos (ω * t) + z t 8 * Real.sin (ω * t)
    let v : ℝ → ℝ := fun t => z t 8 * Real.cos (ω * t) - z t 7 * Real.sin (ω * t)
    have hd_cos : ∀ s, HasDerivAt (fun r => Real.cos (ω * r)) (-ω * Real.sin (ω * s)) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => ω * r) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      have h2 : HasDerivAt (fun r => Real.cos (ω * r)) (-Real.sin (ω * s) * ω) s :=
        (Real.hasDerivAt_cos (ω * s)).comp s h1
      convert h2 using 1
      ring
    have hd_sin : ∀ s, HasDerivAt (fun r => Real.sin (ω * r)) (ω * Real.cos (ω * s)) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => ω * r) ω s := by
        simpa using (hasDerivAt_id s).const_mul ω
      have h2 : HasDerivAt (fun r => Real.sin (ω * r)) (Real.cos (ω * s) * ω) s :=
        (Real.hasDerivAt_sin (ω * s)).comp s h1
      convert h2 using 1
      ring
    have hu : ∀ t, u t = u 0 := by
      intro t
      refine is_const_of_deriv_eq_zero (fun s => ?_) (fun s => ?_) t 0
      · exact ((hz_diff 7 s).fun_mul (hd_cos s).differentiableAt).fun_add
          ((hz_diff 8 s).fun_mul (hd_sin s).differentiableAt)
      · have hprod := ((hz_diff 7 s).hasDerivAt.fun_mul (hd_cos s)).fun_add
          ((hz_diff 8 s).hasDerivAt.fun_mul (hd_sin s))
        rw [hprod.deriv, hz_ode s 7, hz_ode s 8]
        simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ω]
        ring
    have hv : ∀ t, v t = v 0 := by
      intro t
      refine is_const_of_deriv_eq_zero (fun s => ?_) (fun s => ?_) t 0
      · exact ((hz_diff 8 s).fun_mul (hd_cos s).differentiableAt).fun_sub
          ((hz_diff 7 s).fun_mul (hd_sin s).differentiableAt)
      · have hprod := ((hz_diff 8 s).hasDerivAt.fun_mul (hd_cos s)).fun_sub
          ((hz_diff 7 s).hasDerivAt.fun_mul (hd_sin s))
        rw [hprod.deriv, hz_ode s 7, hz_ode s 8]
        simp [blockDiagM2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ω]
        ring
    refine ⟨u 0, v 0, fun t => ?_⟩
    have hut := hu t
    have hvt := hv t
    simp only [u, v] at hut hvt
    have htrig := Real.sin_sq_add_cos_sq (ω * t)
    refine ⟨?_, ?_⟩
    · calc z t 7 = z t 7 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by rw [htrig, mul_one]
        _ = (z t 7 * Real.cos (ω * t) + z t 8 * Real.sin (ω * t)) * Real.cos (ω * t) -
            (z t 8 * Real.cos (ω * t) - z t 7 * Real.sin (ω * t)) * Real.sin (ω * t) := by ring
        _ = u 0 * Real.cos (ω * t) - v 0 * Real.sin (ω * t) := by rw [hut, hvt]
    · calc z t 8 = z t 8 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by rw [htrig, mul_one]
        _ = (z t 7 * Real.cos (ω * t) + z t 8 * Real.sin (ω * t)) * Real.sin (ω * t) +
            (z t 8 * Real.cos (ω * t) - z t 7 * Real.sin (ω * t)) * Real.cos (ω * t) := by ring
        _ = u 0 * Real.sin (ω * t) + v 0 * Real.cos (ω * t) := by rw [hut, hvt]
  rcases hc0 with ⟨a0, ha0⟩
  rcases hc1 with ⟨a1, ha1⟩
  rcases hc2 with ⟨a2, ha2⟩
  rcases hc3 with ⟨a3, ha3⟩
  rcases hc4 with ⟨a4, ha4⟩
  rcases hc5 with ⟨a5, ha5⟩
  rcases hc6 with ⟨a6, ha6⟩
  rcases hc78 with ⟨a7, a8, ha78⟩
  let c : Fin 9 → ℝ := ![a0, a1, a2, a3, a4, a5, a6, a7, a8]
  have hc : ∀ t, y t = torusGeneralSolution9 c t := by
    intro t
    have hy_eq : y t = basisMat.mulVec (z t) := by
      simp only [z, Matrix.mulVec_mulVec, basisMat_mul_invBasisMat, Matrix.one_mulVec]
    rw [hy_eq]
    ext i
    fin_cases i <;>
      simp [c, basisMat, torusGeneralSolution9, vecHBasis, vecH1, vecH2, vecH3, vecH4, vecH5,
        vecH6, vecH7, vecH8, vecH9, ha0 t, ha1 t, ha2 t, ha3 t, ha4 t, ha5 t, ha6 t, (ha78 t).1,
        (ha78 t).2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ω] <;>
      ring
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have hsol0 : ∀ d : Fin 9 → ℝ, torusGeneralSolution9 d 0 = basisMat.mulVec d := by
    intro d
    ext i
    fin_cases i <;>
      simp [torusGeneralSolution9, basisMat, vecHBasis, vecH1, vecH2, vecH3, vecH4, vecH5,
        vecH6, vecH7, vecH8, vecH9, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring
  have hmul : basisMat.mulVec c' = y 0 := by
    rw [← hsol0 c', ← hc' 0]
  have hmulc : basisMat.mulVec c = y 0 := by
    rw [← hsol0 c, ← hc 0]
  have hinv' := congr_arg invBasisMat.mulVec hmul
  have hinvc := congr_arg invBasisMat.mulVec hmulc
  simp only [Matrix.mulVec_mulVec, invBasisMat_mul_basisMat, Matrix.one_mulVec] at hinv' hinvc
  exact hinv'.trans hinvc.symm

/-- Counterexample showing the oscillatory ansatz
$c_8 \mathbf{h}_8 \cos(2\sqrt{2}t) + c_9 \mathbf{h}_9 \sin(2\sqrt{2}t)$ printed in
`Maxwell_arxiv.tex:973` does not solve
$\frac{d}{dt}[\tilde{E}H]^\top = \mathcal{M}_2[\tilde{E}H]^\top$
when $c_8 \neq c_9$ (for instance $c_8 = 1, c_9 = 0$ at $t = 0$). -/
theorem torusPaperOscillatory_not_solution (c8 c9 : ℝ) (hne : c8 ≠ c9) :
    let y : ℝ → Fin 9 → ℝ := fun t =>
      (c8 * Real.cos (2 * Real.sqrt 2 * t)) • vecH8 +
      (c9 * Real.sin (2 * Real.sqrt 2 * t)) • vecH9
    ∃ i : Fin 9, deriv (fun s => y s i) 0 ≠ (matM2.mulVec (y 0)) i := by
  intro y
  use 0
  let ω := 2 * Real.sqrt 2
  have hd_cos : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * 0)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ω * s) ω 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    have h2 : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * 0) * ω) 0 :=
      (Real.hasDerivAt_cos (ω * 0)).comp (0 : ℝ) h1
    convert h2 using 1
    ring
  have hd_sin : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * 0)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ω * s) ω 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    have h2 : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * 0) * ω) 0 :=
      (Real.hasDerivAt_sin (ω * 0)).comp (0 : ℝ) h1
    convert h2 using 1
    ring
  have hy0 : HasDerivAt (fun s => y s 0)
      (c8 * (-ω * Real.sin (ω * 0)) * vecH8 0 + c9 * (ω * Real.cos (ω * 0)) * vecH9 0) 0 := by
    have h2 := ((hd_cos.const_mul c8).mul_const (vecH8 0)).fun_add
      ((hd_sin.const_mul c9).mul_const (vecH9 0))
    convert h2 using 1
  rw [hy0.deriv]
  have hlhs : c8 * (-ω * Real.sin (ω * 0)) * vecH8 0 + c9 * (ω * Real.cos (ω * 0)) * vecH9 0 =
      -2 * c9 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [vecH8, vecH9, ω, mul_zero, Real.sin_zero, Real.cos_zero, Matrix.cons_val_zero,
      mul_one, zero_add]
    calc c9 * (2 * Real.sqrt 2) * -(Real.sqrt 2 / 2) =
          -(c9 * (Real.sqrt 2 * Real.sqrt 2)) := by ring
      _ = -(c9 * 2) := by rw [hsq]
      _ = -2 * c9 := by ring
  have hrhs : (matM2.mulVec (y 0)) 0 = -2 * c8 := by
    simp [y, matM2, vecH8, vecH9, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hlhs, hrhs]
  intro heq
  apply hne
  linarith

attribute [nolint defsWithUnderscore] TorusIdx tauT1 tauT2 TorusForm0
  TorusForm1.c1 TorusForm1.c2 TorusForm2
  instZeroTorusForm1 instAddTorusForm1 instNegTorusForm1 instSubTorusForm1
  instSMulNatTorusForm1 instSMulIntTorusForm1 instSMulRealTorusForm1
  instAddCommGroupTorusForm1 instModuleRealTorusForm1
  gridToTorus torusToForm2D0 torusToForm2D1 torusToForm2D2
  dcTorus0 dcTorus1 cochainComplexTorus starTorus0 starTorus1 starTorus2
  dtTorus0 dtTorus1 dtTorus2 packEH unpackEH
  matM matM1 matM1Ext lift9To12 matM2
  vecH1 vecH2 vecH3 vecH4 vecH5 vecH5Paper vecH6 vecH7 vecH8 vecH9
  vecHBasis basisMat invBasisMat torusGeneralSolution9 torusGeneralSolution12

end Papers.arxiv_2510_26427
