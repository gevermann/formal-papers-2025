module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.Basic.Complex.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric

/-!
# Preliminaries: The Generalized Loop Heisenberg-Virasoro Algebra

This module formalizes the foundational algebraic structures and preliminary definitions for the
generalized loop Heisenberg-Virasoro algebra $\mathcal{L}(\Gamma)$ over $\mathbb{C}$ associated
with an additive subgroup $\Gamma \le \mathbb{C}$, under standard Lean axioms.

## Main declarations

- **Admissible deformation parameter (`IsAdmissibleEps`)**:
  - `IsAdmissibleEps`: the complex parameter condition
    $(\mathrm{Re}\,\varepsilon > 0 \land \varepsilon^{-1} \notin \mathbb{Z}) \lor
    (\mathrm{Re}\,\varepsilon = 0 \land \mathrm{Im}\,\varepsilon > 0)$.
  - `IsAdmissibleEps.ne_zero`, `IsAdmissibleEps.inv_ne_intCast`,
    `IsAdmissibleEps.one_add_mul_intCast_ne_zero`, `IsAdmissibleEps.one_add_intCast_mul_ne_zero`:
    non-vanishing consequences ensuring well-defined denominators $1 + \varepsilon n \neq 0$ for all
    $n \in \mathbb{Z}$.
  - `isAdmissibleEps_two_div_three`, `isAdmissibleEps_I`: concrete inhabitants in both branches.
- **Additive subgroups of $\mathbb{C}$ (`intMem`, `intAddSubgroup`, `gaussianIntAddSubgroup`)**:
  - `intMem`: canonical embedding $\mathbb{Z} \hookrightarrow \Gamma$ when $1 \in \Gamma$.
  - `intAddSubgroup`, `gaussianIntAddSubgroup`: concrete subgroups $\mathbb{Z} \le \mathbb{C}$ and
    $\mathbb{Z}[i] \le \mathbb{C}$ satisfying $1 \in \Gamma$.
- **Carrier, basis, coordinates, and multilinear constructors**:
  - `BasisTag`, `GenLoopHeisenbergVirasoro`: finitely supported combinations of basis elements
    $L_{\alpha,i}$ (`virGen`) and $H_{\beta,j}$ (`heisGen`) for $\alpha, \beta \in \Gamma$ and
    $i, j \in \mathbb{Z}$.
  - `equivFinsupp`, `canonicalBasis`, `virCoord`, `heisCoord`, `mkLinear`, `mkBilin`,
    `linearMap_ext`, `bilin_ext`: linear-algebraic and bilinear-map infrastructure on
    $\mathcal{L}(\Gamma)$.
- **Lie algebra structure**:
  - `instLieRing`, `instLieAlgebra`: Lie algebra structure on `GenLoopHeisenbergVirasoro Γ` over
    $\mathbb{C}$ with $[L_{\alpha,i}, L_{\beta,j}] = (\alpha - \beta) L_{\alpha+\beta, i+j}$,
    $[L_{\alpha,i}, H_{\beta,j}] = -\beta H_{\alpha+\beta, i+j}$, and
    $[H_{\alpha,i}, H_{\beta,j}] = 0$.
- **Distinguished Lie subalgebras, $\Gamma$-grading, and homogeneous derivations**:
  - `loopVirasoroSubalgebra`: the centerless generalized loop Virasoro subalgebra $\mathcal{LV}$.
  - `genWittSubalgebra`: the generalized Witt subalgebra $\mathrm{span}\{L_{\alpha,0}\}$.
  - `wittSubalgebra`, `wittGen`, `wittBasis`: the classical Witt subalgebra
    $\mathcal{W} = \mathrm{span}\{L_{n,0} \mid n \in \mathbb{Z}\}$ when $1 \in \Gamma$.
  - `weightSpace`, `weightSpace_eq_span`, `lie_mem_weightSpace`, `weightSpace_isInternal`:
    semisimple $\mathrm{ad}(L_{0,0})$ weight spaces $\mathcal{L}(\Gamma)_\mu$ and internal direct
    sum decomposition $\mathcal{L}(\Gamma) = \bigoplus_{\mu \in \Gamma} \mathcal{L}(\Gamma)_\mu$.
  - `derivationOfDegree`: the submodule $(\mathrm{Der}\,\mathcal{L}(\Gamma))_\gamma$ of derivations
    of degree $\gamma \in \Gamma$, together with inner derivation membership.
- **Compatible left-symmetric algebra predicate (`IsCompatibleLeftSymmetric`)**:
  - `IsCompatibleLeftSymmetric`, `isCompatibleLeftSymmetric_iff`: compatibility of a left-symmetric
    bilinear product with a Lie algebra bracket over $\mathbb{C}$.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 1 and
  Section 3 preliminaries:
  - Lines 123–127: `IsAdmissibleEps` and non-vanishing properties of $\varepsilon \in \mathbb{C}$.
  - Lines 129–135: `BasisTag`, `GenLoopHeisenbergVirasoro`, `virGen`, `heisGen`, `canonicalBasis`,
    `instLieRing`, `instLieAlgebra`, `lie_virGen_virGen`, `lie_virGen_heisGen`,
    `lie_heisGen_virGen`, `lie_heisGen_heisGen`.
  - Line 136: `loopVirasoroSubalgebra`, `genWittSubalgebra`.
  - Lines 137–139: `weightSpace`, `weightSpace_eq_span`, `lie_mem_weightSpace`,
    `weightSpace_isInternal`.
  - Lines 140–141: `derivationOfDegree`, `ad_virGen_mem_derivationOfDegree`,
    `ad_heisGen_mem_derivationOfDegree`.
  - Lines 425–437: `IsCompatibleLeftSymmetric`, `isCompatibleLeftSymmetric_iff`.
  - Lines 438, 452: `wittSubalgebra`, `wittGen`, `wittBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_10970

/-! ### 1. Admissible Complex Parameter `ε` -/

/-- Admissibility condition on the complex parameter $\varepsilon \in \mathbb{C}$: either
$\mathrm{Re}\,\varepsilon > 0$ with $\varepsilon^{-1} \notin \mathbb{Z}$, or
$\mathrm{Re}\,\varepsilon = 0$ with $\mathrm{Im}\,\varepsilon > 0$. -/
def IsAdmissibleEps (ε : ℂ) : Prop :=
  (0 < ε.re ∧ ∀ n : ℤ, ε⁻¹ ≠ (n : ℂ)) ∨ (ε.re = 0 ∧ 0 < ε.im)

/-- Definitional unfolding of `IsAdmissibleEps`. -/
theorem isAdmissibleEps_def (ε : ℂ) :
    IsAdmissibleEps ε = ((0 < ε.re ∧ ∀ n : ℤ, ε⁻¹ ≠ (n : ℂ)) ∨ (ε.re = 0 ∧ 0 < ε.im)) := rfl

@[simp, grind =]
theorem isAdmissibleEps_iff {ε : ℂ} :
    IsAdmissibleEps ε ↔ (0 < ε.re ∧ ∀ n : ℤ, ε⁻¹ ≠ (n : ℂ)) ∨ (ε.re = 0 ∧ 0 < ε.im) := Iff.rfl

/-- Every admissible parameter $\varepsilon \in \mathbb{C}$ is nonzero. -/
theorem IsAdmissibleEps.ne_zero {ε : ℂ} (hε : IsAdmissibleEps ε) : ε ≠ 0 := by
  rintro rfl
  rcases hε with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h

/-- For every admissible parameter $\varepsilon \in \mathbb{C}$ and integer $n \in \mathbb{Z}$,
$\varepsilon^{-1} \neq n$. -/
theorem IsAdmissibleEps.inv_ne_intCast {ε : ℂ} (hε : IsAdmissibleEps ε) (n : ℤ) :
    ε⁻¹ ≠ (n : ℂ) := by
  rcases hε with ⟨_, hinv⟩ | ⟨hre, him⟩
  · exact hinv n
  · intro hEq
    have hmul : ε * ε⁻¹ = 1 := mul_inv_cancel₀ (by rintro rfl; simp at him)
    rw [hEq] at hmul
    have hre1 : (ε * (n : ℂ)).re = (1 : ℂ).re := congr_arg Complex.re hmul
    simp [Complex.mul_re, hre] at hre1

/-- For every admissible parameter $\varepsilon \in \mathbb{C}$ and integer $n \in \mathbb{Z}$,
$1 + \varepsilon n \neq 0$. -/
theorem IsAdmissibleEps.one_add_mul_intCast_ne_zero {ε : ℂ} (hε : IsAdmissibleEps ε) (n : ℤ) :
    1 + ε * (n : ℂ) ≠ 0 := by
  intro hzero
  have hmul : ε * ((-n : ℤ) : ℂ) = 1 := by
    push_cast
    rw [mul_neg, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_right hzero
  have hinv : ε⁻¹ = ((-n : ℤ) : ℂ) := by
    calc
      ε⁻¹ = ε⁻¹ * (ε * ((-n : ℤ) : ℂ)) := by rw [hmul, mul_one]
      _ = (ε⁻¹ * ε) * ((-n : ℤ) : ℂ) := (mul_assoc _ _ _).symm
      _ = ((-n : ℤ) : ℂ) := by rw [inv_mul_cancel₀ hε.ne_zero, one_mul]
  exact hε.inv_ne_intCast (-n) hinv

/-- Commuted variant $1 + n \varepsilon \neq 0$ for admissible $\varepsilon \in \mathbb{C}$ and
$n \in \mathbb{Z}$. -/
theorem IsAdmissibleEps.one_add_intCast_mul_ne_zero {ε : ℂ} (hε : IsAdmissibleEps ε) (n : ℤ) :
    1 + (n : ℂ) * ε ≠ 0 :=
  mul_comm (n : ℂ) ε ▸ hε.one_add_mul_intCast_ne_zero n

/-- Subtraction variant $1 - \varepsilon n \neq 0$ for admissible $\varepsilon \in \mathbb{C}$ and
$n \in \mathbb{Z}$. -/
theorem IsAdmissibleEps.one_sub_mul_intCast_ne_zero {ε : ℂ} (hε : IsAdmissibleEps ε) (n : ℤ) :
    1 - ε * (n : ℂ) ≠ 0 := by
  simpa [sub_eq_add_neg] using hε.one_add_mul_intCast_ne_zero (-n)

/-- Commuted subtraction variant $1 - n \varepsilon \neq 0$ for admissible
$\varepsilon \in \mathbb{C}$ and $n \in \mathbb{Z}$. -/
theorem IsAdmissibleEps.one_sub_intCast_mul_ne_zero {ε : ℂ} (hε : IsAdmissibleEps ε) (n : ℤ) :
    1 - (n : ℂ) * ε ≠ 0 :=
  mul_comm (n : ℂ) ε ▸ hε.one_sub_mul_intCast_ne_zero n

/-- Concrete benchmark: $\varepsilon = 2/3$ satisfies the first branch of `IsAdmissibleEps`. -/
theorem isAdmissibleEps_two_div_three : IsAdmissibleEps (2 / 3 : ℂ) := by
  left
  refine ⟨by norm_num, fun n hn ↦ ?_⟩
  have hre : ((2 / 3 : ℂ)⁻¹).re = (n : ℂ).re := congr_arg Complex.re hn
  have h3 : (3 : ℝ) / 2 = (n : ℝ) := by simpa using hre
  have hmul : (2 : ℤ) * n = 3 := by
    have hmulR : (2 : ℝ) * (n : ℝ) = 3 := by linarith
    exact_mod_cast hmulR
  omega

/-- Concrete benchmark: $\varepsilon = i$ satisfies the second branch of `IsAdmissibleEps`. -/
theorem isAdmissibleEps_I : IsAdmissibleEps Complex.I :=
  Or.inr ⟨Complex.I_re, by simp⟩

/-! ### 2. Integer Subgroup Embedding and Concrete Additive Subgroups of `ℂ` -/

/-- Canonical integer embedding $\mathbb{Z} \to \Gamma$ into an additive subgroup
$\Gamma \le \mathbb{C}$ containing $1$. -/
def intMem {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) : Γ :=
  ⟨(n : ℂ), by simpa using Γ.zsmul_mem h1 n⟩

/-- Definitional unfolding of `intMem`. -/
theorem intMem_def {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    intMem h1 n = ⟨(n : ℂ), by simpa using Γ.zsmul_mem h1 n⟩ := rfl

@[simp, grind =]
theorem coe_intMem {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    ((intMem h1 n : Γ) : ℂ) = (n : ℂ) := rfl

@[simp, grind =]
theorem intMem_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) : intMem h1 0 = 0 := by ext; simp

@[simp, grind =]
theorem intMem_one {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) : intMem h1 1 = ⟨1, h1⟩ := by ext; simp

@[simp, grind =]
theorem intMem_neg {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    intMem h1 (-n) = -intMem h1 n := by ext; simp

@[simp, grind =]
theorem intMem_add {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (m n : ℤ) :
    intMem h1 (m + n) = intMem h1 m + intMem h1 n := by ext; simp

@[simp, grind =]
theorem intMem_sub {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (m n : ℤ) :
    intMem h1 (m - n) = intMem h1 m - intMem h1 n := by ext; simp

/-- The integer embedding `intMem h1 : ℤ → Γ` is injective. -/
theorem intMem_injective {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    Function.Injective (intMem h1) := fun _ _ h ↦ Int.cast_injective (congr_arg Subtype.val h)

@[simp, grind =]
theorem intMem_inj {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) {m n : ℤ} :
    intMem h1 m = intMem h1 n ↔ m = n := (intMem_injective h1).eq_iff

@[simp, grind =]
theorem intMem_eq_zero {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) {n : ℤ} :
    intMem h1 n = 0 ↔ n = 0 := by rw [← intMem_zero h1, intMem_inj]

/-- The additive subgroup $\mathbb{Z} \le \mathbb{C}$ generated by $1$. -/
def intAddSubgroup : AddSubgroup ℂ := AddSubgroup.zmultiples (1 : ℂ)

/-- Definitional unfolding of `intAddSubgroup`. -/
theorem intAddSubgroup_def : intAddSubgroup = AddSubgroup.zmultiples (1 : ℂ) := rfl

/-- $1 \in \mathbb{Z} \le \mathbb{C}$. -/
theorem one_mem_intAddSubgroup : (1 : ℂ) ∈ intAddSubgroup := AddSubgroup.mem_zmultiples (1 : ℂ)

@[simp, grind =]
theorem mem_intAddSubgroup_iff {z : ℂ} : z ∈ intAddSubgroup ↔ ∃ n : ℤ, (n : ℂ) = z := by
  simp [intAddSubgroup, AddSubgroup.mem_zmultiples_iff]

/-- The imaginary unit $i$ does not belong to $\mathbb{Z} \le \mathbb{C}$. -/
theorem I_notMem_intAddSubgroup : Complex.I ∉ intAddSubgroup := by
  rw [mem_intAddSubgroup_iff]
  rintro ⟨n, hn⟩
  have him : (n : ℂ).im = Complex.I.im := congr_arg Complex.im hn
  simp at him

/-- The additive subgroup $\mathbb{Z}[i] \le \mathbb{C}$ of Gaussian integers. -/
def gaussianIntAddSubgroup : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (1 : ℂ) ⊔ AddSubgroup.zmultiples Complex.I

/-- Definitional unfolding of `gaussianIntAddSubgroup`. -/
theorem gaussianIntAddSubgroup_def :
    gaussianIntAddSubgroup = AddSubgroup.zmultiples (1 : ℂ) ⊔ AddSubgroup.zmultiples Complex.I :=
  rfl

/-- $1 \in \mathbb{Z}[i] \le \mathbb{C}$. -/
theorem one_mem_gaussianIntAddSubgroup : (1 : ℂ) ∈ gaussianIntAddSubgroup :=
  AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples (1 : ℂ))

/-- $i \in \mathbb{Z}[i] \le \mathbb{C}$. -/
theorem I_mem_gaussianIntAddSubgroup : Complex.I ∈ gaussianIntAddSubgroup :=
  AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples Complex.I)

/-! ### 3. Basis Tags, Carrier, Coordinates, and Bilinear Constructors -/

/-- Index type for the canonical basis $\{L_{\alpha,i}, H_{\beta,j} \mid \alpha,\beta \in \Gamma,
i,j \in \mathbb{Z}\}$ of the generalized loop Heisenberg-Virasoro algebra $\mathcal{L}(\Gamma)$. -/
inductive BasisTag (Γ : AddSubgroup ℂ) : Type
  /-- Index for the Virasoro-sector generator $L_{\alpha,i}$. -/
  | vir (α : Γ) (i : ℤ)
  /-- Index for the Heisenberg-sector generator $H_{\beta,j}$. -/
  | heis (β : Γ) (j : ℤ)

/-- Underlying $\mathbb{C}$-vector space of the generalized loop Heisenberg-Virasoro algebra
$\mathcal{L}(\Gamma)$ for an additive subgroup $\Gamma \le \mathbb{C}$, represented as finitely
supported $\mathbb{C}$-linear combinations of `BasisTag Γ`. -/
@[ext]
structure GenLoopHeisenbergVirasoro (Γ : AddSubgroup ℂ) : Type where
  /-- Finitely supported coordinate function on the canonical basis tags. -/
  coeffs : BasisTag Γ →₀ ℂ

noncomputable section ModuleStructure

variable {Γ : AddSubgroup ℂ}

/-- Zero element of `GenLoopHeisenbergVirasoro Γ`. -/
instance instZeroGenLoopHeisenbergVirasoro : Zero (GenLoopHeisenbergVirasoro Γ) := ⟨⟨0⟩⟩

/-- Default `0` inhabitant of `GenLoopHeisenbergVirasoro Γ`. -/
instance instInhabitedGenLoopHeisenbergVirasoro : Inhabited (GenLoopHeisenbergVirasoro Γ) := ⟨0⟩

/-- Coordinatewise addition on `GenLoopHeisenbergVirasoro Γ`. -/
instance instAddGenLoopHeisenbergVirasoro : Add (GenLoopHeisenbergVirasoro Γ) :=
  ⟨fun x y ↦ ⟨x.coeffs + y.coeffs⟩⟩

/-- Coordinatewise negation on `GenLoopHeisenbergVirasoro Γ`. -/
instance instNegGenLoopHeisenbergVirasoro : Neg (GenLoopHeisenbergVirasoro Γ) :=
  ⟨fun x ↦ ⟨-x.coeffs⟩⟩

/-- Coordinatewise subtraction on `GenLoopHeisenbergVirasoro Γ`. -/
instance instSubGenLoopHeisenbergVirasoro : Sub (GenLoopHeisenbergVirasoro Γ) :=
  ⟨fun x y ↦ ⟨x.coeffs - y.coeffs⟩⟩

/-- Natural-number scalar action on `GenLoopHeisenbergVirasoro Γ`. -/
instance instSMulNatGenLoopHeisenbergVirasoro : SMul ℕ (GenLoopHeisenbergVirasoro Γ) :=
  ⟨fun n x ↦ ⟨n • x.coeffs⟩⟩

/-- Integer scalar action on `GenLoopHeisenbergVirasoro Γ`. -/
instance instSMulIntGenLoopHeisenbergVirasoro : SMul ℤ (GenLoopHeisenbergVirasoro Γ) :=
  ⟨fun z x ↦ ⟨z • x.coeffs⟩⟩

/-- Complex scalar multiplication on `GenLoopHeisenbergVirasoro Γ`. -/
instance instSMulComplexGenLoopHeisenbergVirasoro : SMul ℂ (GenLoopHeisenbergVirasoro Γ) :=
  ⟨fun c x ↦ ⟨c • x.coeffs⟩⟩

@[simp, grind =] theorem coeffs_zero : (0 : GenLoopHeisenbergVirasoro Γ).coeffs = 0 := rfl

@[simp, grind =]
theorem coeffs_add (x y : GenLoopHeisenbergVirasoro Γ) : (x + y).coeffs = x.coeffs + y.coeffs :=
  rfl

@[simp, grind =]
theorem coeffs_neg (x : GenLoopHeisenbergVirasoro Γ) : (-x).coeffs = -x.coeffs := rfl

@[simp, grind =]
theorem coeffs_sub (x y : GenLoopHeisenbergVirasoro Γ) : (x - y).coeffs = x.coeffs - y.coeffs :=
  rfl

@[simp]
theorem coeffs_nsmul (n : ℕ) (x : GenLoopHeisenbergVirasoro Γ) : (n • x).coeffs = n • x.coeffs :=
  rfl

@[simp]
theorem coeffs_zsmul (z : ℤ) (x : GenLoopHeisenbergVirasoro Γ) : (z • x).coeffs = z • x.coeffs :=
  rfl

@[simp, grind =]
theorem coeffs_smul (c : ℂ) (x : GenLoopHeisenbergVirasoro Γ) : (c • x).coeffs = c • x.coeffs :=
  rfl

/-- Additive abelian group structure on `GenLoopHeisenbergVirasoro Γ`. -/
instance instAddCommGroupGenLoopHeisenbergVirasoro :
    AddCommGroup (GenLoopHeisenbergVirasoro Γ) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  nsmul n x := n • x
  nsmul_zero x := by ext; simp
  nsmul_succ n x := by ext; simp [add_smul]
  zsmul z x := z • x
  zsmul_zero' x := by ext; simp
  zsmul_succ' n x := by ext; simp [add_smul]
  zsmul_neg' n x := by ext; simp [Nat.succ_eq_add_one, add_smul]
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]

/-- $\mathbb{C}$-vector space structure on `GenLoopHeisenbergVirasoro Γ`. -/
instance instModuleComplexGenLoopHeisenbergVirasoro :
    Module ℂ (GenLoopHeisenbergVirasoro Γ) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp
  add_smul r s x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

@[simp]
theorem coeffs_sum {ι : Type*} (s : Finset ι) (f : ι → GenLoopHeisenbergVirasoro Γ) :
    (∑ k ∈ s, f k).coeffs = ∑ k ∈ s, (f k).coeffs := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical $\mathbb{C}$-linear equivalence between `GenLoopHeisenbergVirasoro Γ` and
`BasisTag Γ →₀ ℂ`. -/
def equivFinsupp : GenLoopHeisenbergVirasoro Γ ≃ₗ[ℂ] (BasisTag Γ →₀ ℂ) where
  toFun x := x.coeffs
  invFun f := ⟨f⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Definitional unfolding of `equivFinsupp`. -/
theorem equivFinsupp_def (x : GenLoopHeisenbergVirasoro Γ) : equivFinsupp x = x.coeffs := rfl

@[simp, grind =]
theorem equivFinsupp_apply (x : GenLoopHeisenbergVirasoro Γ) : equivFinsupp x = x.coeffs := rfl

@[simp, grind =]
theorem equivFinsupp_symm_apply (f : BasisTag Γ →₀ ℂ) : equivFinsupp.symm f = ⟨f⟩ := rfl

/-- Basis generator $L_{\alpha,i} \in \mathcal{L}(\Gamma)$ for $\alpha \in \Gamma$ and
$i \in \mathbb{Z}$. -/
def virGen (α : Γ) (i : ℤ) : GenLoopHeisenbergVirasoro Γ := ⟨Finsupp.single (BasisTag.vir α i) 1⟩

/-- Definitional unfolding of `virGen`. -/
theorem virGen_def (α : Γ) (i : ℤ) : virGen α i = ⟨Finsupp.single (BasisTag.vir α i) 1⟩ := rfl

/-- Basis generator $H_{\beta,j} \in \mathcal{L}(\Gamma)$ for $\beta \in \Gamma$ and
$j \in \mathbb{Z}$. -/
def heisGen (β : Γ) (j : ℤ) : GenLoopHeisenbergVirasoro Γ :=
  ⟨Finsupp.single (BasisTag.heis β j) 1⟩

/-- Definitional unfolding of `heisGen`. -/
theorem heisGen_def (β : Γ) (j : ℤ) : heisGen β j = ⟨Finsupp.single (BasisTag.heis β j) 1⟩ := rfl

/-- Canonical basis vector indexed by an arbitrary `BasisTag Γ`. -/
def basisGen : BasisTag Γ → GenLoopHeisenbergVirasoro Γ
  | .vir α i => virGen α i
  | .heis β j => heisGen β j

@[simp, grind =]
theorem basisGen_vir (α : Γ) (i : ℤ) : basisGen (BasisTag.vir α i) = virGen α i := rfl

@[simp, grind =]
theorem basisGen_heis (β : Γ) (j : ℤ) : basisGen (BasisTag.heis β j) = heisGen β j := rfl

/-- Coordinate representation of `basisGen t` as `Finsupp.single t 1`. -/
theorem coeffs_basisGen (t : BasisTag Γ) : (basisGen t).coeffs = Finsupp.single t 1 := by
  cases t <;> rfl

/-- Canonical $\mathbb{C}$-basis $\{L_{\alpha,i}, H_{\beta,j}\}$ of
`GenLoopHeisenbergVirasoro Γ` indexed by `BasisTag Γ`. -/
def canonicalBasis (Γ : AddSubgroup ℂ) :
    Module.Basis (BasisTag Γ) ℂ (GenLoopHeisenbergVirasoro Γ) :=
  Module.Basis.ofRepr equivFinsupp

/-- Definitional unfolding of `canonicalBasis`. -/
theorem canonicalBasis_def (Γ : AddSubgroup ℂ) :
    canonicalBasis Γ = Module.Basis.ofRepr equivFinsupp := rfl

/-- Evaluation of `canonicalBasis Γ` agrees with `basisGen`. -/
theorem canonicalBasis_eq_basisGen (t : BasisTag Γ) : canonicalBasis Γ t = basisGen t := by
  cases t <;> simp [canonicalBasis, virGen, heisGen]

@[simp, grind =]
theorem canonicalBasis_vir (α : Γ) (i : ℤ) :
    canonicalBasis Γ (BasisTag.vir α i) = virGen α i := by
  simp [canonicalBasis, virGen]

@[simp, grind =]
theorem canonicalBasis_heis (β : Γ) (j : ℤ) :
    canonicalBasis Γ (BasisTag.heis β j) = heisGen β j := by
  simp [canonicalBasis, heisGen]

/-- Coordinate representation under `canonicalBasis Γ` equals `.coeffs`. -/
theorem canonicalBasis_repr_eq_coeffs (x : GenLoopHeisenbergVirasoro Γ) :
    (canonicalBasis Γ).repr x = x.coeffs := rfl

@[simp, grind =]
theorem canonicalBasis_repr_virGen (α : Γ) (i : ℤ) :
    (canonicalBasis Γ).repr (virGen α i) = Finsupp.single (BasisTag.vir α i) 1 := rfl

@[simp, grind =]
theorem canonicalBasis_repr_heisGen (β : Γ) (j : ℤ) :
    (canonicalBasis Γ).repr (heisGen β j) = Finsupp.single (BasisTag.heis β j) 1 := rfl

/-- Coordinate functional extracting the $L_{\alpha,i}$-coefficient of an element in
$\mathcal{L}(\Gamma)$. -/
def virCoord (α : Γ) (i : ℤ) : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ where
  toFun x := x.coeffs (BasisTag.vir α i)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Definitional unfolding of `virCoord`. -/
theorem virCoord_def (α : Γ) (i : ℤ) (x : GenLoopHeisenbergVirasoro Γ) :
    virCoord α i x = x.coeffs (BasisTag.vir α i) := rfl

/-- Coordinate functional extracting the $H_{\beta,j}$-coefficient of an element in
$\mathcal{L}(\Gamma)$. -/
def heisCoord (β : Γ) (j : ℤ) : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ where
  toFun x := x.coeffs (BasisTag.heis β j)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Definitional unfolding of `heisCoord`. -/
theorem heisCoord_def (β : Γ) (j : ℤ) (x : GenLoopHeisenbergVirasoro Γ) :
    heisCoord β j x = x.coeffs (BasisTag.heis β j) := rfl

@[simp, grind =]
theorem virCoord_virGen (α α' : Γ) (i i' : ℤ) :
    virCoord α i (virGen α' i') = if α = α' ∧ i = i' then 1 else 0 := by
  classical
  simp only [virCoord_def, virGen_def, Finsupp.single_apply, BasisTag.vir.injEq]
  by_cases h : α = α' ∧ i = i'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(α' = α ∧ i' = i) := fun ⟨h₁, h₂⟩ ↦ h ⟨h₁.symm, h₂.symm⟩
    simp [h, h']

/-- Diagonal evaluation `virCoord α i (virGen α i) = 1`. -/
theorem virCoord_virGen_same (α : Γ) (i : ℤ) : virCoord α i (virGen α i) = 1 := by simp

/-- Off-diagonal evaluation `virCoord α i (virGen α' i') = 0` when `α ≠ α'` or `i ≠ i'`. -/
theorem virCoord_virGen_of_ne {α α' : Γ} {i i' : ℤ} (h : α ≠ α' ∨ i ≠ i') :
    virCoord α i (virGen α' i') = 0 := by
  rw [virCoord_virGen]
  rcases h with hα | hi
  · simp [hα]
  · simp [hi]

/-- Off-diagonal evaluation `virCoord α i (virGen α' i') = 0` when `α ≠ α'`. -/
theorem virCoord_virGen_of_ne_left {α α' : Γ} (h : α ≠ α') (i i' : ℤ) :
    virCoord α i (virGen α' i') = 0 :=
  virCoord_virGen_of_ne (Or.inl h)

/-- Off-diagonal evaluation `virCoord α i (virGen α i') = 0` when `i ≠ i'`. -/
theorem virCoord_virGen_of_ne_right (α : Γ) {i i' : ℤ} (h : i ≠ i') :
    virCoord α i (virGen α i') = 0 :=
  virCoord_virGen_of_ne (Or.inr h)

@[simp, grind =]
theorem virCoord_heisGen (α : Γ) (i : ℤ) (β : Γ) (j : ℤ) :
    virCoord α i (heisGen β j) = 0 := by
  simp [virCoord_def, heisGen_def]

@[simp, grind =]
theorem heisCoord_heisGen (β β' : Γ) (j j' : ℤ) :
    heisCoord β j (heisGen β' j') = if β = β' ∧ j = j' then 1 else 0 := by
  classical
  simp only [heisCoord_def, heisGen_def, Finsupp.single_apply, BasisTag.heis.injEq]
  by_cases h : β = β' ∧ j = j'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(β' = β ∧ j' = j) := fun ⟨h₁, h₂⟩ ↦ h ⟨h₁.symm, h₂.symm⟩
    simp [h, h']

/-- Diagonal evaluation `heisCoord β j (heisGen β j) = 1`. -/
theorem heisCoord_heisGen_same (β : Γ) (j : ℤ) : heisCoord β j (heisGen β j) = 1 := by simp

/-- Off-diagonal evaluation `heisCoord β j (heisGen β' j') = 0` when `β ≠ β'` or `j ≠ j'`. -/
theorem heisCoord_heisGen_of_ne {β β' : Γ} {j j' : ℤ} (h : β ≠ β' ∨ j ≠ j') :
    heisCoord β j (heisGen β' j') = 0 := by
  rw [heisCoord_heisGen]
  rcases h with hβ | hj
  · simp [hβ]
  · simp [hj]

/-- Off-diagonal evaluation `heisCoord β j (heisGen β' j') = 0` when `β ≠ β'`. -/
theorem heisCoord_heisGen_of_ne_left {β β' : Γ} (h : β ≠ β') (j j' : ℤ) :
    heisCoord β j (heisGen β' j') = 0 :=
  heisCoord_heisGen_of_ne (Or.inl h)

/-- Off-diagonal evaluation `heisCoord β j (heisGen β j') = 0` when `j ≠ j'`. -/
theorem heisCoord_heisGen_of_ne_right (β : Γ) {j j' : ℤ} (h : j ≠ j') :
    heisCoord β j (heisGen β j') = 0 :=
  heisCoord_heisGen_of_ne (Or.inr h)

@[simp, grind =]
theorem heisCoord_virGen (β : Γ) (j : ℤ) (α : Γ) (i : ℤ) :
    heisCoord β j (virGen α i) = 0 := by
  simp [heisCoord_def, virGen_def]

/-- Two elements of `GenLoopHeisenbergVirasoro Γ` coincide when all their Virasoro and Heisenberg
coordinates agree. -/
theorem ext_coord {x y : GenLoopHeisenbergVirasoro Γ}
    (hvir : ∀ (α : Γ) (i : ℤ), virCoord α i x = virCoord α i y)
    (hheis : ∀ (β : Γ) (j : ℤ), heisCoord β j x = heisCoord β j y) : x = y := by
  ext t
  cases t with
  | vir α i => exact hvir α i
  | heis β j => exact hheis β j

@[simp]
theorem virGen_ne_zero (α : Γ) (i : ℤ) : virGen α i ≠ 0 := by
  intro h
  have hc := congr_arg (virCoord α i) h
  simp at hc

@[simp]
theorem heisGen_ne_zero (β : Γ) (j : ℤ) : heisGen β j ≠ 0 := by
  intro h
  have hc := congr_arg (heisCoord β j) h
  simp at hc

@[simp]
theorem basisGen_ne_zero (t : BasisTag Γ) : basisGen t ≠ 0 := by
  cases t <;> simp

/-- Construct a $\mathbb{C}$-linear map out of `GenLoopHeisenbergVirasoro Γ` from its values on
`BasisTag Γ`. -/
def mkLinear {M : Type*} [AddCommGroup M] [Module ℂ M]
    (g : BasisTag Γ → M) : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M :=
  (canonicalBasis Γ).constr ℂ g

/-- Definitional unfolding of `mkLinear`. -/
theorem mkLinear_def {M : Type*} [AddCommGroup M] [Module ℂ M] (g : BasisTag Γ → M) :
    mkLinear g = (canonicalBasis Γ).constr ℂ g := rfl

@[simp, grind =]
theorem mkLinear_basisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (g : BasisTag Γ → M) (t : BasisTag Γ) : mkLinear g (basisGen t) = g t := by
  rw [mkLinear_def, ← canonicalBasis_eq_basisGen, Module.Basis.constr_basis]

@[simp, grind =]
theorem mkLinear_virGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (g : BasisTag Γ → M) (α : Γ) (i : ℤ) :
    mkLinear g (virGen α i) = g (BasisTag.vir α i) :=
  mkLinear_basisGen g (BasisTag.vir α i)

@[simp, grind =]
theorem mkLinear_heisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (g : BasisTag Γ → M) (β : Γ) (j : ℤ) :
    mkLinear g (heisGen β j) = g (BasisTag.heis β j) :=
  mkLinear_basisGen g (BasisTag.heis β j)

/-- Construct a $\mathbb{C}$-bilinear map on `GenLoopHeisenbergVirasoro Γ` from its values on pairs
of `BasisTag Γ`. -/
def mkBilin {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) :
    GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M :=
  mkLinear fun s ↦ mkLinear fun t ↦ f s t

/-- Definitional unfolding of `mkBilin`. -/
theorem mkBilin_def {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) :
    mkBilin f = mkLinear fun s ↦ mkLinear fun t ↦ f s t := rfl

@[simp, grind =]
theorem mkBilin_basisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) (s t : BasisTag Γ) :
    mkBilin f (basisGen s) (basisGen t) = f s t := by
  rw [mkBilin_def, mkLinear_basisGen, mkLinear_basisGen]

@[simp, grind =]
theorem mkBilin_virGen_virGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) (α β : Γ) (i j : ℤ) :
    mkBilin f (virGen α i) (virGen β j) = f (BasisTag.vir α i) (BasisTag.vir β j) :=
  mkBilin_basisGen f (BasisTag.vir α i) (BasisTag.vir β j)

@[simp, grind =]
theorem mkBilin_virGen_heisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) (α β : Γ) (i j : ℤ) :
    mkBilin f (virGen α i) (heisGen β j) = f (BasisTag.vir α i) (BasisTag.heis β j) :=
  mkBilin_basisGen f (BasisTag.vir α i) (BasisTag.heis β j)

@[simp, grind =]
theorem mkBilin_heisGen_virGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) (α β : Γ) (i j : ℤ) :
    mkBilin f (heisGen α i) (virGen β j) = f (BasisTag.heis α i) (BasisTag.vir β j) :=
  mkBilin_basisGen f (BasisTag.heis α i) (BasisTag.vir β j)

@[simp, grind =]
theorem mkBilin_heisGen_heisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : BasisTag Γ → BasisTag Γ → M) (α β : Γ) (i j : ℤ) :
    mkBilin f (heisGen α i) (heisGen β j) = f (BasisTag.heis α i) (BasisTag.heis β j) :=
  mkBilin_basisGen f (BasisTag.heis α i) (BasisTag.heis β j)

/-- Two $\mathbb{C}$-linear maps out of `GenLoopHeisenbergVirasoro Γ` are equal when they agree on
all `virGen` and `heisGen` basis elements. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M}
    (hvir : ∀ (α : Γ) (i : ℤ), f₁ (virGen α i) = f₂ (virGen α i))
    (hheis : ∀ (β : Γ) (j : ℤ), f₁ (heisGen β j) = f₂ (heisGen β j)) : f₁ = f₂ :=
  (canonicalBasis Γ).ext fun
    | .vir α i => by simpa using hvir α i
    | .heis β j => by simpa using hheis β j

/-- Basis-tag variant of `linearMap_ext`. -/
theorem linearMap_ext_basisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f₁ f₂ : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M}
    (h : ∀ t : BasisTag Γ, f₁ (basisGen t) = f₂ (basisGen t)) : f₁ = f₂ :=
  linearMap_ext (fun α i ↦ h (.vir α i)) (fun β j ↦ h (.heis β j))

/-- Two $\mathbb{C}$-bilinear maps on `GenLoopHeisenbergVirasoro Γ` are equal when they agree on
all four sector combinations `(virGen, virGen)`, `(virGen, heisGen)`, `(heisGen, virGen)`, and
`(heisGen, heisGen)`. -/
theorem bilin_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {B₁ B₂ : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M}
    (hvv : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      B₁ (virGen α i) (virGen β j) = B₂ (virGen α i) (virGen β j))
    (hvh : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      B₁ (virGen α i) (heisGen β j) = B₂ (virGen α i) (heisGen β j))
    (hhv : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      B₁ (heisGen α i) (virGen β j) = B₂ (heisGen α i) (virGen β j))
    (hhh : ∀ (α : Γ) (i : ℤ) (β : Γ) (j : ℤ),
      B₁ (heisGen α i) (heisGen β j) = B₂ (heisGen α i) (heisGen β j)) : B₁ = B₂ :=
  linearMap_ext
    (fun α i ↦ linearMap_ext (fun β j ↦ hvv α i β j) (fun β j ↦ hvh α i β j))
    (fun α i ↦ linearMap_ext (fun β j ↦ hhv α i β j) (fun β j ↦ hhh α i β j))

/-- Basis-tag variant of `bilin_ext`. -/
theorem bilin_ext_basisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    {B₁ B₂ : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M}
    (h : ∀ s t : BasisTag Γ, B₁ (basisGen s) (basisGen t) = B₂ (basisGen s) (basisGen t)) :
    B₁ = B₂ :=
  linearMap_ext_basisGen fun s ↦ linearMap_ext_basisGen fun t ↦ h s t

/-- Basis-tag extensionality for $\mathbb{C}$-trilinear maps on `GenLoopHeisenbergVirasoro Γ`. -/
theorem trilin_ext_basisGen {M : Type*} [AddCommGroup M] [Module ℂ M]
    {T₁ T₂ : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ]
      GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] M}
    (h : ∀ r s t : BasisTag Γ,
      T₁ (basisGen r) (basisGen s) (basisGen t) = T₂ (basisGen r) (basisGen s) (basisGen t)) :
    T₁ = T₂ :=
  linearMap_ext_basisGen fun r ↦ bilin_ext_basisGen fun s t ↦ h r s t

end ModuleStructure

/-! ### 4. Lie Algebra Structure on `GenLoopHeisenbergVirasoro Γ` -/

noncomputable section LieStructure

/-- Values of the Lie bracket of $\mathcal{L}(\Gamma)$ on pairs of canonical basis tags. -/
def lieBracketOnBasis {Γ : AddSubgroup ℂ} :
    BasisTag Γ → BasisTag Γ → GenLoopHeisenbergVirasoro Γ
  | .vir α i, .vir β j => ((α : ℂ) - (β : ℂ)) • virGen (α + β) (i + j)
  | .vir α i, .heis β j => (-(β : ℂ)) • heisGen (α + β) (i + j)
  | .heis α i, .vir β j => (α : ℂ) • heisGen (α + β) (i + j)
  | .heis _ _, .heis _ _ => 0

private theorem lieBracketBilin_flip (Γ : AddSubgroup ℂ) :
    (mkBilin (Γ := Γ) lieBracketOnBasis).flip = -mkBilin lieBracketOnBasis := by
  refine bilin_ext ?_ ?_ ?_ ?_ <;> intro α i β j
  · simp only [LinearMap.flip_apply, LinearMap.neg_apply, mkBilin_virGen_virGen, lieBracketOnBasis,
      add_comm β α, add_comm j i, ← neg_smul]
    congr 1
    ring
  · simp [lieBracketOnBasis, add_comm β α, add_comm j i]
  · simp [lieBracketOnBasis, add_comm β α, add_comm j i]
  · simp [lieBracketOnBasis]

private theorem lieBracketBilin_self {Γ : AddSubgroup ℂ} (x : GenLoopHeisenbergVirasoro Γ) :
    mkBilin lieBracketOnBasis x x = 0 := by
  have hskew : mkBilin lieBracketOnBasis x x = -mkBilin lieBracketOnBasis x x := by
    simpa using LinearMap.congr_fun (LinearMap.congr_fun (lieBracketBilin_flip Γ) x) x
  have htwo : (2 : ℂ) • mkBilin lieBracketOnBasis x x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hskew
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

private theorem lieBracketBilin_jacobi_basis {Γ : AddSubgroup ℂ} (r s t : BasisTag Γ) :
    mkBilin lieBracketOnBasis (basisGen r)
        (mkBilin lieBracketOnBasis (basisGen s) (basisGen t)) +
      mkBilin lieBracketOnBasis (basisGen s)
        (mkBilin lieBracketOnBasis (basisGen t) (basisGen r)) +
      mkBilin lieBracketOnBasis (basisGen t)
        (mkBilin lieBracketOnBasis (basisGen r) (basisGen s)) = 0 := by
  have hcommΓ : ∀ α β γ : Γ, β + (γ + α) = α + (β + γ) ∧ γ + (α + β) = α + (β + γ) :=
    fun _ _ _ ↦ ⟨by abel, by abel⟩
  have hcommZ : ∀ i j k : ℤ, j + (k + i) = i + (j + k) ∧ k + (i + j) = i + (j + k) :=
    fun _ _ _ ↦ ⟨by omega, by omega⟩
  cases r with
  | vir α i =>
    cases s with
    | vir β j =>
      cases t with
      | vir γ k =>
        simp only [basisGen_vir, mkBilin_virGen_virGen, lieBracketOnBasis, map_smul,
          AddSubgroup.coe_add, (hcommΓ α β γ).1, (hcommΓ α β γ).2, (hcommZ i j k).1,
          (hcommZ i j k).2]
        module
      | heis γ k =>
        simp only [basisGen_vir, basisGen_heis, mkBilin_virGen_virGen, mkBilin_virGen_heisGen,
          mkBilin_heisGen_virGen, lieBracketOnBasis, map_smul, AddSubgroup.coe_add,
          (hcommΓ α β γ).1, (hcommΓ α β γ).2, (hcommZ i j k).1, (hcommZ i j k).2]
        module
    | heis β j =>
      cases t with
      | vir γ k =>
        simp only [basisGen_vir, basisGen_heis, mkBilin_virGen_virGen, mkBilin_virGen_heisGen,
          mkBilin_heisGen_virGen, lieBracketOnBasis, map_smul, AddSubgroup.coe_add,
          (hcommΓ α β γ).1, (hcommΓ α β γ).2, (hcommZ i j k).1, (hcommZ i j k).2]
        module
      | heis γ k => simp [lieBracketOnBasis]
  | heis α i =>
    cases s with
    | vir β j =>
      cases t with
      | vir γ k =>
        simp only [basisGen_vir, basisGen_heis, mkBilin_virGen_virGen, mkBilin_virGen_heisGen,
          mkBilin_heisGen_virGen, lieBracketOnBasis, map_smul, AddSubgroup.coe_add,
          (hcommΓ α β γ).1, (hcommΓ α β γ).2, (hcommZ i j k).1, (hcommZ i j k).2]
        module
      | heis γ k => simp [lieBracketOnBasis]
    | heis β j => cases t <;> simp [lieBracketOnBasis]

private theorem lieBracketBilin_jacobi {Γ : AddSubgroup ℂ}
    (x y z : GenLoopHeisenbergVirasoro Γ) :
    mkBilin lieBracketOnBasis x (mkBilin lieBracketOnBasis y z) +
      mkBilin lieBracketOnBasis y (mkBilin lieBracketOnBasis z x) +
      mkBilin lieBracketOnBasis z (mkBilin lieBracketOnBasis x y) = 0 := by
  let B := mkBilin (Γ := Γ) lieBracketOnBasis
  have hstep1 : ∀ (r s : BasisTag Γ) (z : GenLoopHeisenbergVirasoro Γ),
      B (basisGen r) (B (basisGen s) z) +
        B (basisGen s) (B z (basisGen r)) +
        B z (B (basisGen r) (basisGen s)) = 0 := by
    intro r s
    let f : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
      (B (basisGen r)).comp (B (basisGen s)) +
        (B (basisGen s)).comp (B.flip (basisGen r)) +
        B.flip (B (basisGen r) (basisGen s))
    have hf : f = 0 := linearMap_ext_basisGen fun t ↦ lieBracketBilin_jacobi_basis r s t
    intro z
    exact LinearMap.congr_fun hf z
  have hstep2 : ∀ (r : BasisTag Γ) (y z : GenLoopHeisenbergVirasoro Γ),
      B (basisGen r) (B y z) + B y (B z (basisGen r)) + B z (B (basisGen r) y) = 0 := by
    intro r y z
    let g : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
      (B (basisGen r)).comp (B.flip z) +
        B.flip (B z (basisGen r)) +
        (B z).comp (B (basisGen r))
    have hg : g = 0 := linearMap_ext_basisGen fun s ↦ hstep1 r s z
    exact LinearMap.congr_fun hg y
  let h : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
    B.flip (B y z) + (B y).comp (B z) + (B z).comp (B.flip y)
  have hh : h = 0 := linearMap_ext_basisGen fun r ↦ hstep2 r y z
  exact LinearMap.congr_fun hh x

/-- Lie ring structure on `GenLoopHeisenbergVirasoro Γ` defined by the generalized loop
Heisenberg-Virasoro brackets. -/
instance instLieRing (Γ : AddSubgroup ℂ) : LieRing (GenLoopHeisenbergVirasoro Γ) where
  bracket x y := mkBilin lieBracketOnBasis x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  lie_self x := by exact lieBracketBilin_self x
  leibniz_lie x y z := by
    exact LinearMap.bracket_leibniz_of_jacobi lieBracketBilin_self lieBracketBilin_jacobi x y z

/-- Lie algebra structure over $\mathbb{C}$ on `GenLoopHeisenbergVirasoro Γ`. -/
instance instLieAlgebra (Γ : AddSubgroup ℂ) : LieAlgebra ℂ (GenLoopHeisenbergVirasoro Γ) where
  lie_smul c x y := by
    change mkBilin lieBracketOnBasis x (c • y) = c • mkBilin lieBracketOnBasis x y
    simp

@[simp, grind =]
theorem lie_virGen_virGen {Γ : AddSubgroup ℂ} (α β : Γ) (i j : ℤ) :
    ⁅virGen α i, virGen β j⁆ = ((α : ℂ) - (β : ℂ)) • virGen (α + β) (i + j) := by
  change mkBilin lieBracketOnBasis (virGen α i) (virGen β j) = _
  simp [lieBracketOnBasis]

@[simp, grind =]
theorem lie_virGen_heisGen {Γ : AddSubgroup ℂ} (α β : Γ) (i j : ℤ) :
    ⁅virGen α i, heisGen β j⁆ = (-(β : ℂ)) • heisGen (α + β) (i + j) := by
  change mkBilin lieBracketOnBasis (virGen α i) (heisGen β j) = _
  simp [lieBracketOnBasis]

@[simp, grind =]
theorem lie_heisGen_virGen {Γ : AddSubgroup ℂ} (α β : Γ) (i j : ℤ) :
    ⁅heisGen α i, virGen β j⁆ = (α : ℂ) • heisGen (α + β) (i + j) := by
  change mkBilin lieBracketOnBasis (heisGen α i) (virGen β j) = _
  simp [lieBracketOnBasis]

@[simp, grind =]
theorem lie_heisGen_heisGen {Γ : AddSubgroup ℂ} (α β : Γ) (i j : ℤ) :
    ⁅heisGen α i, heisGen β j⁆ = 0 := by
  change mkBilin lieBracketOnBasis (heisGen α i) (heisGen β j) = _
  simp [lieBracketOnBasis]

end LieStructure

/-! ### 5. Subalgebras, `Γ`-Grading, and Degree-`γ` Derivations -/

noncomputable section SubalgebrasAndGrading

private theorem eq_finsuppSum_basisGen {Γ : AddSubgroup ℂ} (x : GenLoopHeisenbergVirasoro Γ) :
    (x.coeffs.sum fun t c ↦ c • basisGen t) = x := by
  have h := (canonicalBasis Γ).linearCombination_repr x
  rw [canonicalBasis_repr_eq_coeffs, Finsupp.linearCombination_apply] at h
  simpa [canonicalBasis_eq_basisGen] using h

private theorem lie_mem_span_of_generators {Γ : AddSubgroup ℂ}
    (S : Set (GenLoopHeisenbergVirasoro Γ)) {x y : GenLoopHeisenbergVirasoro Γ}
    (hx : x ∈ Submodule.span ℂ S) (hy : y ∈ Submodule.span ℂ S)
    (hS : ∀ u ∈ S, ∀ v ∈ S, ⁅u, v⁆ ∈ Submodule.span ℂ S) :
    ⁅x, y⁆ ∈ Submodule.span ℂ S := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv => exact hS u hu v hv
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

/-- The centerless generalized loop Virasoro subalgebra
$\mathcal{LV} = \mathrm{span}_{\mathbb{C}}\{L_{\alpha,i} \mid \alpha \in \Gamma, i \in \mathbb{Z}\}$
inside $\mathcal{L}(\Gamma)$. -/
def loopVirasoroSubalgebra (Γ : AddSubgroup ℂ) :
    LieSubalgebra ℂ (GenLoopHeisenbergVirasoro Γ) where
  toSubmodule := Submodule.span ℂ (Set.range fun p : Γ × ℤ ↦ virGen p.1 p.2)
  lie_mem' hx hy := by
    apply lie_mem_span_of_generators _ hx hy
    rintro _ ⟨⟨α, i⟩, rfl⟩ _ ⟨⟨β, j⟩, rfl⟩
    rw [lie_virGen_virGen]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (α + β, i + j)))

@[simp]
theorem virGen_mem_loopVirasoroSubalgebra {Γ : AddSubgroup ℂ} (α : Γ) (i : ℤ) :
    virGen α i ∈ loopVirasoroSubalgebra Γ :=
  Submodule.subset_span (Set.mem_range_self (α, i))

/-- An element belongs to `loopVirasoroSubalgebra Γ` if and only if all of its Heisenberg
coordinates vanish. -/
theorem mem_loopVirasoroSubalgebra_iff {Γ : AddSubgroup ℂ} {x : GenLoopHeisenbergVirasoro Γ} :
    x ∈ loopVirasoroSubalgebra Γ ↔ ∀ (β : Γ) (j : ℤ), heisCoord β j x = 0 := by
  constructor
  · intro hx β j
    change x ∈ Submodule.span ℂ (Set.range fun p : Γ × ℤ ↦ virGen p.1 p.2) at hx
    induction hx using Submodule.span_induction with
    | mem u hu => rcases hu with ⟨⟨α, i⟩, rfl⟩; simp
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul c _ _ ih => simp [ih]
  · intro hheis
    change x ∈ (loopVirasoroSubalgebra Γ).toSubmodule
    rw [← eq_finsuppSum_basisGen x, Finsupp.sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    cases t with
    | vir α i => exact Submodule.smul_mem _ _ (virGen_mem_loopVirasoroSubalgebra α i)
    | heis β j =>
      have hc : x.coeffs (BasisTag.heis β j) = 0 := hheis β j
      simp [hc]

/-- Span characterization of `loopVirasoroSubalgebra Γ`. -/
theorem loopVirasoroSubalgebra_toSubmodule (Γ : AddSubgroup ℂ) :
    (loopVirasoroSubalgebra Γ).toSubmodule =
      Submodule.span ℂ (Set.range fun p : Γ × ℤ ↦ virGen p.1 p.2) := rfl

/-- The generalized Witt subalgebra
$\mathrm{span}_{\mathbb{C}}\{L_{\alpha,0} \mid \alpha \in \Gamma\}$ inside $\mathcal{L}(\Gamma)$. -/
def genWittSubalgebra (Γ : AddSubgroup ℂ) :
    LieSubalgebra ℂ (GenLoopHeisenbergVirasoro Γ) where
  toSubmodule := Submodule.span ℂ (Set.range fun α : Γ ↦ virGen α 0)
  lie_mem' hx hy := by
    apply lie_mem_span_of_generators _ hx hy
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
    rw [lie_virGen_virGen, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (α + β)))

@[simp]
theorem virGen_zero_mem_genWittSubalgebra {Γ : AddSubgroup ℂ} (α : Γ) :
    virGen α 0 ∈ genWittSubalgebra Γ :=
  Submodule.subset_span (Set.mem_range_self α)

/-- Coordinate characterization of membership in `genWittSubalgebra Γ`. -/
theorem mem_genWittSubalgebra_iff {Γ : AddSubgroup ℂ} {x : GenLoopHeisenbergVirasoro Γ} :
    x ∈ genWittSubalgebra Γ ↔
      (∀ (α : Γ) (i : ℤ), i ≠ 0 → virCoord α i x = 0) ∧
        ∀ (β : Γ) (j : ℤ), heisCoord β j x = 0 := by
  constructor
  · intro hx
    change x ∈ Submodule.span ℂ (Set.range fun α : Γ ↦ virGen α 0) at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨α₀, rfl⟩
      exact ⟨fun α i hi ↦ virCoord_virGen_of_ne (Or.inr hi), fun β j ↦ by simp⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      exact ⟨fun α i hi ↦ by simp [ih₁.1 α i hi, ih₂.1 α i hi],
        fun β j ↦ by simp [ih₁.2 β j, ih₂.2 β j]⟩
    | smul c _ _ ih =>
      exact ⟨fun α i hi ↦ by simp [ih.1 α i hi], fun β j ↦ by simp [ih.2 β j]⟩
  · rintro ⟨hvir, hheis⟩
    change x ∈ (genWittSubalgebra Γ).toSubmodule
    rw [← eq_finsuppSum_basisGen x, Finsupp.sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    cases t with
    | vir α i =>
      rcases eq_or_ne i 0 with rfl | hi
      · exact Submodule.smul_mem _ _ (virGen_zero_mem_genWittSubalgebra α)
      · have hc : x.coeffs (BasisTag.vir α i) = 0 := hvir α i hi
        simp [hc]
    | heis β j =>
      have hc : x.coeffs (BasisTag.heis β j) = 0 := hheis β j
      simp [hc]

/-- Span characterization of `genWittSubalgebra Γ`. -/
theorem genWittSubalgebra_toSubmodule (Γ : AddSubgroup ℂ) :
    (genWittSubalgebra Γ).toSubmodule = Submodule.span ℂ (Set.range fun α : Γ ↦ virGen α 0) :=
  rfl

/-- The classical Witt subalgebra
$\mathcal{W} = \mathrm{span}_{\mathbb{C}}\{L_{n,0} \mid n \in \mathbb{Z}\}$ inside
$\mathcal{L}(\Gamma)$ when $1 \in \Gamma$. -/
def wittSubalgebra (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) :
    LieSubalgebra ℂ (GenLoopHeisenbergVirasoro Γ) where
  toSubmodule := Submodule.span ℂ (Set.range fun n : ℤ ↦ virGen (intMem h1 n) 0)
  lie_mem' hx hy := by
    apply lie_mem_span_of_generators _ hx hy
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [lie_virGen_virGen, add_zero, ← intMem_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (m + n)))

@[simp]
theorem virGen_intMem_zero_mem_wittSubalgebra {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    virGen (intMem h1 n) 0 ∈ wittSubalgebra Γ h1 :=
  Submodule.subset_span (Set.mem_range_self n)

/-- Canonical basis element $L_{n,0}$ of the Witt subalgebra `wittSubalgebra Γ h1`. -/
def wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) : wittSubalgebra Γ h1 :=
  ⟨virGen (intMem h1 n) 0, virGen_intMem_zero_mem_wittSubalgebra h1 n⟩

/-- Definitional unfolding of `wittGen`. -/
theorem wittGen_def {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    wittGen h1 n = ⟨virGen (intMem h1 n) 0, virGen_intMem_zero_mem_wittSubalgebra h1 n⟩ := rfl

@[simp, grind =]
theorem coe_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    (wittGen h1 n : GenLoopHeisenbergVirasoro Γ) = virGen (intMem h1 n) 0 := rfl

@[simp, grind =]
theorem lie_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (m n : ℤ) :
    ⁅wittGen h1 m, wittGen h1 n⁆ = ((m : ℂ) - (n : ℂ)) • wittGen h1 (m + n) := by
  apply Subtype.ext
  simp

private theorem linearIndependent_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    LinearIndependent ℂ (wittGen h1) := by
  have hinj : Function.Injective (fun n : ℤ ↦ BasisTag.vir (intMem h1 n) 0) :=
    fun _ _ h ↦ intMem_injective h1 (BasisTag.vir.inj h).1
  have hli : LinearIndependent ℂ (fun n : ℤ ↦ virGen (intMem h1 n) 0) :=
    (canonicalBasis Γ).linearIndependent.comp (fun n : ℤ ↦ BasisTag.vir (intMem h1 n) 0) hinj
  exact LinearIndependent.of_comp (wittSubalgebra Γ h1).toSubmodule.subtype hli

private theorem top_le_span_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    (⊤ : Submodule ℂ (wittSubalgebra Γ h1)) ≤ Submodule.span ℂ (Set.range (wittGen h1)) := by
  rintro ⟨x, hx⟩ -
  change x ∈ Submodule.span ℂ (Set.range fun n : ℤ ↦ virGen (intMem h1 n) 0) at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨n, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self n)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ihu ihv => exact Submodule.add_mem _ ihu ihv
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

/-- Canonical $\mathbb{Z}$-indexed $\mathbb{C}$-basis $\{L_{n,0} \mid n \in \mathbb{Z}\}$ of
`wittSubalgebra Γ h1`. -/
def wittBasis (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) :
    Module.Basis ℤ ℂ (wittSubalgebra Γ h1) :=
  Module.Basis.mk (v := wittGen h1)
    (by exact linearIndependent_wittGen h1) (by exact top_le_span_wittGen h1)

@[simp, grind =]
theorem wittBasis_apply (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    wittBasis Γ h1 n = wittGen h1 n := by
  simp [wittBasis]

@[simp, grind =]
theorem wittBasis_repr_wittGen (Γ : AddSubgroup ℂ) (h1 : (1 : ℂ) ∈ Γ) (n : ℤ) :
    (wittBasis Γ h1).repr (wittGen h1 n) = Finsupp.single n 1 := by
  rw [← wittBasis_apply, Module.Basis.repr_self]

/-- Weight space $\mathcal{L}(\Gamma)_\mu =
\{x \in \mathcal{L}(\Gamma) \mid [L_{0,0}, x] = -\mu x\}$ associated to a grading element
$\mu \in \Gamma$. -/
def weightSpace (Γ : AddSubgroup ℂ) (μ : Γ) :
    Submodule ℂ (GenLoopHeisenbergVirasoro Γ) where
  carrier := {x | ⁅virGen (0 : Γ) 0, x⁆ = -(μ : ℂ) • x}
  add_mem' {x y} hx hy := by
    change ⁅virGen (0 : Γ) 0, x + y⁆ = -(μ : ℂ) • (x + y)
    rw [lie_add, hx, hy, smul_add]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ⁅virGen (0 : Γ) 0, c • x⁆ = -(μ : ℂ) • (c • x)
    rw [lie_smul, hx, smul_comm]

@[simp, grind =]
theorem mem_weightSpace_iff {Γ : AddSubgroup ℂ} {μ : Γ} {x : GenLoopHeisenbergVirasoro Γ} :
    x ∈ weightSpace Γ μ ↔ ⁅virGen (0 : Γ) 0, x⁆ = -(μ : ℂ) • x := Iff.rfl

/-- Every Virasoro generator $L_{\mu,j}$ belongs to the weight space $\mathcal{L}(\Gamma)_\mu$. -/
theorem virGen_mem_weightSpace {Γ : AddSubgroup ℂ} (μ : Γ) (j : ℤ) :
    virGen μ j ∈ weightSpace Γ μ := by
  simp [mem_weightSpace_iff]

/-- Every Heisenberg generator $H_{\mu,j}$ belongs to the weight space $\mathcal{L}(\Gamma)_\mu$. -/
theorem heisGen_mem_weightSpace {Γ : AddSubgroup ℂ} (μ : Γ) (j : ℤ) :
    heisGen μ j ∈ weightSpace Γ μ := by
  simp [mem_weightSpace_iff]

private theorem virCoord_lie_virGen_zero {Γ : AddSubgroup ℂ} (α : Γ) (i : ℤ)
    (x : GenLoopHeisenbergVirasoro Γ) :
    virCoord α i ⁅virGen (0 : Γ) 0, x⁆ = -(α : ℂ) * virCoord α i x := by
  let ad0 : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
    LieAlgebra.ad ℂ (GenLoopHeisenbergVirasoro Γ) (virGen (0 : Γ) 0)
  let lhs : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ := (virCoord α i).comp ad0
  let rhs : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ := (-(α : ℂ)) • virCoord α i
  have hEq : lhs = rhs := by
    refine linearMap_ext (fun α' i' ↦ ?_) (fun β' j' ↦ ?_)
    · simp only [lhs, rhs, ad0, LinearMap.comp_apply, LieAlgebra.ad_apply, lie_virGen_virGen,
        ZeroMemClass.coe_zero, zero_sub, zero_add, map_smul, smul_eq_mul, LinearMap.smul_apply,
        virCoord_virGen]
      split_ifs with h
      · rw [h.1]
      · ring
    · simp [lhs, rhs, ad0]
  exact LinearMap.congr_fun hEq x

private theorem heisCoord_lie_virGen_zero {Γ : AddSubgroup ℂ} (β : Γ) (j : ℤ)
    (x : GenLoopHeisenbergVirasoro Γ) :
    heisCoord β j ⁅virGen (0 : Γ) 0, x⁆ = -(β : ℂ) * heisCoord β j x := by
  let ad0 : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] GenLoopHeisenbergVirasoro Γ :=
    LieAlgebra.ad ℂ (GenLoopHeisenbergVirasoro Γ) (virGen (0 : Γ) 0)
  let lhs : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ := (heisCoord β j).comp ad0
  let rhs : GenLoopHeisenbergVirasoro Γ →ₗ[ℂ] ℂ := (-(β : ℂ)) • heisCoord β j
  have hEq : lhs = rhs := by
    refine linearMap_ext (fun α' i' ↦ ?_) (fun β' j' ↦ ?_)
    · simp [lhs, rhs, ad0]
    · simp only [lhs, rhs, ad0, LinearMap.comp_apply, LieAlgebra.ad_apply, lie_virGen_heisGen,
        zero_add, map_smul, smul_eq_mul, LinearMap.smul_apply, heisCoord_heisGen]
      split_ifs with h
      · rw [h.1]
      · ring
  exact LinearMap.congr_fun hEq x

/-- Coordinate characterization of the weight space $\mathcal{L}(\Gamma)_\mu$. -/
theorem mem_weightSpace_iff_coords {Γ : AddSubgroup ℂ} {μ : Γ}
    {x : GenLoopHeisenbergVirasoro Γ} :
    x ∈ weightSpace Γ μ ↔
      (∀ (α : Γ) (i : ℤ), α ≠ μ → virCoord α i x = 0) ∧
        ∀ (β : Γ) (j : ℤ), β ≠ μ → heisCoord β j x = 0 := by
  constructor
  · intro hx
    rw [mem_weightSpace_iff] at hx
    refine ⟨fun α i hα ↦ ?_, fun β j hβ ↦ ?_⟩
    · have hc : -(α : ℂ) * virCoord α i x = -(μ : ℂ) * virCoord α i x := by
        simpa [virCoord_lie_virGen_zero] using congr_arg (virCoord α i) hx
      have hsub : ((μ : ℂ) - (α : ℂ)) * virCoord α i x = 0 := by
        calc
          ((μ : ℂ) - (α : ℂ)) * virCoord α i x =
              (-(α : ℂ) * virCoord α i x) - (-(μ : ℂ) * virCoord α i x) := by ring
          _ = 0 := by rw [hc, sub_self]
      have hne : (μ : ℂ) - (α : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun hEq ↦ hα (Subtype.ext hEq.symm)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    · have hc : -(β : ℂ) * heisCoord β j x = -(μ : ℂ) * heisCoord β j x := by
        simpa [heisCoord_lie_virGen_zero] using congr_arg (heisCoord β j) hx
      have hsub : ((μ : ℂ) - (β : ℂ)) * heisCoord β j x = 0 := by
        calc
          ((μ : ℂ) - (β : ℂ)) * heisCoord β j x =
              (-(β : ℂ) * heisCoord β j x) - (-(μ : ℂ) * heisCoord β j x) := by ring
          _ = 0 := by rw [hc, sub_self]
      have hne : (μ : ℂ) - (β : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun hEq ↦ hβ (Subtype.ext hEq.symm)
      exact (mul_eq_zero.mp hsub).resolve_left hne
  · rintro ⟨hvir, hheis⟩
    rw [mem_weightSpace_iff]
    refine ext_coord (fun α i ↦ ?_) (fun β j ↦ ?_)
    · rw [virCoord_lie_virGen_zero, map_smul, smul_eq_mul]
      rcases eq_or_ne α μ with rfl | hα
      · ring
      · simp [hvir α i hα]
    · rw [heisCoord_lie_virGen_zero, map_smul, smul_eq_mul]
      rcases eq_or_ne β μ with rfl | hβ
      · ring
      · simp [hheis β j hβ]

/-- Explicit span formula
$\mathcal{L}(\Gamma)_\mu = \mathrm{span}_{\mathbb{C}}(\{L_{\mu,j} \mid j \in \mathbb{Z}\} \cup
\{H_{\mu,j} \mid j \in \mathbb{Z}\})$. -/
theorem weightSpace_eq_span (Γ : AddSubgroup ℂ) (μ : Γ) :
    weightSpace Γ μ =
      Submodule.span ℂ ({virGen μ j | j : ℤ} ∪ {heisGen μ j | j : ℤ}) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    obtain ⟨hvir, hheis⟩ := mem_weightSpace_iff_coords.mp hx
    rw [← eq_finsuppSum_basisGen x, Finsupp.sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    cases t with
    | vir α i =>
      rcases eq_or_ne α μ with rfl | hα
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · have hc : x.coeffs (BasisTag.vir α i) = 0 := hvir α i hα
        simp [hc]
    | heis β j =>
      rcases eq_or_ne β μ with rfl | hβ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      · have hc : x.coeffs (BasisTag.heis β j) = 0 := hheis β j hβ
        simp [hc]
  · rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact virGen_mem_weightSpace μ j
    · exact heisGen_mem_weightSpace μ j

/-- The Lie bracket respects the $\Gamma$-grading:
$[\mathcal{L}(\Gamma)_\alpha, \mathcal{L}(\Gamma)_\beta] \subseteq
\mathcal{L}(\Gamma)_{\alpha+\beta}$. -/
theorem lie_mem_weightSpace {Γ : AddSubgroup ℂ} {α β : Γ}
    {x y : GenLoopHeisenbergVirasoro Γ}
    (hx : x ∈ weightSpace Γ α) (hy : y ∈ weightSpace Γ β) :
    ⁅x, y⁆ ∈ weightSpace Γ (α + β) := by
  rw [mem_weightSpace_iff] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, AddSubgroup.coe_add]
  module

/-- Internal direct-sum decomposition
$\mathcal{L}(\Gamma) = \bigoplus_{\mu \in \Gamma} \mathcal{L}(\Gamma)_\mu$. -/
theorem weightSpace_isInternal (Γ : AddSubgroup ℂ) :
    DirectSum.IsInternal (weightSpace Γ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro μ
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxμ, hxsup⟩
    obtain ⟨hvirμ, hheisμ⟩ := mem_weightSpace_iff_coords.mp hxμ
    refine ext_coord (fun α i ↦ ?_) (fun β j ↦ ?_)
    · rcases eq_or_ne α μ with rfl | hα
      · have hker : ⨆ ν, ⨆ (_ : ν ≠ α), weightSpace Γ ν ≤ LinearMap.ker (virCoord α i) :=
          iSup_le fun ν ↦ iSup_le fun hν y hy ↦
            (mem_weightSpace_iff_coords.mp hy).1 α i hν.symm
        simpa using hker hxsup
      · simpa using hvirμ α i hα
    · rcases eq_or_ne β μ with rfl | hβ
      · have hker : ⨆ ν, ⨆ (_ : ν ≠ β), weightSpace Γ ν ≤ LinearMap.ker (heisCoord β j) :=
          iSup_le fun ν ↦ iSup_le fun hν y hy ↦
            (mem_weightSpace_iff_coords.mp hy).2 β j hν.symm
        simpa using hker hxsup
      · simpa using hheisμ β j hβ
  · rw [eq_top_iff, ← (canonicalBasis Γ).span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rw [canonicalBasis_eq_basisGen]
    cases t with
    | vir μ j => exact Submodule.mem_iSup_of_mem μ (virGen_mem_weightSpace μ j)
    | heis μ j => exact Submodule.mem_iSup_of_mem μ (heisGen_mem_weightSpace μ j)

/-- The $\mathbb{C}$-submodule $(\mathrm{Der}\,\mathcal{L}(\Gamma))_\gamma$ of Lie derivations of
degree $\gamma \in \Gamma$, satisfying $D(\mathcal{L}(\Gamma)_\alpha) \subseteq
\mathcal{L}(\Gamma)_{\alpha+\gamma}$ for all $\alpha \in \Gamma$. -/
def derivationOfDegree (Γ : AddSubgroup ℂ) (γ : Γ) :
    Submodule ℂ
      (LieDerivation ℂ (GenLoopHeisenbergVirasoro Γ) (GenLoopHeisenbergVirasoro Γ)) where
  carrier := {D | ∀ α : Γ, ∀ x ∈ weightSpace Γ α, D x ∈ weightSpace Γ (α + γ)}
  add_mem' {D₁ D₂} h₁ h₂ α x hx := by exact Submodule.add_mem _ (h₁ α x hx) (h₂ α x hx)
  zero_mem' _ _ _ := by exact Submodule.zero_mem _
  smul_mem' c {D} hD α x hx := by exact Submodule.smul_mem _ c (hD α x hx)

@[simp, grind =]
theorem mem_derivationOfDegree_iff {Γ : AddSubgroup ℂ} {γ : Γ}
    {D : LieDerivation ℂ (GenLoopHeisenbergVirasoro Γ) (GenLoopHeisenbergVirasoro Γ)} :
    D ∈ derivationOfDegree Γ γ ↔
      ∀ α : Γ, ∀ x ∈ weightSpace Γ α, D x ∈ weightSpace Γ (α + γ) := Iff.rfl

/-- Every inner derivation $\mathrm{ad}(z)$ associated to a homogeneous element
$z \in \mathcal{L}(\Gamma)_\gamma$ is a derivation of degree $\gamma$. -/
theorem ad_mem_derivationOfDegree_of_mem_weightSpace {Γ : AddSubgroup ℂ} {γ : Γ}
    {z : GenLoopHeisenbergVirasoro Γ} (hz : z ∈ weightSpace Γ γ) :
    LieDerivation.ad ℂ (GenLoopHeisenbergVirasoro Γ) z ∈ derivationOfDegree Γ γ := by
  intro α x hx
  rw [add_comm α γ]
  simpa using lie_mem_weightSpace hz hx

/-- The inner derivation $\mathrm{ad}(L_{\gamma,j})$ has degree $\gamma$. -/
theorem ad_virGen_mem_derivationOfDegree (Γ : AddSubgroup ℂ) (γ : Γ) (j : ℤ) :
    LieDerivation.ad ℂ (GenLoopHeisenbergVirasoro Γ) (virGen γ j) ∈ derivationOfDegree Γ γ :=
  ad_mem_derivationOfDegree_of_mem_weightSpace (virGen_mem_weightSpace γ j)

/-- The inner derivation $\mathrm{ad}(H_{\gamma,j})$ has degree $\gamma$. -/
theorem ad_heisGen_mem_derivationOfDegree (Γ : AddSubgroup ℂ) (γ : Γ) (j : ℤ) :
    LieDerivation.ad ℂ (GenLoopHeisenbergVirasoro Γ) (heisGen γ j) ∈ derivationOfDegree Γ γ :=
  ad_mem_derivationOfDegree_of_mem_weightSpace (heisGen_mem_weightSpace γ j)

/-- Homogeneous derivations are closed under the commutator bracket of derivations:
$[(\mathrm{Der}\,\mathcal{L}(\Gamma))_{\gamma_1},
(\mathrm{Der}\,\mathcal{L}(\Gamma))_{\gamma_2}] \subseteq
(\mathrm{Der}\,\mathcal{L}(\Gamma))_{\gamma_1+\gamma_2}$. -/
theorem lie_mem_derivationOfDegree {Γ : AddSubgroup ℂ} {γ₁ γ₂ : Γ}
    {D₁ D₂ : LieDerivation ℂ (GenLoopHeisenbergVirasoro Γ) (GenLoopHeisenbergVirasoro Γ)}
    (h₁ : D₁ ∈ derivationOfDegree Γ γ₁) (h₂ : D₂ ∈ derivationOfDegree Γ γ₂) :
    ⁅D₁, D₂⁆ ∈ derivationOfDegree Γ (γ₁ + γ₂) := by
  intro α x hx
  have h₁₂ : D₁ (D₂ x) ∈ weightSpace Γ (α + (γ₁ + γ₂)) := by
    have hmem := h₁ (α + γ₂) (D₂ x) (h₂ α x hx)
    rwa [show α + γ₂ + γ₁ = α + (γ₁ + γ₂) by abel] at hmem
  have h₂₁ : D₂ (D₁ x) ∈ weightSpace Γ (α + (γ₁ + γ₂)) := by
    have hmem := h₂ (α + γ₁) (D₁ x) (h₁ α x hx)
    rwa [add_assoc] at hmem
  simpa [LieDerivation.commutator_apply] using Submodule.sub_mem _ h₁₂ h₂₁

end SubalgebrasAndGrading

/-! ### 6. Compatible Left-Symmetric Algebra Structures -/

section CompatibleLeftSymmetric

/-- A $\mathbb{C}$-bilinear multiplication `mul` on a Lie algebra $L$ over $\mathbb{C}$ is a
*compatible left-symmetric algebra structure* on $L$ if `mul` is left-symmetric
(`(x y) z - x (y z) = (y x) z - y (x z)`) and its commutator `x y - y x` coincides with the Lie
bracket `⁅x, y⁆` of $L$. -/
def IsCompatibleLeftSymmetric {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (mul : L →ₗ[ℂ] L →ₗ[ℂ] L) : Prop :=
  LinearMap.IsLeftSymmetric mul ∧ LinearMap.commBracket mul = LieAlgebra.lieBracket ℂ L

/-- Definitional unfolding of `IsCompatibleLeftSymmetric`. -/
theorem isCompatibleLeftSymmetric_def {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (mul : L →ₗ[ℂ] L →ₗ[ℂ] L) :
    IsCompatibleLeftSymmetric mul =
      (LinearMap.IsLeftSymmetric mul ∧ LinearMap.commBracket mul = LieAlgebra.lieBracket ℂ L) :=
  rfl

@[simp, grind =]
theorem isCompatibleLeftSymmetric_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} :
    IsCompatibleLeftSymmetric mul ↔
      LinearMap.IsLeftSymmetric mul ∧ ∀ x y : L, mul x y - mul y x = ⁅x, y⁆ := by
  refine ⟨fun ⟨hls, hcomm⟩ ↦ ⟨hls, fun x y ↦ ?_⟩, fun ⟨hls, hcomm⟩ ↦ ⟨hls, ?_⟩⟩
  · exact LinearMap.congr_fun (LinearMap.congr_fun hcomm x) y
  · ext x y
    exact hcomm x y

/-- Projection of `IsCompatibleLeftSymmetric` to `LinearMap.IsLeftSymmetric`. -/
theorem IsCompatibleLeftSymmetric.isLeftSymmetric {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (h : IsCompatibleLeftSymmetric mul) :
    LinearMap.IsLeftSymmetric mul := h.1

/-- Commutator-bracket equality `LinearMap.commBracket mul = LieAlgebra.lieBracket ℂ L`. -/
theorem IsCompatibleLeftSymmetric.commBracket_eq_lieBracket {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (h : IsCompatibleLeftSymmetric mul) :
    LinearMap.commBracket mul = LieAlgebra.lieBracket ℂ L := h.2

/-- Pointwise commutator compatibility `mul x y - mul y x = ⁅x, y⁆`. -/
theorem IsCompatibleLeftSymmetric.sub_swap_eq_lie {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (h : IsCompatibleLeftSymmetric mul) (x y : L) :
    mul x y - mul y x = ⁅x, y⁆ :=
  (isCompatibleLeftSymmetric_iff.mp h).2 x y

/-- Pointwise left-symmetry `(x · y) · z - x · (y · z) = (y · x) · z - y · (x · z)`. -/
theorem IsCompatibleLeftSymmetric.assoc_symm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (h : IsCompatibleLeftSymmetric mul) (x y z : L) :
    mul (mul x y) z - mul x (mul y z) = mul (mul y x) z - mul y (mul x z) :=
  h.1 x y z

end CompatibleLeftSymmetric

end Papers.arxiv_2511_10970
