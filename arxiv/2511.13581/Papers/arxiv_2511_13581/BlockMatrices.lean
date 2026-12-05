module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Block Matrix Operators and Bipartite Lattice Decompositions

Core index types, $4|\Gamma| \times 4|\Gamma|$ and $2|\Gamma| \times 2|\Gamma|$ block-matrix
constructions, Hubbard–Stratonovich channel matrices $D_j, E_j, F_j$, drift operators
$D_1 G, D_2 G, D_3 G, D G$, energy functional $W(G)$, effective potential $V(G)$, real
$2|\Gamma| \times 2|\Gamma|$ SDE increments, and bipartite on-sublattice and off-sublattice matrix
projections for the Fermi–Hubbard model.

## Main declarations

- `Spin`, `MajoranaIdx`, `SpinSite`: spin, $4|\Gamma|$ Majorana, and $2|\Gamma|$ spin-site indices.
- `diagExtract`, `unitDiag`, `block4`, `subBlock`: block-matrix extractors and constructors.
- `h0Matrix`, `DG`, `D1G`, `D2G`, `D3G`, `chanD`, `chanE`, `chanF`, `dBMatrix`: skew-symmetric
  $4|\Gamma| \times 4|\Gamma|$ matrices appearing in the Main Theorem and Section 5.
- `energyW`, `potentialV`, `mainSDEIncrement`: energy functional, Girsanov potential, and complex
  $4|\Gamma| \times 4|\Gamma|$ SDE increment.
- `realPack`, `realDh`, `realDRho`, `realDF`, `realStepRho`, `realStepFa`, `realStepFb`,
  `swapP`: real $2|\Gamma| \times 2|\Gamma|$ representation of Sections 3 and 4.
- `BipartitePartition`, `chiOn`, `chiOff`, `hadamard`, `onPart`, `offPart`, `IsOnMatrix`,
  `IsOffMatrix`: bipartite lattice partition and $\mathbb{Z}/2\mathbb{Z}$-graded matrix algebra.

## Source correspondence

- **Section 2.2–2.3** (`arXiv:2511.13581v1`, eqs. `eq:2.28`, `eq:2.29`, `eq:2.30`, `eq:2.31`,
  `eq:2.32`): `h0Matrix`, `DG`, `dBMatrix`, `energyW`, `mainSDEIncrement`.
- **Section 3** (`eq:3.5nn`, `eq:n3.4`, `eq:n3.5`, `eq:n3.6`, `eq:3.10n`): `realPack`, `realDh`,
  `realDRho`, `realDF`, `realStepRho`, `realStepFa`, `realStepFb`, `swapP`.
- **Section 4.1** (`eq:4.4n` and lines 1143–1178, 3254–3266): `BipartitePartition`, `chiOn`,
  `chiOff`, `hadamard`, `onPart`, `offPart`, `IsOnMatrix`, `IsOffMatrix`.
- **Section 5.2–5.3** (`eq:3.37`, `eq:3.50`, `eq:3.58`, `eq:3.63`): `D1G`, `D2G`, `D3G`,
  `chanD`, `chanE`, `chanF`, `potentialV`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13581

open Matrix

/-- Electronic spin index $\sigma \in \{\uparrow, \downarrow\}$. -/
inductive Spin : Type
  | up
  | down
  deriving DecidableEq, Repr

/-- Standard linear order on `Spin` with `Spin.up < Spin.down`. -/
def Spin.toBool : Spin → Bool
  | .up => false
  | .down => true

/-- Equivalence between `Spin` and `Fin 2` sending `up ↦ 0`, `down ↦ 1`. -/
def Spin.equivFin2 : Spin ≃ Fin 2 where
  toFun
    | .up => 0
    | .down => 1
  invFun i := if i = 0 then .up else .down
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of the two spin states `Spin.up` and `Spin.down`. -/
instance instFintypeSpin : Fintype Spin := Fintype.ofEquiv (Fin 2) Spin.equivFin2.symm

/-- Linear order on `Spin` induced by `Spin.up < Spin.down`. -/
instance instLinearOrderSpin : LinearOrder Spin :=
  LinearOrder.lift' Spin.equivFin2 Spin.equivFin2.injective

/-- Spin flip $\uparrow \leftrightarrow \downarrow$. -/
def Spin.flip : Spin → Spin
  | .up => .down
  | .down => .up

@[simp] theorem Spin.flip_up : Spin.up.flip = .down := rfl
@[simp] theorem Spin.flip_down : Spin.down.flip = .up := rfl
@[simp] theorem Spin.flip_flip (σ : Spin) : σ.flip.flip = σ := by cases σ <;> rfl

@[simp] theorem Spin.card : Fintype.card Spin = 2 := by
  simpa using Fintype.card_congr Spin.equivFin2

@[simp] theorem Spin.sum_eq {M : Type*} [AddCommMonoid M] (f : Spin → M) :
    ∑ σ : Spin, f σ = f .up + f .down := by
  have h := Fintype.sum_equiv Spin.equivFin2 f (fun i ↦ f (Spin.equivFin2.symm i))
    (fun s ↦ by simp)
  simpa [Fin.sum_univ_two, Spin.equivFin2] using h

/-- Spin-site index $(\sigma, j) \in \{\uparrow, \downarrow\} \times \Gamma$ for
$2|\Gamma| \times 2|\Gamma|$ matrices. -/
abbrev SpinSite (Γ : Type*) := Spin × Γ

/-- Majorana index $(f, \sigma, j) \in \{a, b\} \times \{\uparrow, \downarrow\} \times \Gamma$
ordered in four blocks $(a_\uparrow, a_\downarrow, b_\uparrow, b_\downarrow)$, where `0` denotes
Majorana $a$ and `1` denotes Majorana $b$. -/
abbrev MajoranaIdx (Γ : Type*) := Fin 2 × Spin × Γ

/-- Four-block index `Fin 4` corresponding to `(a_↑, a_↓, b_↑, b_↓)`. -/
def majoranaBlockEquiv : (Fin 2 × Spin) ≃ Fin 4 where
  toFun
    | (0, .up) => 0
    | (0, .down) => 1
    | (1, .up) => 2
    | (1, .down) => 3
  invFun
    | 0 => (0, .up)
    | 1 => (0, .down)
    | 2 => (1, .up)
    | 3 => (1, .down)
  left_inv p := by rcases p with ⟨f, s⟩; fin_cases f <;> cases s <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Equivalence identifying `MajoranaIdx Γ` with `Fin 4 × Γ`. -/
def majoranaIdxEquiv (Γ : Type*) : MajoranaIdx Γ ≃ Fin 4 × Γ where
  toFun p := (majoranaBlockEquiv (p.1, p.2.1), p.2.2)
  invFun q :=
    let fs := majoranaBlockEquiv.symm q.1
    (fs.1, fs.2, q.2)
  left_inv p := by
    rcases p with ⟨f, s, j⟩
    fin_cases f <;> cases s <;> rfl
  right_inv q := by
    rcases q with ⟨k, j⟩
    fin_cases k <;> rfl

section BasicMatrixOps

variable {Γ : Type*} {R : Type*}

/-- Diagonal extraction $\mathrm{diag}[A]_{ij} = A_{jj}\delta_{ij}$. -/
def diagExtract [DecidableEq Γ] [Zero R] (A : Matrix Γ Γ R) : Matrix Γ Γ R :=
  Matrix.diagonal fun j ↦ A j j

theorem diagExtract_def [DecidableEq Γ] [Zero R] (A : Matrix Γ Γ R) :
    diagExtract A = Matrix.diagonal fun j ↦ A j j := rfl

@[simp] theorem diagExtract_apply [DecidableEq Γ] [Zero R] (A : Matrix Γ Γ R) (i j : Γ) :
    diagExtract A i j = if i = j then A i i else 0 := by
  simp [diagExtract, Matrix.diagonal_apply]

@[simp] theorem diagExtract_transpose [DecidableEq Γ] [Zero R] (A : Matrix Γ Γ R) :
    (diagExtract A)ᵀ = diagExtract A := by
  ext i j
  by_cases h : i = j <;> simp [diagExtract_apply, h, eq_comm]

@[simp] theorem diagExtract_of_transpose [DecidableEq Γ] [Zero R] (A : Matrix Γ Γ R) :
    diagExtract Aᵀ = diagExtract A := by
  ext i j
  simp [diagExtract_apply]

/-- Single-site diagonal unit matrix $1_{j_0}$ with
$(1_{j_0})_{ij} = \delta_{ij}\delta_{j, j_0}$. -/
def unitDiag [DecidableEq Γ] [Zero R] [One R] (j₀ : Γ) : Matrix Γ Γ R :=
  Matrix.diagonal fun j ↦ if j = j₀ then 1 else 0

theorem unitDiag_def [DecidableEq Γ] [Zero R] [One R] (j₀ : Γ) :
    unitDiag (R := R) j₀ = Matrix.diagonal fun j ↦ if j = j₀ then 1 else 0 := rfl

@[simp] theorem unitDiag_apply [DecidableEq Γ] [Zero R] [One R] (j₀ i j : Γ) :
    unitDiag (R := R) j₀ i j = if i = j ∧ j = j₀ then 1 else 0 := by
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i = j₀ <;> simp [unitDiag, h2]
  · simp [unitDiag, h1]

/-- Extract the $(f_1, \sigma_1; f_2, \sigma_2)$ $\Gamma \times \Gamma$ sub-block of a
$4|\Gamma| \times 4|\Gamma|$ matrix. -/
def subBlock (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R)
    (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) : Matrix Γ Γ R :=
  Matrix.of fun i j ↦ G (f₁, σ₁, i) (f₂, σ₂, j)

theorem subBlock_def (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R)
    (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) :
    subBlock G f₁ σ₁ f₂ σ₂ = Matrix.of fun i j ↦ G (f₁, σ₁, i) (f₂, σ₂, j) := rfl

@[simp] theorem subBlock_apply (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R)
    (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin) (i j : Γ) :
    subBlock G f₁ σ₁ f₂ σ₂ i j = G (f₁, σ₁, i) (f₂, σ₂, j) := rfl

/-- Extract the $(f_1, f_2)$ $2|\Gamma| \times 2|\Gamma|$ Majorana flavor block of a
$4|\Gamma| \times 4|\Gamma|$ matrix. -/
def flavorBlock (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R)
    (f₁ f₂ : Fin 2) : Matrix (SpinSite Γ) (SpinSite Γ) R :=
  Matrix.of fun p q ↦ G (f₁, p.1, p.2) (f₂, q.1, q.2)

@[simp] theorem flavorBlock_apply (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R)
    (f₁ f₂ : Fin 2) (p q : SpinSite Γ) :
    flavorBlock G f₁ f₂ p q = G (f₁, p.1, p.2) (f₂, q.1, q.2) := rfl

/-- Extract the $(\sigma, \tau)$ $\Gamma \times \Gamma$ spin block of a
$2|\Gamma| \times 2|\Gamma|$ matrix. -/
def spinBlock (M : Matrix (SpinSite Γ) (SpinSite Γ) R) (σ τ : Spin) : Matrix Γ Γ R :=
  Matrix.of fun i j ↦ M (σ, i) (τ, j)

@[simp] theorem spinBlock_apply (M : Matrix (SpinSite Γ) (SpinSite Γ) R)
    (σ τ : Spin) (i j : Γ) :
    spinBlock M σ τ i j = M (σ, i) (τ, j) := rfl

/-- Assemble a $2|\Gamma| \times 2|\Gamma|$ matrix from four $\Gamma \times \Gamma$ spin blocks. -/
def ofSpinBlocks (Muu Mud Mdu Mdd : Matrix Γ Γ R) : Matrix (SpinSite Γ) (SpinSite Γ) R :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | .up, .up => Muu p.2 q.2
    | .up, .down => Mud p.2 q.2
    | .down, .up => Mdu p.2 q.2
    | .down, .down => Mdd p.2 q.2

@[simp] theorem ofSpinBlocks_up_up (Muu Mud Mdu Mdd : Matrix Γ Γ R) (i j : Γ) :
    ofSpinBlocks Muu Mud Mdu Mdd (.up, i) (.up, j) = Muu i j := rfl

@[simp] theorem ofSpinBlocks_up_down (Muu Mud Mdu Mdd : Matrix Γ Γ R) (i j : Γ) :
    ofSpinBlocks Muu Mud Mdu Mdd (.up, i) (.down, j) = Mud i j := rfl

@[simp] theorem ofSpinBlocks_down_up (Muu Mud Mdu Mdd : Matrix Γ Γ R) (i j : Γ) :
    ofSpinBlocks Muu Mud Mdu Mdd (.down, i) (.up, j) = Mdu i j := rfl

@[simp] theorem ofSpinBlocks_down_down (Muu Mud Mdu Mdd : Matrix Γ Γ R) (i j : Γ) :
    ofSpinBlocks Muu Mud Mdu Mdd (.down, i) (.down, j) = Mdd i j := rfl

/-- Assemble a $4|\Gamma| \times 4|\Gamma|$ matrix from four $2|\Gamma| \times 2|\Gamma|$
Majorana flavor blocks $(aa, ab; ba, bb)$. -/
def ofFlavorBlocks (Aaa Aab Aba Abb : Matrix (SpinSite Γ) (SpinSite Γ) R) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R :=
  Matrix.of fun p q ↦
    if p.1 = 0 then
      if q.1 = 0 then Aaa p.2 q.2 else Aab p.2 q.2
    else
      if q.1 = 0 then Aba p.2 q.2 else Abb p.2 q.2

@[simp] theorem ofFlavorBlocks_00 (Aaa Aab Aba Abb : Matrix (SpinSite Γ) (SpinSite Γ) R)
    (p q : SpinSite Γ) :
    ofFlavorBlocks Aaa Aab Aba Abb (0, p) (0, q) = Aaa p q := rfl

@[simp] theorem ofFlavorBlocks_01 (Aaa Aab Aba Abb : Matrix (SpinSite Γ) (SpinSite Γ) R)
    (p q : SpinSite Γ) :
    ofFlavorBlocks Aaa Aab Aba Abb (0, p) (1, q) = Aab p q := rfl

@[simp] theorem ofFlavorBlocks_10 (Aaa Aab Aba Abb : Matrix (SpinSite Γ) (SpinSite Γ) R)
    (p q : SpinSite Γ) :
    ofFlavorBlocks Aaa Aab Aba Abb (1, p) (0, q) = Aba p q := rfl

@[simp] theorem ofFlavorBlocks_11 (Aaa Aab Aba Abb : Matrix (SpinSite Γ) (SpinSite Γ) R)
    (p q : SpinSite Γ) :
    ofFlavorBlocks Aaa Aab Aba Abb (1, p) (1, q) = Abb p q := rfl

/-- Assemble a $4|\Gamma| \times 4|\Gamma|$ matrix from a $4 \times 4$ array of
$\Gamma \times \Gamma$ blocks indexed by `(a_↑, a_↓, b_↑, b_↓)`. -/
def block4 (B : Fin 4 → Fin 4 → Matrix Γ Γ R) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) R :=
  Matrix.of fun p q ↦
    B (majoranaBlockEquiv (p.1, p.2.1)) (majoranaBlockEquiv (q.1, q.2.1)) p.2.2 q.2.2

@[simp] theorem block4_apply (B : Fin 4 → Fin 4 → Matrix Γ Γ R) (p q : MajoranaIdx Γ) :
    block4 B p q =
      B (majoranaBlockEquiv (p.1, p.2.1)) (majoranaBlockEquiv (q.1, q.2.1)) p.2.2 q.2.2 :=
  rfl

end BasicMatrixOps

section HubbardMatrices

variable {Γ : Type*} [DecidableEq Γ]

/-- The $2|\Gamma| \times 2|\Gamma|$ quadratic kinetic/symmetry-breaking block over $\mathbb{R}$,
with blocks $(\varepsilon - \mu I, (s - r)I; (s + r)I, \varepsilon - \mu I)$. -/
def h0UpperReal (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  ofSpinBlocks (ε - μ • (1 : Matrix Γ Γ ℝ)) ((s - r) • (1 : Matrix Γ Γ ℝ))
    ((s + r) • (1 : Matrix Γ Γ ℝ)) (ε - μ • (1 : Matrix Γ Γ ℝ))

/-- Skew-symmetric $4|\Gamma| \times 4|\Gamma|$ kinetic and symmetry-breaking matrix $h_0$ valued
in $\mathbb{C}$. -/
noncomputable def h0Matrix (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let A := (h0UpperReal ε μ r s).map (algebraMap ℝ ℂ)
  ofFlavorBlocks 0 A (-Aᵀ) 0

theorem h0Matrix_transpose (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    (h0Matrix ε μ r s)ᵀ = -h0Matrix ε μ r s := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> simp [h0Matrix, ofFlavorBlocks]

/-- Universal HS-parameter-independent Girsanov drift matrix $DG$ for a
$4|\Gamma| \times 4|\Gamma|$ matrix $G$. -/
def DG (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let dGbb := diagExtract (subBlock G 1 .up 1 .down)
  let dGaa := diagExtract (subBlock G 0 .up 0 .down)
  let dGab_uu := diagExtract (subBlock G 0 .up 1 .up)
  let dGab_ud := diagExtract (subBlock G 0 .up 1 .down)
  let dGab_du := diagExtract (subBlock G 0 .down 1 .up)
  let dGab_dd := diagExtract (subBlock G 0 .down 1 .down)
  ofFlavorBlocks
    (ofSpinBlocks 0 dGbb (-dGbb) 0)
    (ofSpinBlocks (-dGab_dd) dGab_du dGab_ud (-dGab_uu))
    (ofSpinBlocks dGab_dd (-dGab_ud) (-dGab_du) dGab_uu)
    (ofSpinBlocks 0 dGaa (-dGaa) 0)

theorem DG_transpose (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    (DG G)ᵀ = -DG G := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h : i = j <;>
    simp [DG, ofFlavorBlocks, ofSpinBlocks, diagExtract_apply, h, eq_comm]

/-- Untransformed quadratic-variation matrix $D_1 G$ for Hubbard–Stratonovich channel 1. -/
def D1G (ε₁ : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let dGbb := diagExtract (subBlock G 1 .up 1 .down)
  let dGaa := diagExtract (subBlock G 0 .up 0 .down)
  let dGab_uu := diagExtract (subBlock G 0 .up 1 .up)
  let dGab_ud := diagExtract (subBlock G 0 .up 1 .down)
  let dGab_du := diagExtract (subBlock G 0 .down 1 .up)
  let dGab_dd := diagExtract (subBlock G 0 .down 1 .down)
  ofFlavorBlocks
    (ofSpinBlocks 0 dGbb (-dGbb) 0)
    (ofSpinBlocks (-(ε₁ • dGab_uu)) dGab_du dGab_ud (-(ε₁ • dGab_dd)))
    (ofSpinBlocks (ε₁ • dGab_uu) (-dGab_ud) (-dGab_du) (ε₁ • dGab_dd))
    (ofSpinBlocks 0 dGaa (-dGaa) 0)

/-- Untransformed quadratic-variation matrix $D_2 G$ for Hubbard–Stratonovich channel 2. -/
def D2G (ε₂ : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let dGbb := diagExtract (subBlock G 1 .up 1 .down)
  let dGaa := diagExtract (subBlock G 0 .up 0 .down)
  let dGab_uu := diagExtract (subBlock G 0 .up 1 .up)
  let dGab_ud := diagExtract (subBlock G 0 .up 1 .down)
  let dGab_du := diagExtract (subBlock G 0 .down 1 .up)
  let dGab_dd := diagExtract (subBlock G 0 .down 1 .down)
  ofFlavorBlocks
    (ofSpinBlocks 0 dGbb (-dGbb) 0)
    (ofSpinBlocks (-dGab_dd) (-(ε₂ • dGab_ud)) (-(ε₂ • dGab_du)) (-dGab_uu))
    (ofSpinBlocks dGab_dd (ε₂ • dGab_du) (ε₂ • dGab_ud) dGab_uu)
    (ofSpinBlocks 0 dGaa (-dGaa) 0)

/-- Untransformed quadratic-variation matrix $D_3 G$ for Hubbard–Stratonovich channel 3. -/
def D3G (ε₃ : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let dGbb := diagExtract (subBlock G 1 .up 1 .down)
  let dGaa := diagExtract (subBlock G 0 .up 0 .down)
  let dGab_uu := diagExtract (subBlock G 0 .up 1 .up)
  let dGab_ud := diagExtract (subBlock G 0 .up 1 .down)
  let dGab_du := diagExtract (subBlock G 0 .down 1 .up)
  let dGab_dd := diagExtract (subBlock G 0 .down 1 .down)
  ofFlavorBlocks
    (ofSpinBlocks 0 (-(ε₃ • dGaa)) (ε₃ • dGaa) 0)
    (ofSpinBlocks (-dGab_dd) dGab_du dGab_ud (-dGab_uu))
    (ofSpinBlocks dGab_dd (-dGab_ud) (-dGab_du) dGab_uu)
    (ofSpinBlocks 0 (-(ε₃ • dGbb)) (ε₃ • dGbb) 0)

/-- Channel-1 site Majorana matrix generator $D_j$. -/
def chanD (ν₁ ε₁ : ℂ) (j₀ : Γ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let e := unitDiag (R := ℂ) j₀
  ν₁ • ofFlavorBlocks 0 (ofSpinBlocks e 0 0 (-(ε₁ • e))) (ofSpinBlocks (-e) 0 0 (ε₁ • e)) 0

/-- Channel-2 site Majorana matrix generator $E_j$. -/
def chanE (ν₂ ε₂ : ℂ) (j₀ : Γ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let e := unitDiag (R := ℂ) j₀
  ν₂ • ofFlavorBlocks 0 (ofSpinBlocks 0 e (ε₂ • e) 0) (ofSpinBlocks 0 (-(ε₂ • e)) (-e) 0) 0

/-- Channel-3 site Majorana matrix generator $F_j$. -/
def chanF (ν₃ ε₃ : ℂ) (j₀ : Γ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  let e := unitDiag (R := ℂ) j₀
  ν₃ • ofFlavorBlocks (ofSpinBlocks 0 e (-e) 0) 0 0 (ofSpinBlocks 0 (ε₃ • e) (-(ε₃ • e)) 0)

theorem chanD_transpose (ν₁ ε₁ : ℂ) (j₀ : Γ) :
    (chanD ν₁ ε₁ j₀)ᵀ = -chanD ν₁ ε₁ j₀ := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h1 : i = j <;> by_cases h2 : j = j₀ <;>
    simp [chanD, ofFlavorBlocks, ofSpinBlocks, unitDiag_apply, h1, h2, eq_comm]

theorem chanE_transpose (ν₂ ε₂ : ℂ) (j₀ : Γ) :
    (chanE ν₂ ε₂ j₀)ᵀ = -chanE ν₂ ε₂ j₀ := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h1 : i = j <;> by_cases h2 : j = j₀ <;>
    simp [chanE, ofFlavorBlocks, ofSpinBlocks, unitDiag_apply, h1, h2, eq_comm]

theorem chanF_transpose (ν₃ ε₃ : ℂ) (j₀ : Γ) :
    (chanF ν₃ ε₃ j₀)ᵀ = -chanF ν₃ ε₃ j₀ := by
  ext ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
  fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;>
    by_cases h1 : i = j <;> by_cases h2 : j = j₀ <;>
    simp [chanF, ofFlavorBlocks, ofSpinBlocks, unitDiag_apply, h1, h2, eq_comm]

/-- Combined Brownian increment matrix $dB = \sum_j (D_j dx_j + E_j dy_j + F_j dz_j)$. -/
def dBMatrix [Fintype Γ] (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (dx dy dz : Γ → ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, (dx j • chanD ν₁ ε₁ j + dy j • chanE ν₂ ε₂ j + dz j • chanF ν₃ ε₃ j)

/-- Grand canonical Hubbard energy functional $W(G)$ on a $4|\Gamma| \times 4|\Gamma|$ matrix
$G$. -/
noncomputable def energyW [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ)
    (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : ℂ :=
  let εC := ε.map (algebraMap ℝ ℂ) - (μ : ℂ) • (1 : Matrix Γ Γ ℂ)
  let Gab_uu := subBlock G 0 .up 1 .up
  let Gab_ud := subBlock G 0 .up 1 .down
  let Gab_du := subBlock G 0 .down 1 .up
  let Gab_dd := subBlock G 0 .down 1 .down
  let Gaa_ud := subBlock G 0 .up 0 .down
  let Gbb_ud := subBlock G 1 .up 1 .down
  (1 / 2 : ℂ) * Matrix.trace
      (εC * (Gab_uu + Gab_dd) + ((s + r : ℝ) : ℂ) • Gab_du + ((s - r : ℝ) : ℂ) • Gab_ud)
    + ((u : ℂ) / 4) * ∑ j : Γ,
        (Gab_uu j j * Gab_dd j j - Gab_ud j j * Gab_du j j - Gaa_ud j j * Gbb_ud j j)

/-- Girsanov effective potential $V(G)$ constructed from the channel matrices $D_j, E_j, F_j$. -/
noncomputable def potentialV [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ)
    (ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ) (G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : ℂ :=
  (Complex.I / 4) * Matrix.trace (G * h0Matrix ε μ r s)
  + ((u : ℂ) / 16) * ∑ j : Γ,
      (Matrix.trace (G * chanD ν₁ ε₁ j * G * chanD ν₁ ε₁ j)
      + Matrix.trace (G * chanE ν₂ ε₂ j * G * chanE ν₂ ε₂ j)
      + Matrix.trace (G * chanF ν₃ ε₃ j * G * chanF ν₃ ε₃ j))
  - ((u : ℂ) / 32) * ∑ j : Γ,
      ((Matrix.trace (G * chanD ν₁ ε₁ j)) ^ 2
      + (Matrix.trace (G * chanE ν₂ ε₂ j)) ^ 2
      + (Matrix.trace (G * chanF ν₃ ε₃ j)) ^ 2)

/-- Complex $4|\Gamma| \times 4|\Gamma|$ Cayley-transformed SDE increment
$\Delta G = \frac{1}{2}(G - i I)\,K\,(G + i I)$. -/
noncomputable def mainSDEIncrement [Fintype Γ] (G K : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  (1 / 2 : ℂ) • ((G - Complex.I • (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) * K
    * (G + Complex.I • (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)))

end HubbardMatrices

section RealReduction

variable {Γ : Type*} [DecidableEq Γ]

/-- Pack real $2|\Gamma| \times 2|\Gamma|$ matrices $(\rho, F^a, F^b)$ into the skew-symmetric
complex $4|\Gamma| \times 4|\Gamma|$ matrix
$G = \begin{pmatrix} i F^a & \rho \\ -\rho^T & i F^b \end{pmatrix}$. -/
noncomputable def realPack (ρ Fa Fb : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ofFlavorBlocks
    (Complex.I • Fa.map (algebraMap ℝ ℂ))
    (ρ.map (algebraMap ℝ ℂ))
    (-(ρᵀ.map (algebraMap ℝ ℂ)))
    (Complex.I • Fb.map (algebraMap ℝ ℂ))

/-- The $2|\Gamma| \times 2|\Gamma|$ diagonal-extraction density drift matrix $D\rho$. -/
def realDRho (ρ : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  ofSpinBlocks
    (-diagExtract (spinBlock ρ .down .down))
    (diagExtract (spinBlock ρ .down .up))
    (diagExtract (spinBlock ρ .up .down))
    (-diagExtract (spinBlock ρ .up .up))

/-- The $2|\Gamma| \times 2|\Gamma|$ diagonal-extraction Majorana drift matrix $DF$. -/
def realDF (F : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  ofSpinBlocks
    0
    (diagExtract (spinBlock F .up .down))
    (-diagExtract (spinBlock F .up .down))
    0

/-- Real $2|\Gamma| \times 2|\Gamma|$ effective increment $dh$ with weights $w_1, w_2 \ge 0$,
sign $\varepsilon_u \in \{-1, +1\}$, time step $dt$, and diagonal increments $dx, dy$. -/
noncomputable def realDh (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ εu dt : ℝ)
    (dx dy : Γ → ℝ) (ρ : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) :
    Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  -(dt • h0UpperReal ε μ r s)
  + ((u * dt / 2) • realDRho ρ)
  - Real.sqrt |u| • ofSpinBlocks
      (Real.sqrt w₁ • Matrix.diagonal dx)
      (Real.sqrt w₂ • Matrix.diagonal dy)
      ((εu * Real.sqrt w₂) • Matrix.diagonal dy)
      ((-(εu * Real.sqrt w₁)) • Matrix.diagonal dx)

/-- Real $2|\Gamma| \times 2|\Gamma|$ density increment $d\rho$. -/
noncomputable def realStepRho [Fintype Γ] (u dt : ℝ)
    (dh ρ Fa Fb : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  (1 / 2 : ℝ) • ((1 - Fa) * dh * (1 + Fb) - ρ * dhᵀ * ρ)
  + (u * dt / 4) • ((1 - Fa) * realDF Fb * ρ - ρ * realDF Fa * (1 + Fb))

/-- Real $2|\Gamma| \times 2|\Gamma|$ Majorana-$a$ increment $dF^a$. -/
noncomputable def realStepFa [Fintype Γ] (u dt : ℝ)
    (dh ρ Fa Fb : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  (1 / 2 : ℝ) • ((1 - Fa) * dh * ρᵀ - ρ * dhᵀ * (1 + Fa))
  + (u * dt / 4) • ((1 - Fa) * realDF Fb * (1 + Fa) - ρ * realDF Fa * ρᵀ)

/-- Real $2|\Gamma| \times 2|\Gamma|$ Majorana-$b$ increment $dF^b$. -/
noncomputable def realStepFb [Fintype Γ] (u dt : ℝ)
    (dh ρ Fa Fb : Matrix (SpinSite Γ) (SpinSite Γ) ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  (1 / 2 : ℝ) • ((1 - Fb) * dhᵀ * ρ - ρᵀ * dh * (1 + Fb))
  + (u * dt / 4) • ((1 - Fb) * realDF Fa * (1 + Fb) - ρᵀ * realDF Fb * ρ)

/-- Spin-swap involution matrix $P = \begin{pmatrix} 0 & I \\ I & 0 \end{pmatrix}$ on
`SpinSite Γ`. -/
def swapP : Matrix (SpinSite Γ) (SpinSite Γ) ℝ :=
  ofSpinBlocks 0 1 1 0

theorem swapP_transpose : (swapP (Γ := Γ))ᵀ = swapP := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  cases σ <;> cases τ <;> simp [swapP, ofSpinBlocks, Matrix.one_apply, eq_comm]

theorem swapP_mul_self [Fintype Γ] : swapP (Γ := Γ) * swapP = 1 := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Spin.sum_eq]
  cases σ <;> cases τ <;> simp [swapP, ofSpinBlocks, Matrix.one_apply]

end RealReduction

section BipartiteAlgebra

variable {Γ : Type*}

/-- A bipartite partition $\Gamma = \Gamma_A \sqcup \Gamma_B$ specified by membership `isA` in
sublattice $\Gamma_A$. -/
@[ext] structure BipartitePartition (Γ : Type*) where
  /-- Membership predicate for sublattice $\Gamma_A$; sublattice $\Gamma_B$ is its complement. -/
  isA : Γ → Prop

/-- A hopping matrix $\varepsilon$ is bipartite with respect to `P` if $\varepsilon_{ij} = 0$
whenever $i, j$ lie in the same sublattice. -/
def BipartitePartition.IsBipartiteHopping (P : BipartitePartition Γ) (ε : Matrix Γ Γ ℝ) : Prop :=
  ∀ i j : Γ, (P.isA i ↔ P.isA j) → ε i j = 0

/-- Same-sublattice indicator matrix $\chi^{\mathrm{on}}_{ij}$. -/
noncomputable def BipartitePartition.chiOn (P : BipartitePartition Γ) : Matrix Γ Γ ℝ :=
  Matrix.of fun i j ↦ by classical exact if (P.isA i ↔ P.isA j) then 1 else 0

/-- Opposite-sublattice indicator matrix $\chi^{\mathrm{off}}_{ij}$. -/
noncomputable def BipartitePartition.chiOff (P : BipartitePartition Γ) : Matrix Γ Γ ℝ :=
  Matrix.of fun i j ↦ by classical exact if (P.isA i ↔ P.isA j) then 0 else 1

theorem BipartitePartition.chiOn_add_chiOff (P : BipartitePartition Γ) (i j : Γ) :
    P.chiOn i j + P.chiOff i j = 1 := by
  classical
  by_cases h : P.isA i ↔ P.isA j <;> simp [chiOn, chiOff, h]

/-- Elementwise (Hadamard) matrix product $(A \ast B)_{ij} = A_{ij} B_{ij}$. -/
def hadamard {R : Type*} [Mul R] (A B : Matrix Γ Γ R) : Matrix Γ Γ R :=
  Matrix.of fun i j ↦ A i j * B i j

@[simp] theorem hadamard_apply {R : Type*} [Mul R] (A B : Matrix Γ Γ R) (i j : Γ) :
    hadamard A B i j = A i j * B i j := rfl

/-- On-sublattice projection $M^{\mathrm{on}} = \chi^{\mathrm{on}} \ast M$. -/
noncomputable def BipartitePartition.onPart (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    Matrix Γ Γ ℝ :=
  hadamard P.chiOn M

/-- Off-sublattice projection $M^{\mathrm{off}} = \chi^{\mathrm{off}} \ast M$. -/
noncomputable def BipartitePartition.offPart (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    Matrix Γ Γ ℝ :=
  hadamard P.chiOff M

theorem BipartitePartition.onPart_add_offPart (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    P.onPart M + P.offPart M = M := by
  ext i j
  simp only [Matrix.add_apply, onPart, offPart, hadamard_apply]
  rw [← add_mul, P.chiOn_add_chiOff, one_mul]

/-- Predicate $M \in \mathcal{M}^{\mathrm{on}}$ characterizing same-sublattice matrices
($M^{\mathrm{off}} = 0$). -/
def BipartitePartition.IsOnMatrix (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) : Prop :=
  ∀ i j : Γ, ¬ (P.isA i ↔ P.isA j) → M i j = 0

/-- Predicate $M \in \mathcal{M}^{\mathrm{off}}$ characterizing opposite-sublattice matrices
($M^{\mathrm{on}} = 0$). -/
def BipartitePartition.IsOffMatrix (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) : Prop :=
  ∀ i j : Γ, (P.isA i ↔ P.isA j) → M i j = 0

theorem BipartitePartition.isOnMatrix_iff_offPart_eq_zero (P : BipartitePartition Γ)
    (M : Matrix Γ Γ ℝ) : P.IsOnMatrix M ↔ P.offPart M = 0 := by
  classical
  constructor
  · intro h
    ext i j
    by_cases hij : P.isA i ↔ P.isA j
    · simp [offPart, chiOff, hij]
    · simp [offPart, chiOff, hij, h i j hij]
  · intro h i j hij
    have := congr_fun (congr_fun h i) j
    simpa [offPart, chiOff, hij] using this

theorem BipartitePartition.isOffMatrix_iff_onPart_eq_zero (P : BipartitePartition Γ)
    (M : Matrix Γ Γ ℝ) : P.IsOffMatrix M ↔ P.onPart M = 0 := by
  classical
  constructor
  · intro h
    ext i j
    by_cases hij : P.isA i ↔ P.isA j
    · simp [onPart, chiOn, hij, h i j hij]
    · simp [onPart, chiOn, hij]
  · intro h i j hij
    have := congr_fun (congr_fun h i) j
    simpa [onPart, chiOn, hij] using this

private lemma bipartite_mul_zero_of_split [Fintype Γ] (A B : Matrix Γ Γ ℝ) {i j : Γ}
    (h : ∀ k : Γ, A i k = 0 ∨ B k j = 0) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases h k with hA | hB
  · simp [hA]
  · simp [hB]

theorem BipartitePartition.onPart_mul_onPart [Fintype Γ] (P : BipartitePartition Γ)
    {A B : Matrix Γ Γ ℝ} (hA : P.IsOnMatrix A) (hB : P.IsOnMatrix B) :
    P.IsOnMatrix (A * B) := fun i j hij ↦ by
  classical
  exact bipartite_mul_zero_of_split A B fun k ↦
    if hik : P.isA i ↔ P.isA k then Or.inr (hB k j fun h ↦ hij (hik.trans h))
    else Or.inl (hA i k hik)

theorem BipartitePartition.offPart_mul_offPart [Fintype Γ] (P : BipartitePartition Γ)
    {A B : Matrix Γ Γ ℝ} (hA : P.IsOffMatrix A) (hB : P.IsOffMatrix B) :
    P.IsOnMatrix (A * B) := fun i j hij ↦ by
  classical
  exact bipartite_mul_zero_of_split A B fun k ↦
    if hik : P.isA i ↔ P.isA k then Or.inl (hA i k hik)
    else Or.inr (hB k j (by tauto))

theorem BipartitePartition.onPart_mul_offPart [Fintype Γ] (P : BipartitePartition Γ)
    {A B : Matrix Γ Γ ℝ} (hA : P.IsOnMatrix A) (hB : P.IsOffMatrix B) :
    P.IsOffMatrix (A * B) := fun i j hij ↦ by
  classical
  exact bipartite_mul_zero_of_split A B fun k ↦
    if hik : P.isA i ↔ P.isA k then Or.inr (hB k j (hik.symm.trans hij))
    else Or.inl (hA i k hik)

theorem BipartitePartition.offPart_mul_onPart [Fintype Γ] (P : BipartitePartition Γ)
    {A B : Matrix Γ Γ ℝ} (hA : P.IsOffMatrix A) (hB : P.IsOnMatrix B) :
    P.IsOffMatrix (A * B) := fun i j hij ↦ by
  classical
  exact bipartite_mul_zero_of_split A B fun k ↦
    if hik : P.isA i ↔ P.isA k then Or.inl (hA i k hik)
    else Or.inr (hB k j fun h ↦ hik (hij.trans h.symm))

theorem BipartitePartition.isOnMatrix_diagonal [DecidableEq Γ] (P : BipartitePartition Γ)
    (d : Γ → ℝ) : P.IsOnMatrix (Matrix.diagonal d) := by
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (h ▸ Iff.rfl)
  simp [hne]

theorem BipartitePartition.isOnMatrix_one [DecidableEq Γ] (P : BipartitePartition Γ) :
    P.IsOnMatrix (1 : Matrix Γ Γ ℝ) := by
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (h ▸ Iff.rfl)
  simp [hne]

theorem BipartitePartition.isOnMatrix_transpose (P : BipartitePartition Γ)
    {A : Matrix Γ Γ ℝ} (hA : P.IsOnMatrix A) : P.IsOnMatrix Aᵀ :=
  fun i j hij ↦ hA j i (fun h ↦ hij h.symm)

theorem BipartitePartition.isOffMatrix_transpose (P : BipartitePartition Γ)
    {A : Matrix Γ Γ ℝ} (hA : P.IsOffMatrix A) : P.IsOffMatrix Aᵀ :=
  fun i j hij ↦ hA j i hij.symm

end BipartiteAlgebra

end Papers.arxiv_2511_13581
