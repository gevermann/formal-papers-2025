module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.Discretization
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Assembled Boundary-Interior Operators and Leaf-Level Local Solves for HPS Methods

Formalization under standard Lean axioms of the assembled 2D Dirichlet-to-Neumann (DtN), 2D
impedance-to-impedance (ItI), and 3D DtN interpolation/differentiation operators, general
leaf-level local boundary-value solvers, concrete `p = 3, q = 1` 2D Poisson witness, Algorithm 7
particular-solution sign verification, and the general Schur-complement merge interface from
Sections 3.2–3.3 and Appendices A.1, B.1, and C.1 of Melia, Fortunato, Hoskins, and Willett
(`arXiv:2503.17535`):

* **Assembled 2D DtN, 2D ItI, and 3D DtN operators**: `splitEquiv2D`, `dtnInterpP2D`, `dtnDiffQ2D`,
  `itiInterpP2D`, `itiInterpQ2D`, `normalMat2D`, `normalMatNoCorners2D`, `outgoingImpedanceMat2D`,
  `incomingImpedanceMat2D` (with impedance sum/difference identities), `splitEquiv3D`,
  `dtnInterpP3D`, `dtnDiffQ3D`.
* **Local BVP solvers**: `dtnLocalY`, `dtnLocalV`, `dtnLocalT`, `dtnLocalH`,
  `dtnLocalSolve_boundary_eq`, `dtnLocalSolve_interior_eq`, `dtnLocalSolve_collocation_eq`,
  `dtnLocalSolve_outgoing_eq`, `itiLocalB`, `itiLocalY`, `itiLocalV`, `itiLocalT`, `itiLocalH`,
  `itiLocalSolve_system_eq`.
* **Concrete `p = 3, q = 1` 2D Poisson witness and Algorithm 7 sign check**:
  `poisson2D_three_interior_submatrix`, `poisson2D_three_dtnLocalV_quadratic`,
  `dtnLocalVLiteral`, `dtnLocalSolve_literal_collocation_eq_neg`,
  `dtnLocalSolve_literal_collocation_ne`, `poisson2D_three_dtnLocalVLiteral_refutation`.
* **General Schur-complement merge operators (Section 3.3)**:
  `mergeT`, `mergeH`, `mergeS`, `mergeGTilde`, `mergeSystem_iff_schurOutputs`, `isSymm_mergeT`.

## Source correspondence

* `hps_algos.tex` (Sections 3.2–3.3, `alg:local_solve`, `alg:merge`,
  `eq:merge_lin_system`, `eq:merge_outputs_1`, `eq:merge_outputs_2`): local BVP decomposition,
  precomputation of `Y^{(i)}, v^{(i)}, T^{(i)}, h^{(i)}`, and block Schur-complement merge
  formulas `T^{(j)}, h^{(j)}, S^{(j)}, \tilde{g}^{(j)}`.
* `appendix_2D_DtN.tex` (Appendix A.1, `alg:2D_DtN_local`): 2D DtN
  operators `P`, `Q` and local solve formulas (`eqn:def_Y_DtN`, `eqn:dev_v_DtN`).
* `appendix_2D_ItI.tex` (Appendix B.1, `alg:2D_ItI_local`): 2D ItI
  operators `P`, `Q`, `N`, `\tilde{N}`, `H`, `G`, `B` and local solve formulas.
* `appendix_3D_DtN_uniform.tex` (Appendix C.1): 3D DtN
  corner/edge-averaged `P` and face-normal `Q`.

## Formalization Notes

* In Algorithm 7 of `appendix_2D_DtN.tex` (`alg:2D_DtN_local`, line `eqn:dev_v_DtN`), the
  particular solution vector `v^{(i)}` is written with a minus sign
  `- (L^{(i)}(I_i, I_i))^{-1} f^{(i)}(I_i)`, whereas satisfying `L_{II} u_I + L_{IE} u_E = f_I`
  with `u = Y g + v` requires the positive sign `+ (L^{(i)}(I_i, I_i))^{-1} f^{(i)}(I_i)`
  (matching Appendix B.1). Here `dtnLocalV` uses `+`, while `dtnLocalVLiteral` formalizes the
  literal `-` expression and `dtnLocalSolve_literal_collocation_ne` /
  `poisson2D_three_dtnLocalVLiteral_refutation` prove that it yields `-f_I ≠ f_I` for every
  nonzero source `f_I`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Assembled 2D DtN, 2D ItI, and 3D DtN Operators -/

/-- Any inhabitant of `Fin (4 * p - 4)` witnesses `2 ≤ p`. -/
theorem two_le_of_fin_bdry2D {p : ℕ} (idx : Fin (4 * p - 4)) : 2 ≤ p := by
  have := idx.isLt; omega

/-- Side-and-panel index decomposition for `4 * p - 4` boundary points in 2D. -/
def bdrySplit2D {p : ℕ} (idx : Fin (4 * p - 4)) : Fin 4 × Fin (p - 1) :=
  finProdFinEquiv.symm
    (Fin.cast (by have := two_le_of_fin_bdry2D idx; omega : 4 * p - 4 = 4 * (p - 1)) idx)
theorem bdrySplit2D_def (p : ℕ) : bdrySplit2D (p := p) = fun idx ↦ finProdFinEquiv.symm
    (Fin.cast (by have := two_le_of_fin_bdry2D idx; omega : 4 * p - 4 = 4 * (p - 1)) idx) := rfl
@[simp, grind =] theorem bdrySplit2D_apply {p : ℕ} (idx : Fin (4 * p - 4)) : bdrySplit2D idx =
    finProdFinEquiv.symm
      (Fin.cast (by have := two_le_of_fin_bdry2D idx; omega : 4 * p - 4 = 4 * (p - 1)) idx) := rfl

private def bdryJoin2D {p : ℕ} (hp : 2 ≤ p) (sk : Fin 4 × Fin (p - 1)) : Fin (4 * p - 4) :=
  Fin.cast (by omega : 4 * (p - 1) = 4 * p - 4) (finProdFinEquiv sk)

private lemma bdryJoin2D_bdrySplit2D {p : ℕ} (hp : 2 ≤ p) (idx : Fin (4 * p - 4)) :
    bdryJoin2D hp (bdrySplit2D idx) = idx := by
  rw [bdryJoin2D, bdrySplit2D_apply, Equiv.apply_symm_apply]; rfl

/-- Grid index of the `k`-th CGL node along side `s` of a 2D `p × p` leaf. -/
def sideGridIdx2D (p : ℕ) (s : Fin 4) (k : Fin p) : Fin (p ^ 2) :=
  match s with
  | ⟨0, _⟩ => gridEquiv2D p (k, ⟨0, k.pos⟩)
  | ⟨1, _⟩ => gridEquiv2D p (⟨p - 1, Nat.sub_lt k.pos zero_lt_one⟩, k)
  | ⟨2, _⟩ => gridEquiv2D p (k.rev, ⟨p - 1, Nat.sub_lt k.pos zero_lt_one⟩)
  | ⟨3, _⟩ => gridEquiv2D p (⟨0, k.pos⟩, k.rev)
theorem sideGridIdx2D_def (p : ℕ) (s : Fin 4) (k : Fin p) : sideGridIdx2D p s k = match s with
    | ⟨0, _⟩ => gridEquiv2D p (k, ⟨0, k.pos⟩)
    | ⟨1, _⟩ => gridEquiv2D p (⟨p - 1, Nat.sub_lt k.pos zero_lt_one⟩, k)
    | ⟨2, _⟩ => gridEquiv2D p (k.rev, ⟨p - 1, Nat.sub_lt k.pos zero_lt_one⟩)
    | ⟨3, _⟩ => gridEquiv2D p (⟨0, k.pos⟩, k.rev) := rfl
@[simp, grind =] theorem sideGridIdx2D_apply (p : ℕ) (s : Fin 4) (k : Fin p) :
    sideGridIdx2D p s k = match s with
      | ⟨0, _⟩ => gridEquiv2D p (k, ⟨0, k.pos⟩)
      | ⟨1, _⟩ => gridEquiv2D p (⟨p - 1, Nat.sub_lt k.pos zero_lt_one⟩, k)
      | ⟨2, _⟩ => gridEquiv2D p (k.rev, ⟨p - 1, Nat.sub_lt k.pos zero_lt_one⟩)
      | ⟨3, _⟩ => gridEquiv2D p (⟨0, k.pos⟩, k.rev) := rfl

/-- Boundary grid index map in 2D sending `Fin (4 * p - 4)` into `Fin (p ^ 2)`. -/
def bdryIdx2D (p : ℕ) (idx : Fin (4 * p - 4)) : Fin (p ^ 2) :=
  sideGridIdx2D p (bdrySplit2D idx).1
    (Fin.cast (by have := two_le_of_fin_bdry2D idx; omega : p - 1 + 1 = p)
      (bdrySplit2D idx).2.castSucc)
theorem bdryIdx2D_def (p : ℕ) : bdryIdx2D p = fun idx ↦ sideGridIdx2D p (bdrySplit2D idx).1
    (Fin.cast (by have := two_le_of_fin_bdry2D idx; omega : p - 1 + 1 = p)
      (bdrySplit2D idx).2.castSucc) := rfl
@[simp, grind =] theorem bdryIdx2D_apply (p : ℕ) (idx : Fin (4 * p - 4)) :
    bdryIdx2D p idx = sideGridIdx2D p (bdrySplit2D idx).1
      (Fin.cast (by have := two_le_of_fin_bdry2D idx; omega : p - 1 + 1 = p)
        (bdrySplit2D idx).2.castSucc) := rfl

/-- Boundary 2D CGL indices satisfy `IsBoundaryIdx2D`. -/
theorem bdryIdx2D_isBoundary {p : ℕ} (idx : Fin (4 * p - 4)) :
    IsBoundaryIdx2D p (bdryIdx2D p idx) := by
  rcases h : bdrySplit2D idx with ⟨⟨s, hs⟩, k⟩
  rw [bdryIdx2D_apply, h]
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [sideGridIdx2D_apply, IsBoundaryIdx2D_iff, Equiv.symm_apply_apply, Fin.val_mk,
      true_or, or_true]

/-- Injectivity of the 2D boundary grid index map. -/
theorem bdryIdx2D_injective (p : ℕ) : Function.Injective (bdryIdx2D p) := by
  intro i₁ i₂ hEq; have hp : 2 ≤ p := two_le_of_fin_bdry2D i₁
  rcases h1 : bdrySplit2D i₁ with ⟨⟨s₁, hs₁⟩, k₁⟩
  rcases h2 : bdrySplit2D i₂ with ⟨⟨s₂, hs₂⟩, k₂⟩
  have hgrid := congrArg (gridEquiv2D p).symm hEq
  rw [bdryIdx2D_apply, h1, bdryIdx2D_apply, h2] at hgrid
  dsimp only at hgrid
  have hsk : ((⟨s₁, hs₁⟩ : Fin 4), k₁) = (⟨s₂, hs₂⟩, k₂) := by
    rcases (show s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 ∨ s₁ = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2 ∨ s₂ = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [sideGridIdx2D_apply, Equiv.symm_apply_apply, Prod.mk.injEq, Fin.ext_iff,
        Fin.val_cast, Fin.val_castSucc, Fin.val_rev] at hgrid <;>
      ext <;> dsimp only <;> omega
  have hsp : bdrySplit2D i₁ = bdrySplit2D i₂ := h1.trans (hsk.trans h2.symm)
  calc i₁ = bdryJoin2D hp (bdrySplit2D i₁) := (bdryJoin2D_bdrySplit2D hp i₁).symm
    _ = bdryJoin2D hp (bdrySplit2D i₂) := congrArg (bdryJoin2D hp) hsp
    _ = i₂ := bdryJoin2D_bdrySplit2D hp i₂

/-- Bijectivity of `Sum.elim f g` for disjoint `P`-separated injections of matching total card. -/
theorem bijective_sum_elim_of_disjoint {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {f : α → γ} {g : β → γ} (P : γ → Prop)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hPf : ∀ a, P (f a)) (hPg : ∀ b, ¬ P (g b))
    (hcard : Fintype.card α + Fintype.card β = Fintype.card γ) :
    Function.Bijective (Sum.elim f g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y hxy ↦ ?_, by simpa [Fintype.card_sum] using hcard⟩
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (hf hxy)
  · simp only [Sum.elim_inl, Sum.elim_inr] at hxy; exact False.elim (hPg y (hxy ▸ hPf x))
  · simp only [Sum.elim_inl, Sum.elim_inr] at hxy; exact False.elim (hPg x (hxy.symm ▸ hPf y))
  · exact congrArg Sum.inr (hg hxy)

/-- Equivalence decomposing the 2D `p × p` CGL grid (`2 ≤ p`) into `4 * p - 4` boundary points
and `(p - 2) ^ 2` interior points. -/
noncomputable def splitEquiv2D {p : ℕ} (hp : 2 ≤ p) :
    Fin (4 * p - 4) ⊕ Fin ((p - 2) ^ 2) ≃ Fin (p ^ 2) :=
  Equiv.ofBijective (Sum.elim (bdryIdx2D p) (intIdx2D p))
    (bijective_sum_elim_of_disjoint (IsBoundaryIdx2D p) (bdryIdx2D_injective p)
      (intIdx2D_injective p) bdryIdx2D_isBoundary intIdx2D_not_isBoundary (by
        simp only [Fintype.card_fin]
        have hle : (p - 2) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h4 : 4 ≤ 4 * p := by omega
        zify [hp, hle, h4]; ring))
theorem splitEquiv2D_def {p : ℕ} (hp : 2 ≤ p) :
    ⇑(splitEquiv2D hp) = Sum.elim (bdryIdx2D p) (intIdx2D p) := rfl
@[simp, grind =] theorem splitEquiv2D_apply {p : ℕ} (hp : 2 ≤ p)
    (x : Fin (4 * p - 4) ⊕ Fin ((p - 2) ^ 2)) :
    splitEquiv2D hp x = Sum.elim (bdryIdx2D p) (intIdx2D p) x := rfl

/-- Assembled 2D DtN boundary interpolation operator `P` (`(4 * p - 4) × (4 * q)`), averaging
adjoining panels at corners. -/
noncomputable def dtnInterpP2D (p q : ℕ) : Matrix (Fin (4 * p - 4)) (Fin (4 * q)) ℝ :=
  Matrix.of fun idx col ↦
    let sk := bdrySplit2D idx; let sc := (sidePanelEquiv2D q).symm col
    have := two_le_of_fin_bdry2D idx; have := sk.2.isLt
    if sk.2.val = 0 then
      (if sc.1 = sk.1 then (1 / 2 : ℝ) * glToCgl1D p q ⟨0, by omega⟩ sc.2 else 0) +
        (if sc.1 = ⟨(sk.1.val + 3) % 4, by omega⟩ then
          (1 / 2 : ℝ) * glToCgl1D p q ⟨p - 1, by omega⟩ sc.2 else 0)
    else if sc.1 = sk.1 then glToCgl1D p q ⟨sk.2.val, by omega⟩ sc.2 else 0
theorem dtnInterpP2D_def (p q : ℕ) : dtnInterpP2D p q = Matrix.of fun idx col ↦
    let sk := bdrySplit2D idx; let sc := (sidePanelEquiv2D q).symm col
    have := two_le_of_fin_bdry2D idx; have := sk.2.isLt
    if sk.2.val = 0 then
      (if sc.1 = sk.1 then (1 / 2 : ℝ) * glToCgl1D p q ⟨0, by omega⟩ sc.2 else 0) +
        (if sc.1 = ⟨(sk.1.val + 3) % 4, by omega⟩ then
          (1 / 2 : ℝ) * glToCgl1D p q ⟨p - 1, by omega⟩ sc.2 else 0)
    else if sc.1 = sk.1 then glToCgl1D p q ⟨sk.2.val, by omega⟩ sc.2 else 0 := rfl
@[simp, grind =] theorem dtnInterpP2D_apply (p q : ℕ)
    (idx : Fin (4 * p - 4)) (col : Fin (4 * q)) :
    dtnInterpP2D p q idx col =
      let sk := bdrySplit2D idx; let sc := (sidePanelEquiv2D q).symm col
      have := two_le_of_fin_bdry2D idx; have := sk.2.isLt
      if sk.2.val = 0 then
        (if sc.1 = sk.1 then (1 / 2 : ℝ) * glToCgl1D p q ⟨0, by omega⟩ sc.2 else 0) +
          (if sc.1 = ⟨(sk.1.val + 3) % 4, by omega⟩ then
            (1 / 2 : ℝ) * glToCgl1D p q ⟨p - 1, by omega⟩ sc.2 else 0)
      else if sc.1 = sk.1 then glToCgl1D p q ⟨sk.2.val, by omega⟩ sc.2 else 0 := rfl

/-- Constant preservation for `dtnInterpP2D`: for `1 ≤ q`, `dtnInterpP2D p q *ᵥ 1 = 1`. -/
theorem dtnInterpP2D_mulVec_one (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    dtnInterpP2D p q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext idx; simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [← Equiv.sum_comp (sidePanelEquiv2D q)]
  simp only [dtnInterpP2D_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ r : Fin p, ∑ m : Fin q, glToCgl1D p q r m = 1 := fun r ↦ by
    have h := congrFun (glToCgl1D_mulVec_one p hq) r
    simpa only [Matrix.mulVec, dotProduct, mul_one] using h
  have hside : ∀ (s : Fin 4) (f : Fin q → ℝ),
      (∑ a : Fin 4, ∑ b : Fin q, if a = s then f b else 0) = ∑ b : Fin q, f b := fun s f ↦ by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs
  · simp_rw [Finset.sum_add_distrib, hside, ← Finset.mul_sum, hrow]
    norm_num
  · rw [hside, hrow]

/-- Entrywise outward normal derivative on side `s : Fin 4` of a 2D `p × p` leaf. -/
noncomputable def sideNormal2D (p : ℕ) (s : Fin 4) (k : Fin p) (col : Fin (p ^ 2)) : ℝ :=
  match s with
  | ⟨0, _⟩ => -(diffY2D p) (sideGridIdx2D p ⟨0, by omega⟩ k) col
  | ⟨1, _⟩ => (diffX2D p) (sideGridIdx2D p ⟨1, by omega⟩ k) col
  | ⟨2, _⟩ => (diffY2D p) (sideGridIdx2D p ⟨2, by omega⟩ k) col
  | ⟨3, _⟩ => -(diffX2D p) (sideGridIdx2D p ⟨3, by omega⟩ k) col
theorem sideNormal2D_def (p : ℕ) (s : Fin 4) (k : Fin p) (col : Fin (p ^ 2)) :
    sideNormal2D p s k col = match s with
      | ⟨0, _⟩ => -(diffY2D p) (sideGridIdx2D p ⟨0, by omega⟩ k) col
      | ⟨1, _⟩ => (diffX2D p) (sideGridIdx2D p ⟨1, by omega⟩ k) col
      | ⟨2, _⟩ => (diffY2D p) (sideGridIdx2D p ⟨2, by omega⟩ k) col
      | ⟨3, _⟩ => -(diffX2D p) (sideGridIdx2D p ⟨3, by omega⟩ k) col := rfl
@[simp, grind =] theorem sideNormal2D_apply (p : ℕ) (s : Fin 4) (k : Fin p)
    (col : Fin (p ^ 2)) : sideNormal2D p s k col = match s with
      | ⟨0, _⟩ => -(diffY2D p) (sideGridIdx2D p ⟨0, by omega⟩ k) col
      | ⟨1, _⟩ => (diffX2D p) (sideGridIdx2D p ⟨1, by omega⟩ k) col
      | ⟨2, _⟩ => (diffY2D p) (sideGridIdx2D p ⟨2, by omega⟩ k) col
      | ⟨3, _⟩ => -(diffX2D p) (sideGridIdx2D p ⟨3, by omega⟩ k) col := rfl

/-- Outward-pointing normal derivative operator `N` on the 4 boundary panels
(`(4 * p) × (p ^ 2)`). -/
noncomputable def normalMat2D (p : ℕ) : Matrix (Fin (4 * p)) (Fin (p ^ 2)) ℝ :=
  Matrix.of fun r col ↦ sideNormal2D p ((sidePanelEquiv2D p).symm r).1
    ((sidePanelEquiv2D p).symm r).2 col
theorem normalMat2D_def (p : ℕ) : normalMat2D p = Matrix.of fun r col ↦
    sideNormal2D p ((sidePanelEquiv2D p).symm r).1 ((sidePanelEquiv2D p).symm r).2 col := rfl
@[simp, grind =] theorem normalMat2D_apply (p : ℕ) (r : Fin (4 * p)) (col : Fin (p ^ 2)) :
    normalMat2D p r col = sideNormal2D p ((sidePanelEquiv2D p).symm r).1
      ((sidePanelEquiv2D p).symm r).2 col := rfl

/-- Zero row-sum of `normalMat2D` for `1 ≤ p`. -/
theorem normalMat2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : normalMat2D p *ᵥ (fun _ ↦ 1) = 0 := by
  ext r
  have hx : ∀ a, ∑ c, diffX2D p a c = 0 := fun a ↦ by
    have h := congrFun (diffX2D_mulVec_one hp) a
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using h
  have hy : ∀ a, ∑ c, diffY2D p a c = 0 := fun a ↦ by
    have h := congrFun (diffY2D_mulVec_one hp) a
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using h
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rcases h : (sidePanelEquiv2D p).symm r with ⟨⟨s, hs⟩, k⟩
  simp only [normalMat2D_apply, sideNormal2D_apply, h]
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Finset.sum_neg_distrib, hy, neg_zero]
  · exact hx _
  · exact hy _
  · rw [Finset.sum_neg_distrib, hx, neg_zero]

/-- Block-diagonal panel interpolation operator `Q` for 2D ItI (`(4 * q) × (4 * p)`). -/
noncomputable def itiInterpQ2D (p q : ℕ) : Matrix (Fin (4 * q)) (Fin (4 * p)) ℝ :=
  Matrix.of fun r c ↦
    let sm := (sidePanelEquiv2D q).symm r; let sk := (sidePanelEquiv2D p).symm c
    if sm.1 = sk.1 then cglToGl1D p q sm.2 sk.2 else 0
theorem itiInterpQ2D_def (p q : ℕ) : itiInterpQ2D p q = Matrix.of fun r c ↦
    let sm := (sidePanelEquiv2D q).symm r; let sk := (sidePanelEquiv2D p).symm c
    if sm.1 = sk.1 then cglToGl1D p q sm.2 sk.2 else 0 := rfl
@[simp, grind =] theorem itiInterpQ2D_apply (p q : ℕ) (r : Fin (4 * q)) (c : Fin (4 * p)) :
    itiInterpQ2D p q r c =
      let sm := (sidePanelEquiv2D q).symm r; let sk := (sidePanelEquiv2D p).symm c
      if sm.1 = sk.1 then cglToGl1D p q sm.2 sk.2 else 0 := rfl

/-- Constant preservation for `itiInterpQ2D`: for `1 ≤ p`, `itiInterpQ2D p q *ᵥ 1 = 1`. -/
theorem itiInterpQ2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    itiInterpQ2D p q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext r; simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [← Equiv.sum_comp (sidePanelEquiv2D p)]
  simp only [itiInterpQ2D_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h := congrFun (cglToGl1D_mulVec_one hp q) ((sidePanelEquiv2D q).symm r).2
  simpa only [Matrix.mulVec, dotProduct, mul_one] using h

/-- Assembled 2D DtN normal-derivative-to-Gauss operator `Q` of shape `(4 * q) × (p ^ 2)`. -/
noncomputable def dtnDiffQ2D (p q : ℕ) : Matrix (Fin (4 * q)) (Fin (p ^ 2)) ℝ :=
  itiInterpQ2D p q * normalMat2D p
theorem dtnDiffQ2D_def (p q : ℕ) : dtnDiffQ2D p q = itiInterpQ2D p q * normalMat2D p := rfl
@[simp, grind =] theorem dtnDiffQ2D_apply (p q : ℕ) (r : Fin (4 * q)) (c : Fin (p ^ 2)) :
    dtnDiffQ2D p q r c = (itiInterpQ2D p q * normalMat2D p) r c := rfl

/-- Constant annihilation for `dtnDiffQ2D`: for `1 ≤ p`, `dtnDiffQ2D p q *ᵥ 1 = 0`. -/
theorem dtnDiffQ2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    dtnDiffQ2D p q *ᵥ (fun _ ↦ 1) = 0 := by
  rw [dtnDiffQ2D_def, ← Matrix.mulVec_mulVec, normalMat2D_mulVec_one hp, Matrix.mulVec_zero]

/-- Assembled 2D ItI boundary interpolation operator `P` of shape `(4 * p - 4) × (4 * q)`. -/
noncomputable def itiInterpP2D (p q : ℕ) : Matrix (Fin (4 * p - 4)) (Fin (4 * q)) ℝ :=
  Matrix.of fun idx col ↦
    let sk := bdrySplit2D idx; let sc := (sidePanelEquiv2D q).symm col
    have := two_le_of_fin_bdry2D idx; have := sk.2.isLt
    if sc.1 = sk.1 then glToCgl1D p q ⟨sk.2.val, by omega⟩ sc.2 else 0
theorem itiInterpP2D_def (p q : ℕ) : itiInterpP2D p q = Matrix.of fun idx col ↦
    let sk := bdrySplit2D idx; let sc := (sidePanelEquiv2D q).symm col
    have := two_le_of_fin_bdry2D idx; have := sk.2.isLt
    if sc.1 = sk.1 then glToCgl1D p q ⟨sk.2.val, by omega⟩ sc.2 else 0 := rfl
@[simp, grind =] theorem itiInterpP2D_apply (p q : ℕ)
    (idx : Fin (4 * p - 4)) (col : Fin (4 * q)) :
    itiInterpP2D p q idx col =
      let sk := bdrySplit2D idx; let sc := (sidePanelEquiv2D q).symm col
      have := two_le_of_fin_bdry2D idx; have := sk.2.isLt
      if sc.1 = sk.1 then glToCgl1D p q ⟨sk.2.val, by omega⟩ sc.2 else 0 := rfl

/-- Constant preservation for `itiInterpP2D`: for `1 ≤ q`, `itiInterpP2D p q *ᵥ 1 = 1`. -/
theorem itiInterpP2D_mulVec_one (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    itiInterpP2D p q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext idx; simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [← Equiv.sum_comp (sidePanelEquiv2D q)]
  simp only [itiInterpP2D_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h := congrFun (glToCgl1D_mulVec_one p hq)
    ⟨(bdrySplit2D idx).2.val, by
      have := two_le_of_fin_bdry2D idx; have := (bdrySplit2D idx).2.isLt; omega⟩
  simpa only [Matrix.mulVec, dotProduct, mul_one] using h

/-- Row embedding from `Fin (4 * p - 4)` into `Fin (4 * p)` omitting terminal side corners. -/
def sideToFullRow2D (p : ℕ) (idx : Fin (4 * p - 4)) : Fin (4 * p) :=
  sidePanelEquiv2D p ((bdrySplit2D idx).1, ⟨(bdrySplit2D idx).2.val,
    by have := two_le_of_fin_bdry2D idx; have := (bdrySplit2D idx).2.isLt; omega⟩)
theorem sideToFullRow2D_def (p : ℕ) : sideToFullRow2D p = fun idx ↦ sidePanelEquiv2D p
    ((bdrySplit2D idx).1, ⟨(bdrySplit2D idx).2.val,
      by have := two_le_of_fin_bdry2D idx; have := (bdrySplit2D idx).2.isLt; omega⟩) := rfl
@[simp, grind =] theorem sideToFullRow2D_apply (p : ℕ) (idx : Fin (4 * p - 4)) :
    sideToFullRow2D p idx = sidePanelEquiv2D p ((bdrySplit2D idx).1, ⟨(bdrySplit2D idx).2.val,
      by have := two_le_of_fin_bdry2D idx; have := (bdrySplit2D idx).2.isLt; omega⟩) := rfl

/-- Outward-pointing normal derivative operator `\tilde{N}` without duplicate corners. -/
noncomputable def normalMatNoCorners2D (p : ℕ) : Matrix (Fin (4 * p - 4)) (Fin (p ^ 2)) ℝ :=
  (normalMat2D p).submatrix (sideToFullRow2D p) id
theorem normalMatNoCorners2D_def (p : ℕ) :
    normalMatNoCorners2D p = (normalMat2D p).submatrix (sideToFullRow2D p) id := rfl
@[simp, grind =] theorem normalMatNoCorners2D_apply (p : ℕ)
    (idx : Fin (4 * p - 4)) (col : Fin (p ^ 2)) :
    normalMatNoCorners2D p idx col = normalMat2D p (sideToFullRow2D p idx) col := rfl

/-- Zero row-sum of `normalMatNoCorners2D` for `1 ≤ p`. -/
theorem normalMatNoCorners2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) :
    normalMatNoCorners2D p *ᵥ (fun _ ↦ 1) = 0 := by
  ext idx; have h := congrFun (normalMat2D_mulVec_one hp) (sideToFullRow2D p idx)
  simpa only [Matrix.mulVec, dotProduct, normalMatNoCorners2D_apply, Pi.zero_apply] using h

/-- Outgoing impedance operator `H = N - i η I` (`(4 * p) × (p ^ 2)`). -/
noncomputable def outgoingImpedanceMat2D (p : ℕ) (η : ℝ) :
    Matrix (Fin (4 * p)) (Fin (p ^ 2)) ℂ := Matrix.of fun r col ↦ (normalMat2D p r col : ℂ) -
  if col = sideGridIdx2D p ((sidePanelEquiv2D p).symm r).1 ((sidePanelEquiv2D p).symm r).2
  then Complex.I * (η : ℂ) else 0
theorem outgoingImpedanceMat2D_def (p : ℕ) (η : ℝ) : outgoingImpedanceMat2D p η =
    Matrix.of fun r col ↦ (normalMat2D p r col : ℂ) -
      if col = sideGridIdx2D p ((sidePanelEquiv2D p).symm r).1 ((sidePanelEquiv2D p).symm r).2
      then Complex.I * (η : ℂ) else 0 := rfl
@[simp, grind =] theorem outgoingImpedanceMat2D_apply (p : ℕ) (η : ℝ) (r : Fin (4 * p))
    (col : Fin (p ^ 2)) : outgoingImpedanceMat2D p η r col = (normalMat2D p r col : ℂ) -
      if col = sideGridIdx2D p ((sidePanelEquiv2D p).symm r).1 ((sidePanelEquiv2D p).symm r).2
      then Complex.I * (η : ℂ) else 0 := rfl

/-- Incoming impedance operator `G = \tilde{N} + i η I` (`(4 * p - 4) × (p ^ 2)`). -/
noncomputable def incomingImpedanceMat2D (p : ℕ) (η : ℝ) :
    Matrix (Fin (4 * p - 4)) (Fin (p ^ 2)) ℂ := Matrix.of fun idx col ↦
  (normalMatNoCorners2D p idx col : ℂ) + if col = bdryIdx2D p idx then Complex.I * (η : ℂ) else 0
theorem incomingImpedanceMat2D_def (p : ℕ) (η : ℝ) : incomingImpedanceMat2D p η =
    Matrix.of fun idx col ↦ (normalMatNoCorners2D p idx col : ℂ) +
      if col = bdryIdx2D p idx then Complex.I * (η : ℂ) else 0 := rfl
@[simp, grind =] theorem incomingImpedanceMat2D_apply (p : ℕ) (η : ℝ) (idx : Fin (4 * p - 4))
    (col : Fin (p ^ 2)) : incomingImpedanceMat2D p η idx col =
      (normalMatNoCorners2D p idx col : ℂ) +
        if col = bdryIdx2D p idx then Complex.I * (η : ℂ) else 0 := rfl

private lemma sideGridIdx2D_sideToFullRow2D (p : ℕ) (idx : Fin (4 * p - 4)) :
    sideGridIdx2D p ((sidePanelEquiv2D p).symm (sideToFullRow2D p idx)).1
        ((sidePanelEquiv2D p).symm (sideToFullRow2D p idx)).2 = bdryIdx2D p idx := by
  rw [sideToFullRow2D_apply, Equiv.symm_apply_apply, bdryIdx2D_apply]
  congr 1

/-- Impedance sum identity: `(H)_{side} + G = 2 \tilde{N}`. -/
theorem outgoing_add_incoming_submatrix (p : ℕ) (η : ℝ) :
    (outgoingImpedanceMat2D p η).submatrix (sideToFullRow2D p) id + incomingImpedanceMat2D p η =
      (2 : ℂ) • (normalMatNoCorners2D p).map Complex.ofReal := by
  ext idx col
  simp only [Matrix.add_apply, Matrix.submatrix_apply, id_eq, outgoingImpedanceMat2D_apply,
    incomingImpedanceMat2D_apply, normalMatNoCorners2D_apply, sideGridIdx2D_sideToFullRow2D,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Impedance difference identity: `G - (H)_{side}` equals `2 i η` on boundary diagonal entries. -/
theorem incoming_sub_outgoing_submatrix (p : ℕ) (η : ℝ) :
    incomingImpedanceMat2D p η - (outgoingImpedanceMat2D p η).submatrix (sideToFullRow2D p) id =
      Matrix.of fun idx col ↦ if col = bdryIdx2D p idx then 2 * Complex.I * (η : ℂ) else 0 := by
  ext idx col
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, id_eq, incomingImpedanceMat2D_apply,
    outgoingImpedanceMat2D_apply, normalMatNoCorners2D_apply, sideGridIdx2D_sideToFullRow2D,
    Matrix.of_apply]
  split_ifs <;> ring

/-- Vector-action impedance sum identity: `(H u)_{side} + (G u) = 2 \tilde{N} u`. -/
theorem outgoing_add_incoming_mulVec (p : ℕ) (η : ℝ) (u : Fin (p ^ 2) → ℂ)
    (idx : Fin (4 * p - 4)) : (outgoingImpedanceMat2D p η *ᵥ u) (sideToFullRow2D p idx) +
      (incomingImpedanceMat2D p η *ᵥ u) idx =
    2 * ((normalMatNoCorners2D p).map Complex.ofReal *ᵥ u) idx := by
  have h := congrFun (congrArg (· *ᵥ u) (outgoing_add_incoming_submatrix p η)) idx
  rw [Matrix.add_mulVec, Pi.add_apply] at h
  have hsub : ((outgoingImpedanceMat2D p η).submatrix (sideToFullRow2D p) id *ᵥ u) idx =
      (outgoingImpedanceMat2D p η *ᵥ u) (sideToFullRow2D p idx) := rfl
  rw [hsub] at h
  rw [h, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Vector-action impedance difference identity: `(G u) - (H u)_{side} = 2 i η u|_{I_e}`. -/
theorem incoming_sub_outgoing_mulVec (p : ℕ) (η : ℝ) (u : Fin (p ^ 2) → ℂ)
    (idx : Fin (4 * p - 4)) : (incomingImpedanceMat2D p η *ᵥ u) idx -
      (outgoingImpedanceMat2D p η *ᵥ u) (sideToFullRow2D p idx) =
    2 * Complex.I * (η : ℂ) * u (bdryIdx2D p idx) := by
  have h := congrFun (congrArg (· *ᵥ u) (incoming_sub_outgoing_submatrix p η)) idx
  rw [Matrix.sub_mulVec, Pi.sub_apply] at h
  have hsub : ((outgoingImpedanceMat2D p η).submatrix (sideToFullRow2D p) id *ᵥ u) idx =
      (outgoingImpedanceMat2D p η *ᵥ u) (sideToFullRow2D p idx) := rfl
  rw [hsub] at h
  rw [h, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Cardinality of filtered boundary indices in 3D. -/
theorem card_filter_isBoundaryIdx3D (p : ℕ) :
    (Finset.univ.filter (IsBoundaryIdx3D p)).card = p ^ 3 - (p - 2) ^ 3 := by
  rw [← Fintype.card_subtype]
  by_cases hp2 : 2 ≤ p
  · exact card_boundaryIdx3D hp2
  · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> decide

/-- Boundary grid index map in 3D sending `Fin (p ^ 3 - (p - 2) ^ 3)` into `Fin (p ^ 3)`. -/
noncomputable def bdryIdx3D (p : ℕ) : Fin (p ^ 3 - (p - 2) ^ 3) → Fin (p ^ 3) :=
  (Finset.univ.filter (IsBoundaryIdx3D p)).orderEmbOfFin (card_filter_isBoundaryIdx3D p)
theorem bdryIdx3D_def (p : ℕ) : bdryIdx3D p =
    (Finset.univ.filter (IsBoundaryIdx3D p)).orderEmbOfFin (card_filter_isBoundaryIdx3D p) := rfl
@[simp, grind =] theorem bdryIdx3D_apply (p : ℕ) (row : Fin (p ^ 3 - (p - 2) ^ 3)) :
    bdryIdx3D p row = (Finset.univ.filter (IsBoundaryIdx3D p)).orderEmbOfFin
      (card_filter_isBoundaryIdx3D p) row := rfl

/-- Boundary 3D CGL indices satisfy `IsBoundaryIdx3D`. -/
theorem bdryIdx3D_isBoundary (p : ℕ) (row : Fin (p ^ 3 - (p - 2) ^ 3)) :
    IsBoundaryIdx3D p (bdryIdx3D p row) :=
  (Finset.mem_filter.mp ((Finset.univ.filter (IsBoundaryIdx3D p)).orderEmbOfFin_mem
    (card_filter_isBoundaryIdx3D p) row)).2

/-- Injectivity of the 3D boundary grid index map. -/
theorem bdryIdx3D_injective (p : ℕ) : Function.Injective (bdryIdx3D p) :=
  ((Finset.univ.filter (IsBoundaryIdx3D p)).orderEmbOfFin
    (card_filter_isBoundaryIdx3D p)).injective

/-- Equivalence decomposing the 3D `p × p × p` CGL grid (`2 ≤ p`) into `p ^ 3 - (p - 2) ^ 3`
boundary points and `(p - 2) ^ 3` interior points. -/
noncomputable def splitEquiv3D {p : ℕ} (hp : 2 ≤ p) :
    Fin (p ^ 3 - (p - 2) ^ 3) ⊕ Fin ((p - 2) ^ 3) ≃ Fin (p ^ 3) :=
  Equiv.ofBijective (Sum.elim (bdryIdx3D p) (intIdx3D p))
    (bijective_sum_elim_of_disjoint (IsBoundaryIdx3D p) (bdryIdx3D_injective p)
      (intIdx3D_injective p) (bdryIdx3D_isBoundary p) (intIdx3D_not_isBoundary p) (by
        simp only [Fintype.card_fin]
        have hle : (p - 2) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3; omega))
theorem splitEquiv3D_def {p : ℕ} (hp : 2 ≤ p) :
    ⇑(splitEquiv3D hp) = Sum.elim (bdryIdx3D p) (intIdx3D p) := rfl
@[simp, grind =] theorem splitEquiv3D_apply {p : ℕ} (hp : 2 ≤ p)
    (x : Fin (p ^ 3 - (p - 2) ^ 3) ⊕ Fin ((p - 2) ^ 3)) :
    splitEquiv3D hp x = Sum.elim (bdryIdx3D p) (intIdx3D p) x := rfl

/-- Grid index of `(u, v)` on face `f : Fin 6` of a 3D `p × p × p` leaf. -/
def faceGridIdx3D (p : ℕ) (f : Fin 6) (u v : Fin p) : Fin (p ^ 3) :=
  match f with
  | ⟨0, _⟩ => gridEquiv3D p ((⟨0, u.pos⟩, u), v)
  | ⟨1, _⟩ => gridEquiv3D p ((⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩, u), v)
  | ⟨2, _⟩ => gridEquiv3D p ((u, ⟨0, u.pos⟩), v)
  | ⟨3, _⟩ => gridEquiv3D p ((u, ⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩), v)
  | ⟨4, _⟩ => gridEquiv3D p ((u, v), ⟨0, u.pos⟩)
  | ⟨5, _⟩ => gridEquiv3D p ((u, v), ⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩)
theorem faceGridIdx3D_def (p : ℕ) (f : Fin 6) (u v : Fin p) :
    faceGridIdx3D p f u v = match f with
      | ⟨0, _⟩ => gridEquiv3D p ((⟨0, u.pos⟩, u), v)
      | ⟨1, _⟩ => gridEquiv3D p ((⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩, u), v)
      | ⟨2, _⟩ => gridEquiv3D p ((u, ⟨0, u.pos⟩), v)
      | ⟨3, _⟩ => gridEquiv3D p ((u, ⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩), v)
      | ⟨4, _⟩ => gridEquiv3D p ((u, v), ⟨0, u.pos⟩)
      | ⟨5, _⟩ => gridEquiv3D p ((u, v), ⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩) := rfl
@[simp, grind =] theorem faceGridIdx3D_apply (p : ℕ) (f : Fin 6) (u v : Fin p) :
    faceGridIdx3D p f u v = match f with
      | ⟨0, _⟩ => gridEquiv3D p ((⟨0, u.pos⟩, u), v)
      | ⟨1, _⟩ => gridEquiv3D p ((⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩, u), v)
      | ⟨2, _⟩ => gridEquiv3D p ((u, ⟨0, u.pos⟩), v)
      | ⟨3, _⟩ => gridEquiv3D p ((u, ⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩), v)
      | ⟨4, _⟩ => gridEquiv3D p ((u, v), ⟨0, u.pos⟩)
      | ⟨5, _⟩ => gridEquiv3D p ((u, v), ⟨p - 1, Nat.sub_lt u.pos zero_lt_one⟩) := rfl

/-- Set of face-local coordinate pairs `(f, (u, v))` incident to 3D grid index `idx`. -/
def adjoiningFaces3D (p : ℕ) (idx : Fin (p ^ 3)) : Finset (Fin 6 × (Fin p × Fin p)) :=
  Finset.univ.filter fun fuv ↦ faceGridIdx3D p fuv.1 fuv.2.1 fuv.2.2 = idx
theorem adjoiningFaces3D_def (p : ℕ) (idx : Fin (p ^ 3)) : adjoiningFaces3D p idx =
    Finset.univ.filter fun fuv ↦ faceGridIdx3D p fuv.1 fuv.2.1 fuv.2.2 = idx := rfl
@[simp, grind =] theorem adjoiningFaces3D_mem (p : ℕ) (idx : Fin (p ^ 3))
    (fuv : Fin 6 × (Fin p × Fin p)) :
    fuv ∈ adjoiningFaces3D p idx ↔ faceGridIdx3D p fuv.1 fuv.2.1 fuv.2.2 = idx := by
  simp [adjoiningFaces3D]

private lemma adjoiningFaces3D_nonempty {p : ℕ} {idx : Fin (p ^ 3)} (h : IsBoundaryIdx3D p idx) :
    (adjoiningFaces3D p idx).Nonempty := by
  rcases hidx : (gridEquiv3D p).symm idx with ⟨⟨i, j⟩, k⟩
  have happ : gridEquiv3D p ((i, j), k) = idx := hidx ▸ (gridEquiv3D p).apply_symm_apply idx
  rw [IsBoundaryIdx3D_iff, hidx] at h
  rcases h with hi0 | hip | hj0 | hjp | hk0 | hkp
  · refine ⟨(⟨0, by omega⟩, (j, k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [faceGridIdx3D_apply, show (⟨0, j.pos⟩ : Fin p) = i from Fin.ext hi0.symm] using happ
  · refine ⟨(⟨1, by omega⟩, (j, k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [faceGridIdx3D_apply,
      show (⟨p - 1, Nat.sub_lt j.pos zero_lt_one⟩ : Fin p) = i from Fin.ext hip.symm] using happ
  · refine ⟨(⟨2, by omega⟩, (i, k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [faceGridIdx3D_apply, show (⟨0, i.pos⟩ : Fin p) = j from Fin.ext hj0.symm] using happ
  · refine ⟨(⟨3, by omega⟩, (i, k)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [faceGridIdx3D_apply,
      show (⟨p - 1, Nat.sub_lt i.pos zero_lt_one⟩ : Fin p) = j from Fin.ext hjp.symm] using happ
  · refine ⟨(⟨4, by omega⟩, (i, j)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [faceGridIdx3D_apply, show (⟨0, i.pos⟩ : Fin p) = k from Fin.ext hk0.symm] using happ
  · refine ⟨(⟨5, by omega⟩, (i, j)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [faceGridIdx3D_apply,
      show (⟨p - 1, Nat.sub_lt i.pos zero_lt_one⟩ : Fin p) = k from Fin.ext hkp.symm] using happ

/-- Assembled 3D DtN boundary interpolation operator `P` (`(p ^ 3 - (p - 2) ^ 3) × (6 * q ^ 2)`),
averaging 3 adjoining panels at corners and 2 adjoining panels along edges. -/
noncomputable def dtnInterpP3D (p q : ℕ) :
    Matrix (Fin (p ^ 3 - (p - 2) ^ 3)) (Fin (6 * q ^ 2)) ℝ :=
  Matrix.of fun row col ↦
    let idx := bdryIdx3D p row; let fab := (panelEquiv3D q).symm col
    ((adjoiningFaces3D p idx).card : ℝ)⁻¹ * ∑ uv : Fin p × Fin p,
      if faceGridIdx3D p fab.1 uv.1 uv.2 = idx then
        glToCgl1D p q uv.1 fab.2.1 * glToCgl1D p q uv.2 fab.2.2 else 0
theorem dtnInterpP3D_def (p q : ℕ) : dtnInterpP3D p q = Matrix.of fun row col ↦
    let idx := bdryIdx3D p row; let fab := (panelEquiv3D q).symm col
    ((adjoiningFaces3D p idx).card : ℝ)⁻¹ * ∑ uv : Fin p × Fin p,
      if faceGridIdx3D p fab.1 uv.1 uv.2 = idx then
        glToCgl1D p q uv.1 fab.2.1 * glToCgl1D p q uv.2 fab.2.2 else 0 := rfl
@[simp, grind =] theorem dtnInterpP3D_apply (p q : ℕ)
    (row : Fin (p ^ 3 - (p - 2) ^ 3)) (col : Fin (6 * q ^ 2)) : dtnInterpP3D p q row col =
      ((adjoiningFaces3D p (bdryIdx3D p row)).card : ℝ)⁻¹ * ∑ uv : Fin p × Fin p,
        if faceGridIdx3D p ((panelEquiv3D q).symm col).1 uv.1 uv.2 = bdryIdx3D p row then
          glToCgl1D p q uv.1 ((panelEquiv3D q).symm col).2.1 *
            glToCgl1D p q uv.2 ((panelEquiv3D q).symm col).2.2 else 0 := rfl

/-- Constant preservation for `dtnInterpP3D`: for `1 ≤ q`, `dtnInterpP3D p q *ᵥ 1 = 1`. -/
theorem dtnInterpP3D_mulVec_one (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    dtnInterpP3D p q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext row; set idx := bdryIdx3D p row
  have hne : ((adjoiningFaces3D p idx).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (adjoiningFaces3D_nonempty (bdryIdx3D_isBoundary p row)).card_pos.ne'
  simp only [Matrix.mulVec, dotProduct, mul_one]; rw [← Equiv.sum_comp (panelEquiv3D q)]
  simp only [Equiv.symm_apply_apply, dtnInterpP3D_apply, ← Finset.mul_sum]
  have hrow : ∀ r : Fin p, ∑ m : Fin q, glToCgl1D p q r m = 1 := fun r ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (glToCgl1D_mulVec_one p hq) r
  have hsum :
      ∑ fab : Fin 6 × (Fin q × Fin q), ∑ uv : Fin p × Fin p,
          (if faceGridIdx3D p fab.1 uv.1 uv.2 = idx then
            glToCgl1D p q uv.1 fab.2.1 * glToCgl1D p q uv.2 fab.2.2
          else 0) = ((adjoiningFaces3D p idx).card : ℝ) := by
    have hsum_uv : ∀ uv : Fin p × Fin p,
        ∑ fab : Fin 6 × (Fin q × Fin q),
          (if faceGridIdx3D p fab.1 uv.1 uv.2 = idx then
            glToCgl1D p q uv.1 fab.2.1 * glToCgl1D p q uv.2 fab.2.2 else 0) =
        ∑ f : Fin 6, if faceGridIdx3D p f uv.1 uv.2 = idx then 1 else 0 := fun uv ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Fintype.sum_prod_type]
      split_ifs
      · simp_rw [← Finset.mul_sum, hrow, mul_one, hrow]
      · simp
    rw [Finset.sum_comm]
    simp_rw [hsum_uv]
    rw [Finset.sum_comm, adjoiningFaces3D_def, Finset.card_filter, Nat.cast_sum,
      Fintype.sum_prod_type]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum, inv_mul_cancel₀ hne]

/-- Entrywise outward normal derivative on face `f : Fin 6` of a 3D `p × p × p` leaf. -/
noncomputable def faceNormal3D (p : ℕ) (f : Fin 6) (u v : Fin p) (col : Fin (p ^ 3)) : ℝ :=
  match f with
  | ⟨0, _⟩ => -(diffX3D p) (faceGridIdx3D p ⟨0, by omega⟩ u v) col
  | ⟨1, _⟩ => (diffX3D p) (faceGridIdx3D p ⟨1, by omega⟩ u v) col
  | ⟨2, _⟩ => -(diffY3D p) (faceGridIdx3D p ⟨2, by omega⟩ u v) col
  | ⟨3, _⟩ => (diffY3D p) (faceGridIdx3D p ⟨3, by omega⟩ u v) col
  | ⟨4, _⟩ => -(diffZ3D p) (faceGridIdx3D p ⟨4, by omega⟩ u v) col
  | ⟨5, _⟩ => (diffZ3D p) (faceGridIdx3D p ⟨5, by omega⟩ u v) col
theorem faceNormal3D_def (p : ℕ) (f : Fin 6) (u v : Fin p) (col : Fin (p ^ 3)) :
    faceNormal3D p f u v col = match f with
      | ⟨0, _⟩ => -(diffX3D p) (faceGridIdx3D p ⟨0, by omega⟩ u v) col
      | ⟨1, _⟩ => (diffX3D p) (faceGridIdx3D p ⟨1, by omega⟩ u v) col
      | ⟨2, _⟩ => -(diffY3D p) (faceGridIdx3D p ⟨2, by omega⟩ u v) col
      | ⟨3, _⟩ => (diffY3D p) (faceGridIdx3D p ⟨3, by omega⟩ u v) col
      | ⟨4, _⟩ => -(diffZ3D p) (faceGridIdx3D p ⟨4, by omega⟩ u v) col
      | ⟨5, _⟩ => (diffZ3D p) (faceGridIdx3D p ⟨5, by omega⟩ u v) col := rfl
@[simp, grind =] theorem faceNormal3D_apply (p : ℕ) (f : Fin 6) (u v : Fin p)
    (col : Fin (p ^ 3)) : faceNormal3D p f u v col = match f with
      | ⟨0, _⟩ => -(diffX3D p) (faceGridIdx3D p ⟨0, by omega⟩ u v) col
      | ⟨1, _⟩ => (diffX3D p) (faceGridIdx3D p ⟨1, by omega⟩ u v) col
      | ⟨2, _⟩ => -(diffY3D p) (faceGridIdx3D p ⟨2, by omega⟩ u v) col
      | ⟨3, _⟩ => (diffY3D p) (faceGridIdx3D p ⟨3, by omega⟩ u v) col
      | ⟨4, _⟩ => -(diffZ3D p) (faceGridIdx3D p ⟨4, by omega⟩ u v) col
      | ⟨5, _⟩ => (diffZ3D p) (faceGridIdx3D p ⟨5, by omega⟩ u v) col := rfl

/-- Outward normal derivative operator on the 6 faces of a 3D `p × p × p` leaf. -/
noncomputable def normalMat3D (p : ℕ) : Matrix (Fin (6 * p ^ 2)) (Fin (p ^ 3)) ℝ :=
  Matrix.of fun r col ↦
    let fuv := (panelEquiv3D p).symm r; faceNormal3D p fuv.1 fuv.2.1 fuv.2.2 col
theorem normalMat3D_def (p : ℕ) : normalMat3D p = Matrix.of fun r col ↦
    let fuv := (panelEquiv3D p).symm r; faceNormal3D p fuv.1 fuv.2.1 fuv.2.2 col := rfl
@[simp, grind =] theorem normalMat3D_apply (p : ℕ) (r : Fin (6 * p ^ 2)) (col : Fin (p ^ 3)) :
    normalMat3D p r col =
      faceNormal3D p ((panelEquiv3D p).symm r).1 ((panelEquiv3D p).symm r).2.1
        ((panelEquiv3D p).symm r).2.2 col := rfl

private lemma normalMat3D_mulVec_one {p : ℕ} (hp : 1 ≤ p) :
    normalMat3D p *ᵥ (fun _ ↦ 1) = 0 := by
  ext r
  have hx : ∀ a, ∑ c, diffX3D p a c = 0 := fun a ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (diffX3D_mulVec_one hp) a
  have hy : ∀ a, ∑ c, diffY3D p a c = 0 := fun a ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (diffY3D_mulVec_one hp) a
  have hz : ∀ a, ∑ c, diffZ3D p a c = 0 := fun a ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (diffZ3D_mulVec_one hp) a
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rcases h : (panelEquiv3D p).symm r with ⟨⟨f, hf⟩, u, v⟩
  simp only [normalMat3D_apply, faceNormal3D_apply, h]
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Finset.sum_neg_distrib, hx]; simp
  · exact hx _
  · rw [Finset.sum_neg_distrib, hy]; simp
  · exact hy _
  · rw [Finset.sum_neg_distrib, hz]; simp
  · exact hz _

/-- Block-diagonal face Chebyshev-to-Gauss interpolation matrix (`(6 * q ^ 2) × (6 * p ^ 2)`). -/
noncomputable def faceCglToGl3D (p q : ℕ) : Matrix (Fin (6 * q ^ 2)) (Fin (6 * p ^ 2)) ℝ :=
  Matrix.of fun r c ↦
    let fab := (panelEquiv3D q).symm r; let fuv := (panelEquiv3D p).symm c
    if fab.1 = fuv.1 then cglToGl1D p q fab.2.1 fuv.2.1 * cglToGl1D p q fab.2.2 fuv.2.2 else 0
theorem faceCglToGl3D_def (p q : ℕ) : faceCglToGl3D p q = Matrix.of fun r c ↦
    let fab := (panelEquiv3D q).symm r; let fuv := (panelEquiv3D p).symm c
    if fab.1 = fuv.1 then cglToGl1D p q fab.2.1 fuv.2.1 * cglToGl1D p q fab.2.2 fuv.2.2 else 0 :=
  rfl
@[simp, grind =] theorem faceCglToGl3D_apply (p q : ℕ)
    (r : Fin (6 * q ^ 2)) (c : Fin (6 * p ^ 2)) : faceCglToGl3D p q r c =
    let fab := (panelEquiv3D q).symm r; let fuv := (panelEquiv3D p).symm c
    if fab.1 = fuv.1 then cglToGl1D p q fab.2.1 fuv.2.1 * cglToGl1D p q fab.2.2 fuv.2.2 else 0 :=
  rfl

/-- Assembled 3D DtN normal-derivative-to-Gauss operator `Q` of shape `(6 * q ^ 2) × (p ^ 3)`. -/
noncomputable def dtnDiffQ3D (p q : ℕ) : Matrix (Fin (6 * q ^ 2)) (Fin (p ^ 3)) ℝ :=
  faceCglToGl3D p q * normalMat3D p
theorem dtnDiffQ3D_def (p q : ℕ) : dtnDiffQ3D p q = faceCglToGl3D p q * normalMat3D p := rfl
@[simp, grind =] theorem dtnDiffQ3D_apply (p q : ℕ) (r : Fin (6 * q ^ 2)) (c : Fin (p ^ 3)) :
    dtnDiffQ3D p q r c = (faceCglToGl3D p q * normalMat3D p) r c := rfl

/-- Constant annihilation for `dtnDiffQ3D`: for `1 ≤ p`, `dtnDiffQ3D p q *ᵥ 1 = 0`. -/
theorem dtnDiffQ3D_mulVec_one {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    dtnDiffQ3D p q *ᵥ (fun _ ↦ 1) = 0 := by
  rw [dtnDiffQ3D_def, ← Matrix.mulVec_mulVec, normalMat3D_mulVec_one hp, Matrix.mulVec_zero]

/-! ### Section 2: General Local Solve Operators and Fundamental Local BVP Theorems -/

section LocalSolve

variable {𝕜 : Type*} {ι ιE ιI ιB ιOut ιSides : Type*}

/-- ItI local bordering matrix `B = [G ; L(I_i, :)]`. -/
def itiLocalB (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) :
    Matrix (ιE ⊕ ιI) ι 𝕜 := Matrix.of (Sum.elim G (L.submatrix (e ∘ Sum.inr) id))
theorem itiLocalB_def (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) :
    itiLocalB e G L = Matrix.of (Sum.elim G (L.submatrix (e ∘ Sum.inr) id)) := rfl
@[simp, grind =] theorem itiLocalB_apply (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (r : ιE ⊕ ιI) (c : ι) :
    itiLocalB e G L r c = Sum.elim G (L.submatrix (e ∘ Sum.inr) id) r c := rfl

variable [CommRing 𝕜]

/-- DtN local homogeneous solution map `Y = [I ; -L_{II}⁻¹ L_{IE}] P`. -/
noncomputable def dtnLocalY [Fintype ιE] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) : Matrix ι ιB 𝕜 :=
  Matrix.of fun r c ↦ match e.symm r with
    | Sum.inl j => P j c
    | Sum.inr i => (-((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
        L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) * P)) i c
theorem dtnLocalY_def [Fintype ιE] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) : dtnLocalY e L P =
    Matrix.of fun r c ↦ match e.symm r with
      | Sum.inl j => P j c
      | Sum.inr i => (-((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
          L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) * P)) i c := rfl
@[simp, grind =] theorem dtnLocalY_apply [Fintype ιE] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) (r : ι) (c : ιB) :
    dtnLocalY e L P r c = match e.symm r with
      | Sum.inl j => P j c
      | Sum.inr i => (-((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
          L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) * P)) i c := rfl

/-- DtN local particular solution vector `v = [0 ; L_{II}⁻¹ f_I]` (using `+` sign). -/
noncomputable def dtnLocalV [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) : ι → 𝕜 :=
  fun r ↦ match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => ((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *ᵥ f_I) i
theorem dtnLocalV_def [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) : dtnLocalV e L f_I = fun r ↦
    match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => ((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *ᵥ f_I) i := rfl
@[simp, grind =] theorem dtnLocalV_apply [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) (r : ι) : dtnLocalV e L f_I r =
    match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => ((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *ᵥ f_I) i := rfl

/-- Literal minus-sign particular solution vector `v_lit = [0 ; -L_{II}⁻¹ f_I]` as written in
Algorithm 7 (`eqn:dev_v_DtN`) of `appendix_2D_DtN.tex`. -/
noncomputable def dtnLocalVLiteral [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) : ι → 𝕜 :=
  fun r ↦ match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => -((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *ᵥ f_I) i
theorem dtnLocalVLiteral_def [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) : dtnLocalVLiteral e L f_I = fun r ↦
    match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => -((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *ᵥ f_I) i := rfl
@[simp, grind =] theorem dtnLocalVLiteral_apply [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) (r : ι) : dtnLocalVLiteral e L f_I r =
    match e.symm r with
    | Sum.inl _ => 0
    | Sum.inr i => -((L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *ᵥ f_I) i := rfl

/-- `dtnLocalVLiteral e L f_I` equals `dtnLocalV e L (-f_I)`. -/
theorem dtnLocalVLiteral_eq_dtnLocalV_neg [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) :
    dtnLocalVLiteral e L f_I = dtnLocalV e L (-f_I) := by
  ext r; simp only [dtnLocalVLiteral_apply, dtnLocalV_apply]
  cases e.symm r with
  | inl _ => rfl
  | inr i => rw [Matrix.mulVec_neg]; rfl

/-- DtN local Poincaré--Steklov matrix `T = Q Y`. -/
noncomputable def dtnLocalT [Fintype ι] [Fintype ιE] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ι 𝕜) :
    Matrix ιOut ιB 𝕜 := Q * dtnLocalY e L P
theorem dtnLocalT_def [Fintype ι] [Fintype ιE] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ι 𝕜) :
    dtnLocalT e L P Q = Q * dtnLocalY e L P := rfl
@[simp, grind =] theorem dtnLocalT_apply [Fintype ι] [Fintype ιE] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ι 𝕜)
    (r : ιOut) (c : ιB) : dtnLocalT e L P Q r c = (Q * dtnLocalY e L P) r c := rfl

/-- DtN local outgoing particular boundary vector `h = Q v`. -/
noncomputable def dtnLocalH [Fintype ι] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (Q : Matrix ιOut ι 𝕜) (f_I : ιI → 𝕜) : ιOut → 𝕜 :=
  Q *ᵥ dtnLocalV e L f_I
theorem dtnLocalH_def [Fintype ι] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (Q : Matrix ιOut ι 𝕜) (f_I : ιI → 𝕜) :
    dtnLocalH e L Q f_I = Q *ᵥ dtnLocalV e L f_I := rfl
@[simp, grind =] theorem dtnLocalH_apply [Fintype ι] [Fintype ιI] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (Q : Matrix ιOut ι 𝕜) (f_I : ιI → 𝕜) (r : ιOut) :
    dtnLocalH e L Q f_I r = (Q *ᵥ dtnLocalV e L f_I) r := rfl

/-- DtN local boundary collocation identity: `(Y g + v)|_{I_e} = P g`. -/
theorem dtnLocalSolve_boundary_eq [Fintype ιE] [Fintype ιI] [Fintype ιB] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) (g : ιB → 𝕜) (f_I : ιI → 𝕜) :
    (dtnLocalY e L P *ᵥ g + dtnLocalV e L f_I) ∘ (e ∘ Sum.inl) = P *ᵥ g := by
  ext j
  simp only [Function.comp_apply, Pi.add_apply, dtnLocalY_apply, dtnLocalV_apply,
    Equiv.symm_apply_apply, add_zero, Matrix.mulVec, dotProduct]

/-- DtN local interior collocation identity: for invertible `L_{II}`,
`L_{II} u_I + L_{IE} (P g) = f_I` where `u = Y g + v`. -/
theorem dtnLocalSolve_interior_eq [Fintype ιE] [Fintype ιI] [Fintype ιB] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜)
    (hL : IsUnit (L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))
    (P : Matrix ιE ιB 𝕜) (g : ιB → 𝕜) (f_I : ιI → 𝕜) :
    L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) *ᵥ
        ((dtnLocalY e L P *ᵥ g + dtnLocalV e L f_I) ∘ (e ∘ Sum.inr)) +
      L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) *ᵥ (P *ᵥ g) = f_I := by
  set L_II := L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  set L_IE := L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  have hmul : L_II * L_II⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hL)
  have huI : (dtnLocalY e L P *ᵥ g + dtnLocalV e L f_I) ∘ (e ∘ Sum.inr) =
      -(L_II⁻¹ *ᵥ (L_IE *ᵥ (P *ᵥ g))) + L_II⁻¹ *ᵥ f_I := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; ext i
    simp [L_II, L_IE, Matrix.mulVec, dotProduct]
  have h1 : L_II *ᵥ (L_II⁻¹ *ᵥ (L_IE *ᵥ (P *ᵥ g))) = L_IE *ᵥ (P *ᵥ g) := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have h2 : L_II *ᵥ (L_II⁻¹ *ᵥ f_I) = f_I := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [huI, Matrix.mulVec_add, Matrix.mulVec_neg, h1, h2, neg_add_cancel_comm]

/-- Full interior-row DtN collocation identity: `L(I_i, :) (Y g + v) = f_I`. -/
theorem dtnLocalSolve_collocation_eq [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιB]
    [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜)
    (hL : IsUnit (L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))
    (P : Matrix ιE ιB 𝕜) (g : ιB → 𝕜) (f_I : ιI → 𝕜) :
    L.submatrix (e ∘ Sum.inr) id *ᵥ (dtnLocalY e L P *ᵥ g + dtnLocalV e L f_I) = f_I := by
  have hint := dtnLocalSolve_interior_eq e L hL P g f_I
  have hbdry := dtnLocalSolve_boundary_eq e L P g f_I
  ext i
  have hi := congrFun hint i
  have hb := fun x ↦ congrFun hbdry x
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Function.comp_apply] at hi hb ⊢
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, add_comm]
  simp_rw [hb]; exact hi

/-- With the literal minus sign `dtnLocalVLiteral` from Algorithm 7 (`eqn:dev_v_DtN`),
`u_lit = Y g + v_lit` satisfies `L(I_i, :) u_lit = -f_I` (negated interior source). -/
theorem dtnLocalSolve_literal_collocation_eq_neg [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιB]
    [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜)
    (hL : IsUnit (L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))
    (P : Matrix ιE ιB 𝕜) (g : ιB → 𝕜) (f_I : ιI → 𝕜) :
    L.submatrix (e ∘ Sum.inr) id *ᵥ
      (dtnLocalY e L P *ᵥ g + dtnLocalVLiteral e L f_I) = -f_I := by
  rw [dtnLocalVLiteral_eq_dtnLocalV_neg]
  exact dtnLocalSolve_collocation_eq e L hL P g (-f_I)

/-- **General Refutation of the Literal Algorithm 7 Sign (`eqn:dev_v_DtN`)**:
Over any characteristic-zero domain `𝕜`, whenever `L_{II}` is invertible and `f_I ≠ 0`,
`u_lit = Y g + v_lit` fails to satisfy `L(I_i, :) u_lit = f_I` for every boundary vector `g`. -/
theorem dtnLocalSolve_literal_collocation_ne [NoZeroDivisors 𝕜] [CharZero 𝕜] [Fintype ι]
    [Fintype ιE] [Fintype ιI] [Fintype ιB] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜)
    (hL : IsUnit (L.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))
    (P : Matrix ιE ιB 𝕜) (g : ιB → 𝕜) {f_I : ιI → 𝕜} (hf : f_I ≠ 0) :
    L.submatrix (e ∘ Sum.inr) id *ᵥ
      (dtnLocalY e L P *ᵥ g + dtnLocalVLiteral e L f_I) ≠ f_I := by
  rw [dtnLocalSolve_literal_collocation_eq_neg e L hL P g f_I]
  intro hEq
  apply hf
  ext i
  rw [Pi.zero_apply]
  have hi : -f_I i = f_I i := congrFun hEq i
  have h2 : (2 : 𝕜) * f_I i = 0 := by linear_combination hi.symm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- DtN outgoing flux identity: `Q (Y g + v) = T g + h`. -/
theorem dtnLocalSolve_outgoing_eq [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιB]
    [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (L : Matrix ι ι 𝕜)
    (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ι 𝕜) (g : ιB → 𝕜) (f_I : ιI → 𝕜) :
    Q *ᵥ (dtnLocalY e L P *ᵥ g + dtnLocalV e L f_I) =
      dtnLocalT e L P Q *ᵥ g + dtnLocalH e L Q f_I := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; rfl

/-- Inverse of the bordered ItI matrix `B` reindexed to `Matrix ι (ιE ⊕ ιI) 𝕜`. -/
noncomputable def itiLocalBInv [Fintype ιE] [Fintype ιI] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) : Matrix ι (ιE ⊕ ιI) 𝕜 :=
  ((itiLocalB e G L).submatrix id e)⁻¹.submatrix e.symm id
theorem itiLocalBInv_def [Fintype ιE] [Fintype ιI] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) :
    itiLocalBInv e G L = ((itiLocalB e G L).submatrix id e)⁻¹.submatrix e.symm id := rfl
@[simp, grind =] theorem itiLocalBInv_apply [Fintype ιE] [Fintype ιI] [DecidableEq ιE]
    [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (r : ι) (c : ιE ⊕ ιI) :
    itiLocalBInv e G L r c = ((itiLocalB e G L).submatrix id e)⁻¹ (e.symm r) c := rfl

/-- ItI local homogeneous solution map `Y = B⁻¹(:, I_e) P`. -/
noncomputable def itiLocalY [Fintype ιE] [Fintype ιI] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) :
    Matrix ι ιB 𝕜 := (itiLocalBInv e G L).submatrix id Sum.inl * P
theorem itiLocalY_def [Fintype ιE] [Fintype ιI] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜) :
    itiLocalY e G L P = (itiLocalBInv e G L).submatrix id Sum.inl * P := rfl
@[simp, grind =] theorem itiLocalY_apply [Fintype ιE] [Fintype ιI] [DecidableEq ιE]
    [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) (P : Matrix ιE ιB 𝕜)
    (r : ι) (c : ιB) :
    itiLocalY e G L P r c = ((itiLocalBInv e G L).submatrix id Sum.inl * P) r c := rfl

/-- ItI local particular solution vector `v = B⁻¹(:, I_i) f_I`. -/
noncomputable def itiLocalV [Fintype ιE] [Fintype ιI] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) : ι → 𝕜 :=
  (itiLocalBInv e G L).submatrix id Sum.inr *ᵥ f_I
theorem itiLocalV_def [Fintype ιE] [Fintype ιI] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜) :
    itiLocalV e G L f_I = (itiLocalBInv e G L).submatrix id Sum.inr *ᵥ f_I := rfl
@[simp, grind =] theorem itiLocalV_apply [Fintype ιE] [Fintype ιI] [DecidableEq ιE]
    [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜) (f_I : ιI → 𝕜)
    (r : ι) :
    itiLocalV e G L f_I r = ((itiLocalBInv e G L).submatrix id Sum.inr *ᵥ f_I) r := rfl

/-- ItI local Poincaré--Steklov matrix `T = Q H Y`. -/
noncomputable def itiLocalT [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιSides]
    [DecidableEq ιE] [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜) :
    Matrix ιOut ιB 𝕜 := Q * H * itiLocalY e G L P
theorem itiLocalT_def [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιSides]
    [DecidableEq ιE] [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜) :
    itiLocalT e G L P Q H = Q * H * itiLocalY e G L P := rfl
@[simp, grind =] theorem itiLocalT_apply [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιSides]
    [DecidableEq ιE] [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜)
    (r : ιOut) (c : ιB) : itiLocalT e G L P Q H r c = (Q * H * itiLocalY e G L P) r c := rfl

/-- ItI local outgoing particular impedance vector `h = Q H v`. -/
noncomputable def itiLocalH [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιSides]
    [DecidableEq ιE] [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜) (f_I : ιI → 𝕜) : ιOut → 𝕜 :=
  Q *ᵥ (H *ᵥ itiLocalV e G L f_I)
theorem itiLocalH_def [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιSides]
    [DecidableEq ιE] [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜) (f_I : ιI → 𝕜) :
    itiLocalH e G L Q H f_I = Q *ᵥ (H *ᵥ itiLocalV e G L f_I) := rfl
@[simp, grind =] theorem itiLocalH_apply [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιSides]
    [DecidableEq ιE] [DecidableEq ιI] (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜) (f_I : ιI → 𝕜) (r : ιOut) :
    itiLocalH e G L Q H f_I r = (Q *ᵥ (H *ᵥ itiLocalV e G L f_I)) r := rfl

/-- Fundamental ItI local solve theorem: for invertible `B`, `u = Y g + v` satisfies
`B u = Sum.elim (P g) f_I` (top block `P g`, bottom block `f_I`) and `Q H u = T g + h`. -/
theorem itiLocalSolve_system_eq [Fintype ι] [Fintype ιE] [Fintype ιI] [Fintype ιB]
    [Fintype ιSides] [DecidableEq ιE] [DecidableEq ιI]
    (e : ιE ⊕ ιI ≃ ι) (G : Matrix ιE ι 𝕜) (L : Matrix ι ι 𝕜)
    (hB : IsUnit ((itiLocalB e G L).submatrix id e))
    (P : Matrix ιE ιB 𝕜) (Q : Matrix ιOut ιSides 𝕜) (H : Matrix ιSides ι 𝕜)
    (g : ιB → 𝕜) (f_I : ιI → 𝕜) :
    itiLocalB e G L *ᵥ (itiLocalY e G L P *ᵥ g + itiLocalV e G L f_I) =
        Sum.elim (P *ᵥ g) f_I ∧
      Q *ᵥ (H *ᵥ (itiLocalY e G L P *ᵥ g + itiLocalV e G L f_I)) =
        itiLocalT e G L P Q H *ᵥ g + itiLocalH e G L Q H f_I := by
  have hu : itiLocalY e G L P *ᵥ g + itiLocalV e G L f_I =
      itiLocalBInv e G L *ᵥ Sum.elim (P *ᵥ g) f_I := by
    ext x; rw [Pi.add_apply, itiLocalY_def, itiLocalV_def, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct]
  have hmul : itiLocalB e G L * itiLocalBInv e G L = 1 := by
    have hinv : ((itiLocalB e G L).submatrix id e) * ((itiLocalB e G L).submatrix id e)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)
    ext r c; have hrc := congrFun (congrFun hinv r) c
    simp only [Matrix.mul_apply, itiLocalBInv_apply, Matrix.submatrix_apply, id_eq] at hrc ⊢
    rw [← Equiv.sum_comp e]; simp_rw [Equiv.symm_apply_apply]; exact hrc
  refine ⟨?_, ?_⟩
  · rw [hu, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      itiLocalT_def, itiLocalH_def, Matrix.mul_assoc]

end LocalSolve

/-! ### Section 3: Non-Vacuity Witness and Algorithm 7 Counterexample on `p = 3, q = 1` 2D Poisson
-/

private lemma cglDiff1D_three_entries :
    cglDiff1D 3 0 1 = 2 ∧ cglDiff1D 3 1 0 = -1 / 2 ∧
      cglDiff1D 3 1 1 = 0 ∧ cglDiff1D 3 1 2 = 1 / 2 ∧ cglDiff1D 3 2 1 = -2 := by
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq.1
  have h0 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := 1) (by simp)
  have h1 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := Polynomial.X) (by simp)
  have h2 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := Polynomial.X ^ 2) (by simp)
  have hsimp : ∀ r : Fin 3,
      cglDiff1D 3 r 0 * 1 + cglDiff1D 3 r 1 * 1 + cglDiff1D 3 r 2 * 1 = 0 ∧
      cglDiff1D 3 r 0 * (-1) + cglDiff1D 3 r 1 * 0 + cglDiff1D 3 r 2 * 1 = 1 ∧
      cglDiff1D 3 r 0 * (-1) ^ 2 + cglDiff1D 3 r 1 * 0 ^ 2 + cglDiff1D 3 r 2 * 1 ^ 2 =
        2 * (![-1, 0, 1] : Fin 3 → ℝ) r := by
    intro r
    have e0 := congrFun h0 r; have e1 := congrFun h1 r; have e2 := congrFun h2 r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue] at e0 e1 e2
    rw [hcgl] at e0 e1 e2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero, Polynomial.eval_X,
      Polynomial.derivative_X, Polynomial.eval_pow, Polynomial.derivative_X_pow, Nat.cast_ofNat,
      Polynomial.eval_mul, Polynomial.eval_C, Nat.reduceSub, pow_one] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  obtain ⟨h00, h10, h20⟩ := hsimp 0
  obtain ⟨h01, h11, h21⟩ := hsimp 1
  obtain ⟨h02, h12, h22⟩ := hsimp 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h20 h21 h22
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Concrete `p = 3` 2D Poisson interior collocation block witness:
`(laplacian2D 3).submatrix (intIdx2D 3) (intIdx2D 3) = !![-4]` and is a unit. -/
theorem poisson2D_three_interior_submatrix :
    (laplacian2D 3).submatrix (intIdx2D 3) (intIdx2D 3) = !![-4] ∧
      IsUnit ((laplacian2D 3).submatrix (intIdx2D 3) (intIdx2D 3)) := by
  obtain ⟨hd01, hd10, hd11, hd12, hd21⟩ := cglDiff1D_three_entries
  have hint0 : intIdx2D 3 0 = gridEquiv2D 3 (1, 1) := by simp [intIdx2D_apply]
  have h10 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have h12 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := Matrix.one_apply_ne (by decide)
  have h01 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h21 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := Matrix.one_apply_ne (by decide)
  have hxx : (diffX2D 3 * diffX2D 3) (gridEquiv2D 3 (1, 1)) (gridEquiv2D 3 (1, 1)) = -2 := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (gridEquiv2D 3)]
    simp only [diffX2D_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.isValue, Matrix.one_apply_eq, mul_one]
    rw [h10, h12, h01, h21, hd10, hd01, hd11, hd12, hd21]; norm_num
  have hyy : (diffY2D 3 * diffY2D 3) (gridEquiv2D 3 (1, 1)) (gridEquiv2D 3 (1, 1)) = -2 := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (gridEquiv2D 3)]
    simp only [diffY2D_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.isValue, Matrix.one_apply_eq, one_mul]
    rw [h10, h12, h01, h21, hd10, hd01, hd11, hd12, hd21]; norm_num
  have hmat : (laplacian2D 3).submatrix (intIdx2D 3) (intIdx2D 3) = !![-4] := by
    ext i j; fin_cases i; fin_cases j
    change laplacian2D 3 (intIdx2D 3 0) (intIdx2D 3 0) = -4
    rw [hint0, laplacian2D_apply, Matrix.add_apply, hxx, hyy]; norm_num
  refine ⟨hmat, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hmat, Matrix.det_fin_one]; norm_num

/-- Non-vacuity witness on `p = 3, q = 1` 2D Poisson: evaluating `dtnLocalV` on quadratic
source data `f(x, y) = 4 - x ^ 2 - y ^ 2` yields `v = -1` at the interior node `(0, 0)` and
`0` on all 8 boundary nodes. -/
theorem poisson2D_three_dtnLocalV_quadratic :
    let e := splitEquiv2D (p := 3) (by omega)
    let f_I : Fin ((3 - 2) ^ 2) → ℝ := fun idx ↦
      let xy := cglGrid2D 3 (-1) 1 (-1) 1 (intIdx2D 3 idx)
      4 - xy.1 ^ 2 - xy.2 ^ 2
    dtnLocalV e (laplacian2D 3) f_I (intIdx2D 3 0) = -1 ∧
      ∀ j : Fin (4 * 3 - 4), dtnLocalV e (laplacian2D 3) f_I (bdryIdx2D 3 j) = 0 := by
  intro e f_I
  have hsub : (laplacian2D 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) = !![-4] :=
    poisson2D_three_interior_submatrix.1
  have hinv : ((laplacian2D 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ = !![(-1 / 4 : ℝ)] := by
    rw [hsub]; apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j; norm_num
  have hf0 : f_I 0 = 4 := by
    have hint0 : intIdx2D 3 0 = gridEquiv2D 3 (1, 1) := by simp [intIdx2D_apply]
    have hcgl1 : Polynomial.Chebyshev.cglNode 3 1 = 0 := by
      rw [Polynomial.Chebyshev.cglNode_three_eq.1]; rfl
    dsimp only [f_I]; rw [hint0, cglGrid2D_apply]; simp only [Equiv.symm_apply_apply]
    rw [hcgl1, affineNode_apply]; norm_num
  refine ⟨?_, fun j ↦ ?_⟩
  · have hsymm : e.symm (intIdx2D 3 0) = Sum.inr 0 := by
      change e.symm (e (Sum.inr 0)) = Sum.inr 0; exact e.symm_apply_apply (Sum.inr 0)
    have huniv : (Finset.univ : Finset (Fin ((3 - 2) ^ 2))) = {0} := by decide
    rw [dtnLocalV_apply, hsymm, hinv]
    simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_singleton, Fin.isValue, hf0]
    norm_num
  · have hsymm : e.symm (bdryIdx2D 3 j) = Sum.inl j := by
      change e.symm (e (Sum.inl j)) = Sum.inl j; exact e.symm_apply_apply (Sum.inl j)
    rw [dtnLocalV_apply, hsymm]

/-- Concrete `p = 3, q = 1` (`q = p - 2`) 2D Poisson counterexample on `[-1, 1]^2` for the literal
minus sign in Algorithm 7 (`eqn:dev_v_DtN`): for `f(x, y) = 4 - x^2 - y^2` (`f_I(0) = 4`) and any
panel boundary data `g : Fin (4 * 1) → ℝ`, the repaired `dtnLocalV` satisfies the collocation
equation `L(I_i, :) (Y g + v) = f_I`, whereas `dtnLocalVLiteral` yields `-4 ≠ 4` at the interior
node `(0, 0)`. -/
theorem poisson2D_three_dtnLocalVLiteral_refutation (g : Fin (4 * 1) → ℝ) :
    let e := splitEquiv2D (p := 3) (by omega)
    let f_I : Fin ((3 - 2) ^ 2) → ℝ := fun idx ↦
      let xy := cglGrid2D 3 (-1) 1 (-1) 1 (intIdx2D 3 idx)
      4 - xy.1 ^ 2 - xy.2 ^ 2
    (laplacian2D 3).submatrix (e ∘ Sum.inr) id *ᵥ
        (dtnLocalY e (laplacian2D 3) (dtnInterpP2D 3 1) *ᵥ g +
          dtnLocalV e (laplacian2D 3) f_I) = f_I ∧
      ((laplacian2D 3).submatrix (e ∘ Sum.inr) id *ᵥ
        (dtnLocalY e (laplacian2D 3) (dtnInterpP2D 3 1) *ᵥ g +
          dtnLocalVLiteral e (laplacian2D 3) f_I)) 0 = -4 ∧
      (laplacian2D 3).submatrix (e ∘ Sum.inr) id *ᵥ
        (dtnLocalY e (laplacian2D 3) (dtnInterpP2D 3 1) *ᵥ g +
          dtnLocalVLiteral e (laplacian2D 3) f_I) ≠ f_I := by
  intro e f_I
  have hunit : IsUnit ((laplacian2D 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) :=
    poisson2D_three_interior_submatrix.2
  have hf0 : f_I 0 = 4 := by
    have hint0 : intIdx2D 3 0 = gridEquiv2D 3 (1, 1) := by simp [intIdx2D_apply]
    have hcgl1 : Polynomial.Chebyshev.cglNode 3 1 = 0 := by
      rw [Polynomial.Chebyshev.cglNode_three_eq.1]; rfl
    dsimp only [f_I]; rw [hint0, cglGrid2D_apply]; simp only [Equiv.symm_apply_apply]
    rw [hcgl1, affineNode_apply]; norm_num
  have hf_ne : f_I ≠ 0 := fun h0 ↦ by
    have : f_I 0 = 0 := congrFun h0 0
    linarith
  refine ⟨dtnLocalSolve_collocation_eq e (laplacian2D 3) hunit (dtnInterpP2D 3 1) g f_I, ?_,
    dtnLocalSolve_literal_collocation_ne e (laplacian2D 3) hunit (dtnInterpP2D 3 1) g hf_ne⟩
  rw [dtnLocalSolve_literal_collocation_eq_neg e (laplacian2D 3) hunit (dtnInterpP2D 3 1) g f_I,
    Pi.neg_apply, hf0]

/-! ### Section 4: General Schur-Complement Merge Operators (Section 3.3) -/

section MergeSchur

variable {𝕜 : Type*} [CommRing 𝕜] {ιExt ιInt : Type*} [Fintype ιInt] [DecidableEq ιInt]

/-- Merged parent Poincaré--Steklov matrix `T^{(j)} = A - B D⁻¹ C` (`eq:merge_outputs_1`). -/
noncomputable def mergeT (A : Matrix ιExt ιExt 𝕜) (B : Matrix ιExt ιInt 𝕜)
    (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜) : Matrix ιExt ιExt 𝕜 :=
  A - B * D⁻¹ * C

/-- Definitional unfolding of `mergeT`. -/
theorem mergeT_def (A : Matrix ιExt ιExt 𝕜) (B : Matrix ιExt ιInt 𝕜)
    (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜) :
    mergeT A B C D = A - B * D⁻¹ * C := rfl

/-- Entrywise evaluation of `mergeT`. -/
@[simp, grind =] theorem mergeT_apply (A : Matrix ιExt ιExt 𝕜) (B : Matrix ιExt ιInt 𝕜)
    (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜) (r c : ιExt) :
    mergeT A B C D r c = (A - B * D⁻¹ * C) r c := rfl

/-- Merged parent outgoing particular boundary data `h^{(j)} = h_ext - B D⁻¹ h_int`
(`eq:merge_outputs_1`). -/
noncomputable def mergeH (B : Matrix ιExt ιInt 𝕜) (D : Matrix ιInt ιInt 𝕜)
    (hExt : ιExt → 𝕜) (hInt : ιInt → 𝕜) : ιExt → 𝕜 :=
  hExt - B *ᵥ (D⁻¹ *ᵥ hInt)

/-- Definitional unfolding of `mergeH`. -/
theorem mergeH_def (B : Matrix ιExt ιInt 𝕜) (D : Matrix ιInt ιInt 𝕜)
    (hExt : ιExt → 𝕜) (hInt : ιInt → 𝕜) :
    mergeH B D hExt hInt = hExt - B *ᵥ (D⁻¹ *ᵥ hInt) := rfl

/-- Coordinate evaluation of `mergeH`. -/
@[simp, grind =] theorem mergeH_apply (B : Matrix ιExt ιInt 𝕜) (D : Matrix ιInt ιInt 𝕜)
    (hExt : ιExt → 𝕜) (hInt : ιInt → 𝕜) (r : ιExt) :
    mergeH B D hExt hInt r = hExt r - (B *ᵥ (D⁻¹ *ᵥ hInt)) r := rfl

/-- Interior propagation operator `S^{(j)} = -D⁻¹ C` (`eq:merge_outputs_2`). -/
noncomputable def mergeS (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜) :
    Matrix ιInt ιExt 𝕜 :=
  -(D⁻¹ * C)

/-- Definitional unfolding of `mergeS`. -/
theorem mergeS_def (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜) :
    mergeS C D = -(D⁻¹ * C) := rfl

/-- Entrywise evaluation of `mergeS`. -/
@[simp, grind =] theorem mergeS_apply (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜)
    (r : ιInt) (c : ιExt) :
    mergeS C D r c = -(D⁻¹ * C) r c := rfl

/-- Incoming particular interface data `\tilde{g}^{(j)} = -D⁻¹ h_int` (`eq:merge_outputs_2`). -/
noncomputable def mergeGTilde (D : Matrix ιInt ιInt 𝕜) (hInt : ιInt → 𝕜) : ιInt → 𝕜 :=
  -(D⁻¹ *ᵥ hInt)

/-- Definitional unfolding of `mergeGTilde`. -/
theorem mergeGTilde_def (D : Matrix ιInt ιInt 𝕜) (hInt : ιInt → 𝕜) :
    mergeGTilde D hInt = -(D⁻¹ *ᵥ hInt) := rfl

/-- Coordinate evaluation of `mergeGTilde`. -/
@[simp, grind =] theorem mergeGTilde_apply (D : Matrix ιInt ιInt 𝕜) (hInt : ιInt → 𝕜) (r : ιInt) :
    mergeGTilde D hInt r = -(D⁻¹ *ᵥ hInt) r := rfl

/-- **Schur-Complement Merge Equivalence Theorem (`eq:merge_lin_system` ↔
`eq:merge_outputs_1`–`eq:merge_outputs_2`)**:
Whenever the interior interface block `D` is invertible (`IsUnit D`), the coupled merge constraint
system
`A g_ext + B g_int = u_ext - h_ext ∧ C g_ext + D g_int = -h_int`
is equivalent to the decoupled Schur-complement relations
`u_ext = T^{(j)} g_ext + h^{(j)} ∧ g_int = S^{(j)} g_ext + \tilde{g}^{(j)}`. -/
theorem mergeSystem_iff_schurOutputs [Fintype ιExt]
    (A : Matrix ιExt ιExt 𝕜) (B : Matrix ιExt ιInt 𝕜)
    (C : Matrix ιInt ιExt 𝕜) (D : Matrix ιInt ιInt 𝕜) (hD : IsUnit D)
    (hExt : ιExt → 𝕜) (hInt : ιInt → 𝕜) (gExt uExt : ιExt → 𝕜) (gInt : ιInt → 𝕜) :
    (A *ᵥ gExt + B *ᵥ gInt = uExt - hExt ∧ C *ᵥ gExt + D *ᵥ gInt = -hInt) ↔
      (uExt = mergeT A B C D *ᵥ gExt + mergeH B D hExt hInt ∧
        gInt = mergeS C D *ᵥ gExt + mergeGTilde D hInt) := by
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hmulR : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hmulL : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hint_iff : C *ᵥ gExt + D *ᵥ gInt = -hInt ↔
      gInt = mergeS C D *ᵥ gExt + mergeGTilde D hInt := by
    constructor
    · intro h2
      have hDg : D *ᵥ gInt = -(C *ᵥ gExt) - hInt := by
        ext i
        have hi := congrFun h2 i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
        linear_combination hi
      have hinv := congrArg (D⁻¹ *ᵥ ·) hDg
      rw [Matrix.mulVec_mulVec, hmulL, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_neg]
        at hinv
      rw [hinv, mergeS_def, mergeGTilde_def, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
        sub_eq_add_neg]
    · intro hg
      rw [hg, mergeS_def, mergeGTilde_def, Matrix.mulVec_add, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hmulR, Matrix.one_mul, Matrix.one_mulVec]
      abel
  constructor
  · rintro ⟨h1, h2⟩
    have hg := hint_iff.mp h2
    refine ⟨?_, hg⟩
    have hu : uExt = A *ᵥ gExt + B *ᵥ gInt + hExt := eq_add_of_sub_eq h1.symm
    simp only [hu, hg, mergeS_def, mergeGTilde_def, mergeT_def, mergeH_def, Matrix.mulVec_add,
      Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel
  · rintro ⟨hu, hg⟩
    refine ⟨?_, hint_iff.mpr hg⟩
    simp only [hu, hg, mergeS_def, mergeGTilde_def, mergeT_def, mergeH_def, Matrix.mulVec_add,
      Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel

/-- Symmetry preservation of Schur-complement merging: if `A` and `D` are symmetric and `C = Bᵀ`,
then `mergeT A B C D = A - B D⁻¹ C` is symmetric. -/
theorem isSymm_mergeT {A : Matrix ιExt ιExt 𝕜} {B : Matrix ιExt ιInt 𝕜}
    {C : Matrix ιInt ιExt 𝕜} {D : Matrix ιInt ιInt 𝕜}
    (hA : A.IsSymm) (hD : D.IsSymm) (hCB : C = Bᵀ) :
    (mergeT A B C D).IsSymm := by
  rw [Matrix.IsSymm, mergeT_def, hCB, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hA.eq, hD.eq, Matrix.mul_assoc]

end MergeSchur

end Papers.arxiv_2503_17535
