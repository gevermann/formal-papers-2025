module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19945.KineticModels

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Int.GCD

/-!
# Carleman Discrete Velocity Method (DVM) Boltzmann Collision Operator

Formalization under standard Lean axioms of the Carleman-representation discrete velocity method
(DVM) Boltzmann collision operator $\mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}$ for `arXiv:2507.19945`
(Appendix B), building on the continuous models and uniform velocity grids in
`Papers.arxiv-2507.19945.KineticModels`: orthogonal integer sublattices $L_i$, primitive lattice
bases in 2D, sublattice determinants $\det(L_i)$, Carleman kernels $B^c$, the finite-grid
four-corner operator `dvmCollisionOp`, bilinear and Lipschitz stability bounds, discrete mass,
momentum, and kinetic energy conservation laws, the discrete Boltzmann $H$-theorem, and exact
equilibrium vanishing on exponential discrete Maxwellians and sampled continuous 2D Maxwellians.

## Main declarations

- Orthogonal integer lattice geometry: `Papers.arxiv_2507_19945.orthLattice`,
  `Papers.arxiv_2507_19945.vecGcd`, `Papers.arxiv_2507_19945.orthLatticeDet`,
  `Papers.arxiv_2507_19945.orthBasisVec2D`,
  `Papers.arxiv_2507_19945.orthLattice_fin_two_eq_zsmul`,
  `Papers.arxiv_2507_19945.norm_orthBasisVec2D_eq_orthLatticeDet`.
- Carleman collision kernel and finite-grid DVM collision operator:
  `Papers.arxiv_2507_19945.carlemanKernel`, `Papers.arxiv_2507_19945.velShiftVec`,
  `Papers.arxiv_2507_19945.InVelGrid`, `Papers.arxiv_2507_19945.shiftVelIdx`,
  `Papers.arxiv_2507_19945.dvmShiftBox`, `Papers.arxiv_2507_19945.ValidDvmStencil`,
  `Papers.arxiv_2507_19945.dvmWeight`, `Papers.arxiv_2507_19945.dvmCollisionOp`,
  `Papers.arxiv_2507_19945.norm_dvmCollisionOp_sub_le`.
- Four-corner weak-form symmetry, conservation laws, $H$-theorem, and discrete Maxwellians:
  `Papers.arxiv_2507_19945.sum_mul_dvmCollisionOp`,
  `Papers.arxiv_2507_19945.sum_dvmCollisionOp_eq_zero`,
  `Papers.arxiv_2507_19945.sum_dvmCollisionOp_smul_velGridPoint_eq_zero`,
  `Papers.arxiv_2507_19945.sum_norm_sq_mul_dvmCollisionOp_eq_zero`,
  `Papers.arxiv_2507_19945.sum_log_mul_dvmCollisionOp_nonpos`,
  `Papers.arxiv_2507_19945.expGridMaxwellian`,
  `Papers.arxiv_2507_19945.dvmCollisionOp_expGridMaxwellian`,
  `Papers.arxiv_2507_19945.dvmCollisionOp_maxwellianProfile2D`.

## Source correspondence

- `7_Appendix.tex`:
  - `\label{appendix:DVM}`, and `\label{equation:DVM}`: `orthLattice`, `vecGcd`,
    `orthLatticeDet`, `orthBasisVec2D`, `carlemanKernel`, `dvmCollisionOp`, bilinearity and
    Lipschitz bounds, four-corner symmetrization, discrete conservation laws, discrete $H$-theorem,
    and exponential collision-invariant equilibrium vanishing.

## Formalization Notes

None.
-/

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2507_19945

/-- Orthogonal integer lattice $L_i = \{j \in \mathbb{Z}^{d_v} \mid \sum_c i_c j_c = 0\}$
perpendicular to $i \in \mathbb{Z}^{d_v}$. -/
def orthLattice {d_v : ℕ} (i : Fin d_v → ℤ) : Set (Fin d_v → ℤ) :=
  {j | ∑ c, i c * j c = 0}

/-- Unfolding identity for `orthLattice`. -/
theorem orthLattice_def {d_v : ℕ} (i : Fin d_v → ℤ) :
    orthLattice i = {j | ∑ c, i c * j c = 0} := rfl

@[simp, grind =]
lemma mem_orthLattice {d_v : ℕ} {i j : Fin d_v → ℤ} :
    j ∈ orthLattice i ↔ ∑ c, i c * j c = 0 := Iff.rfl

/-- Componentwise greatest common divisor $\mathfrak{g}(i) = \gcd_c \lvert i_c \rvert$ of an
integer vector $i \in \mathbb{Z}^{d_v}$. -/
def vecGcd {d_v : ℕ} (i : Fin d_v → ℤ) : ℕ :=
  Finset.univ.gcd (fun c ↦ (i c).natAbs)

/-- Unfolding identity for `vecGcd`. -/
theorem vecGcd_def {d_v : ℕ} (i : Fin d_v → ℤ) :
    vecGcd i = Finset.univ.gcd (fun c ↦ (i c).natAbs) := rfl

/-- Orthogonal sublattice determinant $\det(L_i) = \lVert i \rVert / \mathfrak{g}(i)$. -/
noncomputable def orthLatticeDet {d_v : ℕ} (i : Fin d_v → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun c ↦ (i c : ℝ)) : VelSpace d_v)‖ / (vecGcd i : ℝ)

/-- Unfolding identity for `orthLatticeDet`. -/
theorem orthLatticeDet_def {d_v : ℕ} (i : Fin d_v → ℤ) :
    orthLatticeDet i =
      ‖(WithLp.toLp 2 (fun c ↦ (i c : ℝ)) : VelSpace d_v)‖ / (vecGcd i : ℝ) := rfl

/-- Non-negativity of `orthLatticeDet`. -/
lemma orthLatticeDet_nonneg {d_v : ℕ} (i : Fin d_v → ℤ) : 0 ≤ orthLatticeDet i :=
  div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

/-- Invariance $\mathfrak{g}(-i) = \mathfrak{g}(i)$ of `vecGcd` under sign reversal. -/
@[simp]
lemma vecGcd_neg {d_v : ℕ} (i : Fin d_v → ℤ) : vecGcd (-i) = vecGcd i := by
  simp [vecGcd]

/-- Sign invariance $\det(L_{-i}) = \det(L_i)$ of `orthLatticeDet`. -/
@[simp]
theorem orthLatticeDet_neg {d_v : ℕ} (i : Fin d_v → ℤ) :
    orthLatticeDet (-i) = orthLatticeDet i := by
  simp only [orthLatticeDet, vecGcd_neg, Pi.neg_apply, Int.cast_neg]
  have hneg : (WithLp.toLp 2 (fun c : Fin d_v ↦ -(i c : ℝ)) : VelSpace d_v) =
      -(WithLp.toLp 2 (fun c : Fin d_v ↦ (i c : ℝ)) : VelSpace d_v) := by
    ext c
    simp
  rw [hneg, norm_neg]

/-- Sign invariance $L_{-i} = L_i$ in the normal vector of `orthLattice`. -/
@[simp]
theorem orthLattice_neg_left {d_v : ℕ} (i : Fin d_v → ℤ) :
    orthLattice (-i) = orthLattice i := by
  ext j
  simp only [mem_orthLattice, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]

/-- Sign invariance $-j \in L_i \iff j \in L_i$ in the lattice element of `orthLattice`. -/
theorem orthLattice_neg_right {d_v : ℕ} {i j : Fin d_v → ℤ} :
    -j ∈ orthLattice i ↔ j ∈ orthLattice i := by
  simp only [mem_orthLattice, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]

/-- Primitive generator $(-i_1 / \mathfrak{g}(i), i_0 / \mathfrak{g}(i)) \in \mathbb{Z}^2$ of the
one-dimensional orthogonal integer lattice $L_i \subset \mathbb{Z}^2$ for $i \neq 0$. -/
def orthBasisVec2D (i : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![-(i 1) / (vecGcd i : ℤ), i 0 / (vecGcd i : ℤ)]

private lemma vecGcd_fin_two (i : Fin 2 → ℤ) :
    vecGcd i = Int.gcd (i 0) (i 1) := by
  apply Nat.dvd_antisymm
  · rw [Int.gcd, Nat.dvd_gcd_iff]
    exact ⟨Finset.gcd_dvd (Finset.mem_univ 0), Finset.gcd_dvd (Finset.mem_univ 1)⟩
  · refine Finset.dvd_gcd fun c _ ↦ ?_
    fin_cases c
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _

/-- Two-dimensional orthogonal lattice characterization: for every nonzero integer vector
$i = (a, b) \neq 0$, `orthLattice i` is the cyclic $\mathbb{Z}$-span of
$(-b / \mathfrak{g}(i), a / \mathfrak{g}(i))$. -/
theorem orthLattice_fin_two_eq_zsmul {i : Fin 2 → ℤ} (hi : i ≠ 0) :
    orthLattice i = Set.range (fun m : ℤ ↦ m • orthBasisVec2D i) := by
  have hg_pos : 0 < Int.gcd (i 0) (i 1) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
    rintro ⟨h0, h1⟩
    apply hi
    ext c
    fin_cases c <;> assumption
  let g : ℤ := (Int.gcd (i 0) (i 1) : ℤ)
  have hg_ne : g ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hg_eq : (vecGcd i : ℤ) = g := by rw [vecGcd_fin_two]
  have hd0 : g ∣ i 0 := Int.gcd_dvd_left (i 0) (i 1)
  have hd1 : g ∣ i 1 := Int.gcd_dvd_right (i 0) (i 1)
  let a' : ℤ := i 0 / g
  let b' : ℤ := i 1 / g
  have ha : i 0 = g * a' := (Int.mul_ediv_cancel' hd0).symm
  have hb : i 1 = g * b' := (Int.mul_ediv_cancel' hd1).symm
  have hnd1 : -(i 1) / g = -b' := by
    rw [hb, ← mul_neg, Int.mul_ediv_cancel_left _ hg_ne]
  have hb0 : orthBasisVec2D i 0 = -b' := by
    change -(i 1) / (vecGcd i : ℤ) = -b'
    rw [hg_eq, hnd1]
  have hb1 : orthBasisVec2D i 1 = a' := by
    change i 0 / (vecGcd i : ℤ) = a'
    rw [hg_eq]
  have hbez : a' * Int.gcdA (i 0) (i 1) + b' * Int.gcdB (i 0) (i 1) = 1 := by
    have hab : g = i 0 * Int.gcdA (i 0) (i 1) + i 1 * Int.gcdB (i 0) (i 1) :=
      Int.gcd_eq_gcd_ab (i 0) (i 1)
    apply mul_left_cancel₀ hg_ne
    calc
      g * (a' * Int.gcdA (i 0) (i 1) + b' * Int.gcdB (i 0) (i 1)) =
          (g * a') * Int.gcdA (i 0) (i 1) + (g * b') * Int.gcdB (i 0) (i 1) := by ring
      _ = i 0 * Int.gcdA (i 0) (i 1) + i 1 * Int.gcdB (i 0) (i 1) := by rw [← ha, ← hb]
      _ = g * 1 := by rw [← hab, mul_one]
  ext j
  simp only [mem_orthLattice, Fin.sum_univ_two, Set.mem_range]
  constructor
  · intro hj
    have hj' : a' * j 0 + b' * j 1 = 0 := by
      apply mul_left_cancel₀ hg_ne
      calc
        g * (a' * j 0 + b' * j 1) = (g * a') * j 0 + (g * b') * j 1 := by ring
        _ = i 0 * j 0 + i 1 * j 1 := by rw [← ha, ← hb]
        _ = g * 0 := by rw [hj, mul_zero]
    refine ⟨Int.gcdA (i 0) (i 1) * j 1 - Int.gcdB (i 0) (i 1) * j 0, ?_⟩
    ext c
    fin_cases c
    · change (Int.gcdA (i 0) (i 1) * j 1 - Int.gcdB (i 0) (i 1) * j 0) * orthBasisVec2D i 0 = j 0
      rw [hb0]
      linear_combination (j 0) * hbez - (Int.gcdA (i 0) (i 1)) * hj'
    · change (Int.gcdA (i 0) (i 1) * j 1 - Int.gcdB (i 0) (i 1) * j 0) * orthBasisVec2D i 1 = j 1
      rw [hb1]
      linear_combination (j 1) * hbez - (Int.gcdB (i 0) (i 1)) * hj'
  · rintro ⟨m, rfl⟩
    change i 0 * (m * orthBasisVec2D i 0) + i 1 * (m * orthBasisVec2D i 1) = 0
    rw [hb0, hb1, ha, hb]
    ring

/-- The Euclidean norm of the primitive generator `orthBasisVec2D i` equals `orthLatticeDet i`. -/
theorem norm_orthBasisVec2D_eq_orthLatticeDet (i : Fin 2 → ℤ) :
    ‖(WithLp.toLp 2 (fun c ↦ (orthBasisVec2D i c : ℝ)) : VelSpace 2)‖ = orthLatticeDet i := by
  by_cases hi : i = 0
  · subst hi
    have hg0 : vecGcd (0 : Fin 2 → ℤ) = 0 := by
      rw [vecGcd_fin_two]
      simp
    have hb0 : (WithLp.toLp 2 (fun c : Fin 2 ↦ (orthBasisVec2D 0 c : ℝ)) : VelSpace 2) = 0 := by
      ext c
      fin_cases c <;> simp [orthBasisVec2D, hg0]
    simp [orthLatticeDet, hg0, hb0]
  · have hg_eq : vecGcd i = Int.gcd (i 0) (i 1) := vecGcd_fin_two i
    have hg_pos : 0 < vecGcd i := by
      rw [hg_eq, Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
      rintro ⟨h0, h1⟩
      apply hi
      ext c
      fin_cases c <;> assumption
    have hgr_pos : (0 : ℝ) < (vecGcd i : ℝ) := Nat.cast_pos.mpr hg_pos
    have hgz_cast_ne : (((vecGcd i : ℤ) : ℝ)) ≠ 0 := by
      rw [Int.cast_natCast]
      exact hgr_pos.ne'
    have hd0 : (vecGcd i : ℤ) ∣ i 0 := by rw [hg_eq]; exact Int.gcd_dvd_left (i 0) (i 1)
    have hd1 : (vecGcd i : ℤ) ∣ i 1 := by rw [hg_eq]; exact Int.gcd_dvd_right (i 0) (i 1)
    have hvec : (WithLp.toLp 2 (fun c ↦ (orthBasisVec2D i c : ℝ)) : VelSpace 2) =
        (vecGcd i : ℝ)⁻¹ •
          (WithLp.toLp 2 (fun c : Fin 2 ↦ (![-(i 1 : ℝ), (i 0 : ℝ)] c)) : VelSpace 2) := by
      ext c
      fin_cases c
      · change ((orthBasisVec2D i 0 : ℤ) : ℝ) = (vecGcd i : ℝ)⁻¹ * -(i 1 : ℝ)
        change (((-(i 1) / (vecGcd i : ℤ) : ℤ) : ℝ)) = _
        rw [Int.cast_div hd1.neg_right hgz_cast_ne, Int.cast_neg, Int.cast_natCast, div_eq_inv_mul]
      · change ((orthBasisVec2D i 1 : ℤ) : ℝ) = (vecGcd i : ℝ)⁻¹ * (i 0 : ℝ)
        change (((i 0 / (vecGcd i : ℤ) : ℤ) : ℝ)) = _
        rw [Int.cast_div hd0 hgz_cast_ne, Int.cast_natCast, div_eq_inv_mul]
    have hnorm_rot :
        ‖(WithLp.toLp 2 (fun c : Fin 2 ↦ (![-(i 1 : ℝ), (i 0 : ℝ)] c)) : VelSpace 2)‖ =
          ‖(WithLp.toLp 2 (fun c : Fin 2 ↦ (i c : ℝ)) : VelSpace 2)‖ := by
      have hsq :
          ‖(WithLp.toLp 2 (fun c : Fin 2 ↦ (![-(i 1 : ℝ), (i 0 : ℝ)] c)) : VelSpace 2)‖ ^ 2 =
            ‖(WithLp.toLp 2 (fun c : Fin 2 ↦ (i c : ℝ)) : VelSpace 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg
          (WithLp.toLp 2 (fun c : Fin 2 ↦ (![-(i 1 : ℝ), (i 0 : ℝ)] c)) : VelSpace 2),
        norm_nonneg (WithLp.toLp 2 (fun c : Fin 2 ↦ (i c : ℝ)) : VelSpace 2)]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgr_pos), hnorm_rot,
      orthLatticeDet, div_eq_inv_mul]

/-- Carleman-representation Boltzmann collision kernel
$B^c(u, w) = 2 \lVert u \rVert^{-2} B\bigl(\sqrt{\lVert u \rVert^2 + \lVert w \rVert^2},
\lVert u \rVert / \sqrt{\lVert u \rVert^2 + \lVert w \rVert^2}\bigr)$ for $u \neq 0$ (and $0$ at
$u = 0$). -/
noncomputable def carlemanKernel {d_v : ℕ} (B : ℝ → ℝ → ℝ) (u w : VelSpace d_v) : ℝ :=
  if u = 0 then 0
  else 2 * ‖u‖ ^ (-2 : ℤ) *
    B (Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2)) (‖u‖ / Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2))

/-- Unfolding identity for `carlemanKernel`. -/
theorem carlemanKernel_def {d_v : ℕ} (B : ℝ → ℝ → ℝ) (u w : VelSpace d_v) :
    carlemanKernel B u w =
      if u = 0 then 0
      else 2 * ‖u‖ ^ (-2 : ℤ) *
        B (Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2)) (‖u‖ / Real.sqrt (‖u‖ ^ 2 + ‖w‖ ^ 2)) := rfl

@[simp]
lemma carlemanKernel_zero_left {d_v : ℕ} (B : ℝ → ℝ → ℝ) (w : VelSpace d_v) :
    carlemanKernel B 0 w = 0 := by
  simp [carlemanKernel]

/-- Evenness $B^c(-u, w) = B^c(u, w)$ of `carlemanKernel` in its first argument. -/
@[simp]
theorem carlemanKernel_neg_left {d_v : ℕ} (B : ℝ → ℝ → ℝ) (u w : VelSpace d_v) :
    carlemanKernel B (-u) w = carlemanKernel B u w := by
  simp [carlemanKernel]

/-- Evenness $B^c(u, -w) = B^c(u, w)$ of `carlemanKernel` in its second argument. -/
@[simp]
theorem carlemanKernel_neg_right {d_v : ℕ} (B : ℝ → ℝ → ℝ) (u w : VelSpace d_v) :
    carlemanKernel B u (-w) = carlemanKernel B u w := by
  simp [carlemanKernel]

/-- Pointwise non-negativity of `carlemanKernel` when $B$ is non-negative. -/
lemma carlemanKernel_nonneg {d_v : ℕ} {B : ℝ → ℝ → ℝ} (hB : ∀ r s, 0 ≤ B r s)
    (u w : VelSpace d_v) : 0 ≤ carlemanKernel B u w := by
  unfold carlemanKernel
  split_ifs with hu
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg zero_le_two (zpow_nonneg (norm_nonneg u) (-2))) (hB _ _)

/-- Integer-scaled velocity shift vector $u_i = \Delta v \cdot i \in \mathbb{R}^{d_v}$. -/
noncomputable def velShiftVec (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (i : Fin d_v → ℤ) : VelSpace d_v :=
  WithLp.toLp 2 (fun c ↦ velSpacing L_v N_v * (i c : ℝ))

@[simp]
lemma velShiftVec_neg (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (i : Fin d_v → ℤ) :
    velShiftVec L_v N_v (-i) = -velShiftVec L_v N_v i := by
  ext c
  simp [velShiftVec]

/-- Predicate that shifting grid multi-index $k$ by $s \in \mathbb{Z}^{d_v}$ remains inside
$\{0, \dots, N_v - 1\}^{d_v}$. -/
def InVelGrid {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (s : Fin d_v → ℤ) : Prop :=
  ∀ c : Fin d_v, 0 ≤ (k c : ℤ) + s c ∧ (k c : ℤ) + s c < (N_v : ℤ)

instance instDecidableInVelGrid {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (s : Fin d_v → ℤ) :
    Decidable (InVelGrid k s) :=
  inferInstanceAs (Decidable (∀ c : Fin d_v, 0 ≤ (k c : ℤ) + s c ∧ (k c : ℤ) + s c < (N_v : ℤ)))

/-- Shifted velocity multi-index $k + s \in \{0, \dots, N_v - 1\}^{d_v}$ given `InVelGrid k s`. -/
def shiftVelIdx {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (s : Fin d_v → ℤ) (h : InVelGrid k s) :
    VelGridIdx N_v d_v :=
  fun c ↦ ⟨((k c : ℤ) + s c).toNat, by
    have hc := h c
    omega⟩

@[simp]
lemma coe_shiftVelIdx {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (s : Fin d_v → ℤ)
    (h : InVelGrid k s) (c : Fin d_v) :
    ((shiftVelIdx k s h c : ℕ) : ℤ) = (k c : ℤ) + s c := by
  simp only [shiftVelIdx]
  exact Int.toNat_of_nonneg (h c).1

lemma velGridPoint_shiftVelIdx (L_v : ℝ) {N_v d_v : ℕ} (k : VelGridIdx N_v d_v)
    (s : Fin d_v → ℤ) (h : InVelGrid k s) :
    velGridPoint L_v N_v (shiftVelIdx k s h) = velGridPoint L_v N_v k + velShiftVec L_v N_v s := by
  ext c
  have hcast : ((shiftVelIdx k s h c : ℕ) : ℝ) = (k c : ℝ) + (s c : ℝ) := by
    exact_mod_cast coe_shiftVelIdx k s h c
  simp only [velGridPoint_apply, velGridCoord_apply, hcast, PiLp.add_apply, velShiftVec]
  ring

lemma inner_velShiftVec_eq_zero (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} {i j : Fin d_v → ℤ}
    (hij : j ∈ orthLattice i) :
    inner ℝ (velShiftVec L_v N_v i) (velShiftVec L_v N_v j) = 0 := by
  rw [PiLp.inner_apply]
  have hsum : (∑ c : Fin d_v, (i c : ℝ) * (j c : ℝ)) = 0 := by
    exact_mod_cast mem_orthLattice.mp hij
  calc
    (∑ c : Fin d_v, inner ℝ (velShiftVec L_v N_v i c) (velShiftVec L_v N_v j c)) =
        (velSpacing L_v N_v) ^ 2 * ∑ c : Fin d_v, (i c : ℝ) * (j c : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [velShiftVec, RCLike.inner_apply, conj_trivial]
      ring
    _ = 0 := by rw [hsum, mul_zero]

/-- Finite ambient box $[-N_v, N_v]^{d_v} \subset \mathbb{Z}^{d_v}$ containing all admissible
velocity-grid shifts. -/
def dvmShiftBox (N_v d_v : ℕ) : Finset (Fin d_v → ℤ) :=
  Fintype.piFinset (fun _ : Fin d_v ↦ Finset.Icc (-(N_v : ℤ)) (N_v : ℤ))

@[simp]
lemma mem_dvmShiftBox {N_v d_v : ℕ} {s : Fin d_v → ℤ} :
    s ∈ dvmShiftBox N_v d_v ↔ ∀ c : Fin d_v, -(N_v : ℤ) ≤ s c ∧ s c ≤ (N_v : ℤ) := by
  simp [dvmShiftBox, Fintype.mem_piFinset, Finset.mem_Icc]

lemma mem_dvmShiftBox_of_inVelGrid {N_v d_v : ℕ} {k : VelGridIdx N_v d_v} {s : Fin d_v → ℤ}
    (h : InVelGrid k s) : s ∈ dvmShiftBox N_v d_v := by
  rw [mem_dvmShiftBox]
  intro c
  have hc := h c
  have hk := (k c).isLt
  omega

lemma neg_mem_dvmShiftBox_iff {N_v d_v : ℕ} {s : Fin d_v → ℤ} :
    -s ∈ dvmShiftBox N_v d_v ↔ s ∈ dvmShiftBox N_v d_v := by
  simp only [mem_dvmShiftBox, Pi.neg_apply]
  exact ⟨fun h c ↦ by have := h c; omega, fun h c ↦ by have := h c; omega⟩

/-- Admissibility predicate for a Carleman DVM stencil $(k, i, j)$: $j \in L_i$ and all three
shifted corners $k + i$, $k + j$, and $k + i + j$ lie in the finite velocity grid. -/
def ValidDvmStencil {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (i j : Fin d_v → ℤ) : Prop :=
  (∑ c, i c * j c = 0) ∧ InVelGrid k i ∧ InVelGrid k j ∧ InVelGrid k (i + j)

instance instDecidableValidDvmStencil {N_v d_v : ℕ} (k : VelGridIdx N_v d_v)
    (i j : Fin d_v → ℤ) : Decidable (ValidDvmStencil k i j) :=
  inferInstanceAs
    (Decidable ((∑ c, i c * j c = 0) ∧ InVelGrid k i ∧ InVelGrid k j ∧ InVelGrid k (i + j)))

/-- Non-negative Carleman DVM geometric weight
$(\Delta v)^{2 d_v - 1} \det(L_i) B^c(u_i, w_j)$ associated with shift pair $(i, j)$. -/
noncomputable def dvmWeight (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (i j : Fin d_v → ℤ) : ℝ :=
  (velSpacing L_v N_v) ^ (2 * d_v - 1) * orthLatticeDet i *
    carlemanKernel B (velShiftVec L_v N_v i) (velShiftVec L_v N_v j)

lemma dvmWeight_nonneg {L_v : ℝ} (hL : 0 ≤ L_v) (N_v : ℕ) {d_v : ℕ} {B : ℝ → ℝ → ℝ}
    (hB : ∀ r s, 0 ≤ B r s) (i j : Fin d_v → ℤ) :
    0 ≤ dvmWeight L_v N_v B i j := by
  dsimp only [dvmWeight]
  rw [velSpacing_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (orthLatticeDet_nonneg i))
    (carlemanKernel_nonneg hB _ _)

@[simp]
lemma dvmWeight_neg_left (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (i j : Fin d_v → ℤ) :
    dvmWeight L_v N_v B (-i) j = dvmWeight L_v N_v B i j := by
  simp [dvmWeight]

@[simp]
lemma dvmWeight_neg_right (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (i j : Fin d_v → ℤ) :
    dvmWeight L_v N_v B i (-j) = dvmWeight L_v N_v B i j := by
  simp [dvmWeight]

/-- Finite-grid Carleman discrete velocity method (DVM) collision operator
$\mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(f, g)_k = (\Delta v)^{2 d_v - 1} \sum_{i, j}
\det(L_i) B^c(u_i, w_j) (f_{k + i} g_{k + j} - f_k g_{k + i + j})$ summed over all admissible
orthogonal integer stencils inside $\{0, \dots, N_v - 1\}^{d_v}$. -/
noncomputable def dvmCollisionOp (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g : VelGridIdx N_v d_v → ℝ) (k : VelGridIdx N_v d_v) : ℝ :=
  ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
    if h : ValidDvmStencil k i j then
      dvmWeight L_v N_v B i j *
        (f (shiftVelIdx k i h.2.1) * g (shiftVelIdx k j h.2.2.1) -
          f k * g (shiftVelIdx k (i + j) h.2.2.2))
    else 0

/-- Unfolding identity for `dvmCollisionOp`. -/
theorem dvmCollisionOp_def (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g : VelGridIdx N_v d_v → ℝ) (k : VelGridIdx N_v d_v) :
    dvmCollisionOp L_v B f g k =
      ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            (f (shiftVelIdx k i h.2.1) * g (shiftVelIdx k j h.2.2.1) -
              f k * g (shiftVelIdx k (i + j) h.2.2.2))
        else 0 := rfl

/-- Additivity in the first argument of `dvmCollisionOp`. -/
theorem dvmCollisionOp_add_left (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f₁ f₂ g : VelGridIdx N_v d_v → ℝ) (k : VelGridIdx N_v d_v) :
    dvmCollisionOp L_v B (fun m ↦ f₁ m + f₂ m) g k =
      dvmCollisionOp L_v B f₁ g k + dvmCollisionOp L_v B f₂ g k := by
  simp only [dvmCollisionOp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · ring
  · ring

/-- Additivity in the second argument of `dvmCollisionOp`. -/
theorem dvmCollisionOp_add_right (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f g₁ g₂ : VelGridIdx N_v d_v → ℝ) (k : VelGridIdx N_v d_v) :
    dvmCollisionOp L_v B f (fun m ↦ g₁ m + g₂ m) k =
      dvmCollisionOp L_v B f g₁ k + dvmCollisionOp L_v B f g₂ k := by
  simp only [dvmCollisionOp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · ring
  · ring

/-- Scalar homogeneity in the first argument of `dvmCollisionOp`. -/
theorem dvmCollisionOp_smul_left (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ) (c : ℝ)
    (f g : VelGridIdx N_v d_v → ℝ) (k : VelGridIdx N_v d_v) :
    dvmCollisionOp L_v B (fun m ↦ c * f m) g k = c * dvmCollisionOp L_v B f g k := by
  simp only [dvmCollisionOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · ring
  · ring

/-- Scalar homogeneity in the second argument of `dvmCollisionOp`. -/
theorem dvmCollisionOp_smul_right (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ) (c : ℝ)
    (f g : VelGridIdx N_v d_v → ℝ) (k : VelGridIdx N_v d_v) :
    dvmCollisionOp L_v B f (fun m ↦ c * g m) k = c * dvmCollisionOp L_v B f g k := by
  simp only [dvmCollisionOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · ring
  · ring

/-- Explicit uniform Lipschitz difference bound for the quadratic Carleman DVM collision operator:
$\lVert Q(f, f) - Q(g, g) \rVert \le C (\lVert f \rVert + \lVert g \rVert) \lVert f - g \rVert$. -/
theorem norm_dvmCollisionOp_sub_le (L_v : ℝ) (N_v d_v : ℕ) (B : ℝ → ℝ → ℝ)
    (f g : VelGridIdx N_v d_v → ℝ) :
    ‖fun k ↦ dvmCollisionOp L_v B f f k - dvmCollisionOp L_v B g g k‖ ≤
      (2 * ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v, |dvmWeight L_v N_v B i j|) *
        (‖f‖ + ‖g‖) * ‖f - g‖ := by
  let W : ℝ := ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v, |dvmWeight L_v N_v B i j|
  have hW_nonneg : 0 ≤ W :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hW_nonneg)
    (add_nonneg (norm_nonneg f) (norm_nonneg g))) (norm_nonneg (f - g)))]
  intro k
  have hdiff : dvmCollisionOp L_v B f f k - dvmCollisionOp L_v B g g k =
      ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            (((f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)) *
                f (shiftVelIdx k j h.2.2.1) +
              g (shiftVelIdx k i h.2.1) *
                (f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1))) -
              ((f k - g k) * f (shiftVelIdx k (i + j) h.2.2.2) +
                g k * (f (shiftVelIdx k (i + j) h.2.2.2) - g (shiftVelIdx k (i + j) h.2.2.2))))
        else 0 := by
    simp only [dvmCollisionOp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · ring
    · ring
  rw [hdiff, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow : ∀ i ∈ dvmShiftBox N_v d_v,
      |∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              (((f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)) *
                  f (shiftVelIdx k j h.2.2.1) +
                g (shiftVelIdx k i h.2.1) *
                  (f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1))) -
                ((f k - g k) * f (shiftVelIdx k (i + j) h.2.2.2) +
                  g k * (f (shiftVelIdx k (i + j) h.2.2.2) -
                    g (shiftVelIdx k (i + j) h.2.2.2))))
          else 0| ≤
        (∑ j ∈ dvmShiftBox N_v d_v, |dvmWeight L_v N_v B i j|) *
          (2 * (‖f‖ + ‖g‖) * ‖f - g‖) := by
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with h
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : |f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)| ≤ ‖f - g‖ :=
        norm_le_pi_norm (f - g) _
      have h2 : |f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1)| ≤ ‖f - g‖ :=
        norm_le_pi_norm (f - g) _
      have h3 : |f k - g k| ≤ ‖f - g‖ := norm_le_pi_norm (f - g) k
      have h4 : |f (shiftVelIdx k (i + j) h.2.2.2) - g (shiftVelIdx k (i + j) h.2.2.2)| ≤
          ‖f - g‖ := norm_le_pi_norm (f - g) _
      have hf1 : |f (shiftVelIdx k j h.2.2.1)| ≤ ‖f‖ := norm_le_pi_norm f _
      have hf2 : |f (shiftVelIdx k (i + j) h.2.2.2)| ≤ ‖f‖ := norm_le_pi_norm f _
      have hg1 : |g (shiftVelIdx k i h.2.1)| ≤ ‖g‖ := norm_le_pi_norm g _
      have hg2 : |g k| ≤ ‖g‖ := norm_le_pi_norm g k
      calc
        |((f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)) *
              f (shiftVelIdx k j h.2.2.1) +
            g (shiftVelIdx k i h.2.1) *
              (f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1))) -
          ((f k - g k) * f (shiftVelIdx k (i + j) h.2.2.2) +
            g k * (f (shiftVelIdx k (i + j) h.2.2.2) - g (shiftVelIdx k (i + j) h.2.2.2)))|
            ≤ |(f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)) *
                  f (shiftVelIdx k j h.2.2.1) +
                g (shiftVelIdx k i h.2.1) *
                  (f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1))| +
              |(f k - g k) * f (shiftVelIdx k (i + j) h.2.2.2) +
                g k *
                  (f (shiftVelIdx k (i + j) h.2.2.2) - g (shiftVelIdx k (i + j) h.2.2.2))| :=
          abs_sub _ _
        _ ≤ (|f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)| *
                |f (shiftVelIdx k j h.2.2.1)| +
              |g (shiftVelIdx k i h.2.1)| *
                |f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1)|) +
            (|f k - g k| * |f (shiftVelIdx k (i + j) h.2.2.2)| +
              |g k| *
                |f (shiftVelIdx k (i + j) h.2.2.2) - g (shiftVelIdx k (i + j) h.2.2.2)|) :=
          add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
            ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
        _ ≤ (‖f - g‖ * ‖f‖ + ‖g‖ * ‖f - g‖) + (‖f - g‖ * ‖f‖ + ‖g‖ * ‖f - g‖) := by gcongr
        _ = 2 * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring
    · simp only [abs_zero]
      exact mul_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two (add_nonneg (norm_nonneg f) (norm_nonneg g)))
          (norm_nonneg (f - g)))
  calc
    ∑ i ∈ dvmShiftBox N_v d_v,
        |∑ j ∈ dvmShiftBox N_v d_v,
            if h : ValidDvmStencil k i j then
              dvmWeight L_v N_v B i j *
                (((f (shiftVelIdx k i h.2.1) - g (shiftVelIdx k i h.2.1)) *
                    f (shiftVelIdx k j h.2.2.1) +
                  g (shiftVelIdx k i h.2.1) *
                    (f (shiftVelIdx k j h.2.2.1) - g (shiftVelIdx k j h.2.2.1))) -
                  ((f k - g k) * f (shiftVelIdx k (i + j) h.2.2.2) +
                    g k * (f (shiftVelIdx k (i + j) h.2.2.2) -
                      g (shiftVelIdx k (i + j) h.2.2.2))))
            else 0| ≤
        ∑ i ∈ dvmShiftBox N_v d_v,
          (∑ j ∈ dvmShiftBox N_v d_v, |dvmWeight L_v N_v B i j|) *
            (2 * (‖f‖ + ‖g‖) * ‖f - g‖) := Finset.sum_le_sum hrow
    _ = W * (2 * (‖f‖ + ‖g‖) * ‖f - g‖) := (Finset.sum_mul _ _ _).symm
    _ = 2 * W * (‖f‖ + ‖g‖) * ‖f - g‖ := by ring

private lemma shiftVelIdx_ext {N_v d_v : ℕ} {k₁ k₂ : VelGridIdx N_v d_v} {s₁ s₂ : Fin d_v → ℤ}
    {h₁ : InVelGrid k₁ s₁} {h₂ : InVelGrid k₂ s₂}
    (hc : ∀ c : Fin d_v, (k₁ c : ℤ) + s₁ c = (k₂ c : ℤ) + s₂ c) :
    shiftVelIdx k₁ s₁ h₁ = shiftVelIdx k₂ s₂ h₂ := by
  ext c
  have heq : (((shiftVelIdx k₁ s₁ h₁ c : ℕ) : ℤ)) = (((shiftVelIdx k₂ s₂ h₂ c : ℕ) : ℤ)) := by
    rw [coe_shiftVelIdx, coe_shiftVelIdx, hc c]
  exact_mod_cast heq

private lemma shiftVelIdx_eq_self {N_v d_v : ℕ} {k k₀ : VelGridIdx N_v d_v} {s : Fin d_v → ℤ}
    {h : InVelGrid k s} (hc : ∀ c : Fin d_v, (k c : ℤ) + s c = (k₀ c : ℤ)) :
    shiftVelIdx k s h = k₀ := by
  ext c
  have heq : (((shiftVelIdx k s h c : ℕ) : ℤ)) = (k₀ c : ℤ) := by
    rw [coe_shiftVelIdx, hc c]
  exact_mod_cast heq

private lemma sum_valid_dvm_inv {L_v : ℝ} {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (invK : VelGridIdx N_v d_v → (Fin d_v → ℤ) → (Fin d_v → ℤ) → VelGridIdx N_v d_v)
    (invI invJ : (Fin d_v → ℤ) → (Fin d_v → ℤ) → (Fin d_v → ℤ))
    (hvalid : ∀ k i j, ValidDvmStencil k i j → ValidDvmStencil (invK k i j) (invI i j) (invJ i j))
    (hboxI : ∀ {i j}, i ∈ dvmShiftBox N_v d_v → invI i j ∈ dvmShiftBox N_v d_v)
    (hboxJ : ∀ {i j}, j ∈ dvmShiftBox N_v d_v → invJ i j ∈ dvmShiftBox N_v d_v)
    (hinvol : ∀ k i j, ValidDvmStencil k i j →
      invK (invK k i j) (invI i j) (invJ i j) = k ∧
        invI (invI i j) (invJ i j) = i ∧ invJ (invI i j) (invJ i j) = j)
    (hw : ∀ i j, dvmWeight L_v N_v B (invI i j) (invJ i j) = dvmWeight L_v N_v B i j)
    (Φ Ψ : VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → ℝ)
    (hΦΨ : ∀ k i j (h : ValidDvmStencil k i j)
        (h' : ValidDvmStencil (invK k i j) (invI i j) (invJ i j)),
      Φ (invK k i j) (shiftVelIdx (invK k i j) (invI i j) h'.2.1)
          (shiftVelIdx (invK k i j) (invJ i j) h'.2.2.1)
          (shiftVelIdx (invK k i j) (invI i j + invJ i j) h'.2.2.2) =
        Ψ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)) :
    (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if h : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          Φ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
      else 0) =
    ∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if h : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          Ψ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
      else 0 := by
  let P : Finset (VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ)) :=
    (Finset.univ : Finset (VelGridIdx N_v d_v)) ×ˢ dvmShiftBox N_v d_v ×ˢ dvmShiftBox N_v d_v
  let S : Finset (VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ)) :=
    P.filter (fun t ↦ ValidDvmStencil t.1 t.2.1 t.2.2)
  let F : VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ) → ℝ := fun t ↦
    if h : ValidDvmStencil t.1 t.2.1 t.2.2 then
      dvmWeight L_v N_v B t.2.1 t.2.2 *
        Φ t.1 (shiftVelIdx t.1 t.2.1 h.2.1) (shiftVelIdx t.1 t.2.2 h.2.2.1)
          (shiftVelIdx t.1 (t.2.1 + t.2.2) h.2.2.2)
    else 0
  let G : VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ) → ℝ := fun t ↦
    if h : ValidDvmStencil t.1 t.2.1 t.2.2 then
      dvmWeight L_v N_v B t.2.1 t.2.2 *
        Ψ t.1 (shiftVelIdx t.1 t.2.1 h.2.1) (shiftVelIdx t.1 t.2.2 h.2.2.1)
          (shiftVelIdx t.1 (t.2.1 + t.2.2) h.2.2.2)
    else 0
  have hsum_eq : ∀ H : VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ) → ℝ,
      (∀ t, ¬ ValidDvmStencil t.1 t.2.1 t.2.2 → H t = 0) →
      (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        H (k, i, j)) = ∑ t ∈ S, H t := by
    intro H hH0
    have hprod : (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v,
        ∑ j ∈ dvmShiftBox N_v d_v, H (k, i, j)) = ∑ t ∈ P, H t := by
      have h1 : (∑ t ∈ P, H t) =
          ∑ k : VelGridIdx N_v d_v, ∑ p ∈ dvmShiftBox N_v d_v ×ˢ dvmShiftBox N_v d_v,
            H (k, p) := Finset.sum_product (Finset.univ : Finset (VelGridIdx N_v d_v))
              (dvmShiftBox N_v d_v ×ˢ dvmShiftBox N_v d_v) H
      rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (Finset.sum_product (dvmShiftBox N_v d_v) (dvmShiftBox N_v d_v)
        (fun p ↦ H (k, p))).symm
    have hfilt : ∑ t ∈ S, H t = ∑ t ∈ P, if ValidDvmStencil t.1 t.2.1 t.2.2 then H t else 0 := by
      simpa only [S] using
        (Finset.sum_filter (p := fun t ↦ ValidDvmStencil t.1 t.2.1 t.2.2) (f := H) (s := P))
    rw [hprod, hfilt]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : ValidDvmStencil t.1 t.2.1 t.2.2
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hH0 t h]
  have hL : (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      F (k, i, j)) = ∑ t ∈ S, F t := hsum_eq F fun t ht ↦ by
    simp only [F, dite_eq_right_iff]; exact fun hn ↦ (ht hn).elim
  have hR : (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      G (k, i, j)) = ∑ t ∈ S, G t := hsum_eq G fun t ht ↦ by
    simp only [G, dite_eq_right_iff]; exact fun hn ↦ (ht hn).elim
  change (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v, F (k, i, j)) =
      ∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v, G (k, i, j)
  rw [hL, hR]
  let inv : VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ) →
      VelGridIdx N_v d_v × (Fin d_v → ℤ) × (Fin d_v → ℤ) := fun t ↦
    (invK t.1 t.2.1 t.2.2, invI t.2.1 t.2.2, invJ t.2.1 t.2.2)
  refine Finset.sum_bij' (fun t _ ↦ inv t) (fun t _ ↦ inv t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    rcases ht with ⟨⟨_, hi, hj⟩, hval⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, hboxI hi, hboxJ hj⟩, hvalid t.1 t.2.1 t.2.2 hval⟩
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    rcases ht with ⟨⟨_, hi, hj⟩, hval⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, hboxI hi, hboxJ hj⟩, hvalid t.1 t.2.1 t.2.2 hval⟩
  · intro t ht
    rw [Finset.mem_filter] at ht
    rcases hinvol t.1 t.2.1 t.2.2 ht.2 with ⟨hk, hi, hj⟩
    exact Prod.ext hk (Prod.ext hi hj)
  · intro t ht
    rw [Finset.mem_filter] at ht
    rcases hinvol t.1 t.2.1 t.2.2 ht.2 with ⟨hk, hi, hj⟩
    exact Prod.ext hk (Prod.ext hi hj)
  · intro t ht
    rw [Finset.mem_filter] at ht
    have hval := ht.2
    have hval' := hvalid t.1 t.2.1 t.2.2 hval
    dsimp only [F, G]
    rw [dite_eq_left hval, dite_eq_left hval']
    change dvmWeight L_v N_v B t.2.1 t.2.2 *
        Φ t.1 (shiftVelIdx t.1 t.2.1 hval.2.1) (shiftVelIdx t.1 t.2.2 hval.2.2.1)
          (shiftVelIdx t.1 (t.2.1 + t.2.2) hval.2.2.2) =
      dvmWeight L_v N_v B (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2) *
        Ψ (invK t.1 t.2.1 t.2.2)
          (shiftVelIdx (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) hval'.2.1)
          (shiftVelIdx (invK t.1 t.2.1 t.2.2) (invJ t.2.1 t.2.2) hval'.2.2.1)
          (shiftVelIdx (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2 + invJ t.2.1 t.2.2) hval'.2.2.2)
    have hΦΨ' : Φ t.1 (shiftVelIdx t.1 t.2.1 hval.2.1) (shiftVelIdx t.1 t.2.2 hval.2.2.1)
          (shiftVelIdx t.1 (t.2.1 + t.2.2) hval.2.2.2) =
        Ψ (invK t.1 t.2.1 t.2.2)
          (shiftVelIdx (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) hval'.2.1)
          (shiftVelIdx (invK t.1 t.2.1 t.2.2) (invJ t.2.1 t.2.2) hval'.2.2.1)
          (shiftVelIdx (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2 + invJ t.2.1 t.2.2)
            hval'.2.2.2) := by
      rcases hinvol t.1 t.2.1 t.2.2 hval with ⟨hk, hi, hj⟩
      have hval'' : ValidDvmStencil
          (invK (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2))
          (invI (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2))
          (invJ (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2)) := by rw [hk, hi, hj]; exact hval
      have h1 := hΦΨ (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2) hval' hval''
      have s0 : invK (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2) = t.1 := hk
      have s1 : shiftVelIdx (invK (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2))
          (invI (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2)) hval''.2.1 =
          shiftVelIdx t.1 t.2.1 hval.2.1 :=
        shiftVelIdx_ext fun c ↦ by rw [hk, hi]
      have s2 : shiftVelIdx (invK (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2))
          (invJ (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2)) hval''.2.2.1 =
          shiftVelIdx t.1 t.2.2 hval.2.2.1 :=
        shiftVelIdx_ext fun c ↦ by rw [hk, hj]
      have s3 : shiftVelIdx (invK (invK t.1 t.2.1 t.2.2) (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2))
          (invI (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2) +
            invJ (invI t.2.1 t.2.2) (invJ t.2.1 t.2.2)) hval''.2.2.2 =
          shiftVelIdx t.1 (t.2.1 + t.2.2) hval.2.2.2 :=
        shiftVelIdx_ext fun c ↦ by rw [hk, hi, hj]
      simpa only [s0, s1, s2, s3] using h1
    rw [hw t.2.1 t.2.2, hΦΨ']

private lemma validDvmStencil_swap_k {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (i j : Fin d_v → ℤ)
    (h : ValidDvmStencil k i j) : ValidDvmStencil (shiftVelIdx k (i + j) h.2.2.2) (-i) (-j) := by
  refine ⟨by simpa using h.1, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · have := (k c).isLt; have := h.2.2.1 c; have := h.2.2.2 c
    rw [coe_shiftVelIdx, Pi.add_apply, Pi.neg_apply]; omega
  · have := (k c).isLt; have := h.2.1 c; have := h.2.2.2 c
    rw [coe_shiftVelIdx, Pi.add_apply, Pi.neg_apply]; omega
  · have hc := h.2.2.2 c
    rw [Pi.add_apply] at hc
    rw [coe_shiftVelIdx, Pi.add_apply, Pi.add_apply, Pi.neg_apply, Pi.neg_apply]; omega

private lemma validDvmStencil_swap_i {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (i j : Fin d_v → ℤ)
    (h : ValidDvmStencil k i j) : ValidDvmStencil (shiftVelIdx k i h.2.1) (-i) j := by
  refine ⟨by simpa using h.1, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · have := (k c).isLt; have := h.2.1 c; rw [coe_shiftVelIdx, Pi.neg_apply]; omega
  · have hij := h.2.2.2 c
    rw [Pi.add_apply] at hij
    rw [coe_shiftVelIdx]; omega
  · have := h.2.2.1 c; rw [coe_shiftVelIdx, Pi.add_apply, Pi.neg_apply]; omega

private lemma validDvmStencil_swap_j {N_v d_v : ℕ} (k : VelGridIdx N_v d_v) (i j : Fin d_v → ℤ)
    (h : ValidDvmStencil k i j) : ValidDvmStencil (shiftVelIdx k j h.2.2.1) i (-j) := by
  refine ⟨by simpa using h.1, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · have hij := h.2.2.2 c
    rw [Pi.add_apply] at hij
    rw [coe_shiftVelIdx]; omega
  · have := (k c).isLt; have := h.2.2.1 c; rw [coe_shiftVelIdx, Pi.neg_apply]; omega
  · have := h.2.1 c; rw [coe_shiftVelIdx, Pi.add_apply, Pi.neg_apply]; omega

/-- Exact four-corner weak-form symmetrization identity for the Carleman DVM collision operator:
$\sum_k \varphi_k Q_{\mathrm{DVM}}(f, f)_k = \frac{1}{4} \sum_{k, i, j} w_{i, j}
(f_{k + i} f_{k + j} - f_k f_{k + i + j}) (\varphi_k + \varphi_{k + i + j} - \varphi_{k + i}
- \varphi_{k + j})$. -/
theorem sum_mul_dvmCollisionOp (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (φ f : VelGridIdx N_v d_v → ℝ) :
    (∑ k : VelGridIdx N_v d_v, φ k * dvmCollisionOp L_v B f f k) =
      (1 / 4 : ℝ) * ∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v,
        ∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              (f (shiftVelIdx k i h.2.1) * f (shiftVelIdx k j h.2.2.1) -
                f k * f (shiftVelIdx k (i + j) h.2.2.2)) *
              (φ k + φ (shiftVelIdx k (i + j) h.2.2.2) -
                φ (shiftVelIdx k i h.2.1) - φ (shiftVelIdx k j h.2.2.1))
          else 0 := by
  let Φ₀ : VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → ℝ :=
    fun k ki kj kij ↦ (f ki * f kj - f k * f kij) * φ k
  let Φ₁ : VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → ℝ :=
    fun k ki kj kij ↦ (f ki * f kj - f k * f kij) * φ kij
  let Φ₂ : VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → ℝ :=
    fun k ki kj kij ↦ -((f ki * f kj - f k * f kij) * φ ki)
  let Φ₃ : VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → VelGridIdx N_v d_v → ℝ :=
    fun k ki kj kij ↦ -((f ki * f kj - f k * f kij) * φ kj)
  have h0 : (∑ k : VelGridIdx N_v d_v, φ k * dvmCollisionOp L_v B f f k) =
      ∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            Φ₀ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
        else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dvmCollisionOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · simp only [Φ₀]; ring
    · rw [mul_zero]
  have h1 : (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if h : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          Φ₀ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
      else 0) =
      ∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            Φ₁ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
        else 0 := by
    let invK (k : VelGridIdx N_v d_v) (i j : Fin d_v → ℤ) : VelGridIdx N_v d_v :=
      if h : InVelGrid k (i + j) then shiftVelIdx k (i + j) h else k
    refine sum_valid_dvm_inv (L_v := L_v) B invK (fun i _ ↦ -i) (fun _ j ↦ -j)
      (fun k i j h ↦ ?_)
      (fun {i _} hi ↦ neg_mem_dvmShiftBox_iff.mpr hi)
      (fun {_ j} hj ↦ neg_mem_dvmShiftBox_iff.mpr hj)
      (fun k i j h ↦ ?_) (fun i j ↦ by simp) Φ₀ Φ₁ (fun k i j h h' ↦ ?_)
    · have hinv : invK k i j = shiftVelIdx k (i + j) h.2.2.2 := dite_eq_left h.2.2.2
      rw [hinv]; exact validDvmStencil_swap_k k i j h
    · have hk := validDvmStencil_swap_k k i j h
      have hinv1 : invK k i j = shiftVelIdx k (i + j) h.2.2.2 := dite_eq_left h.2.2.2
      have hinv2 : invK (shiftVelIdx k (i + j) h.2.2.2) (-i) (-j) =
          shiftVelIdx (shiftVelIdx k (i + j) h.2.2.2) (-i + -j) hk.2.2.2 := dite_eq_left hk.2.2.2
      refine ⟨?_, neg_neg i, neg_neg j⟩
      rw [hinv1, hinv2]
      exact shiftVelIdx_eq_self fun c ↦ by rw [coe_shiftVelIdx]; simp; ring
    · have hinv : invK k i j = shiftVelIdx k (i + j) h.2.2.2 := dite_eq_left h.2.2.2
      have s1 : shiftVelIdx (invK k i j) (-i) h'.2.1 = shiftVelIdx k j h.2.2.1 :=
        shiftVelIdx_ext fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp; ring
      have s2 : shiftVelIdx (invK k i j) (-j) h'.2.2.1 = shiftVelIdx k i h.2.1 :=
        shiftVelIdx_ext fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp; ring
      have s3 : shiftVelIdx (invK k i j) (-i + -j) h'.2.2.2 = k :=
        shiftVelIdx_eq_self fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp; ring
      simp only [Φ₀, Φ₁, s1, s2, s3, hinv]; ring
  have h2 : (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if h : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          Φ₀ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
      else 0) =
      ∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            Φ₂ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
        else 0 := by
    let invK (k : VelGridIdx N_v d_v) (i _ : Fin d_v → ℤ) : VelGridIdx N_v d_v :=
      if h : InVelGrid k i then shiftVelIdx k i h else k
    refine sum_valid_dvm_inv (L_v := L_v) B invK (fun i _ ↦ -i) (fun _ j ↦ j)
      (fun k i j h ↦ ?_)
      (fun {i _} hi ↦ neg_mem_dvmShiftBox_iff.mpr hi) (fun {_ _} hj ↦ hj)
      (fun k i j h ↦ ?_) (fun i j ↦ by simp) Φ₀ Φ₂ (fun k i j h h' ↦ ?_)
    · have hinv : invK k i j = shiftVelIdx k i h.2.1 := dite_eq_left h.2.1
      rw [hinv]; exact validDvmStencil_swap_i k i j h
    · have hk := validDvmStencil_swap_i k i j h
      have hinv1 : invK k i j = shiftVelIdx k i h.2.1 := dite_eq_left h.2.1
      have hinv2 : invK (shiftVelIdx k i h.2.1) (-i) j =
          shiftVelIdx (shiftVelIdx k i h.2.1) (-i) hk.2.1 := dite_eq_left hk.2.1
      refine ⟨?_, neg_neg i, rfl⟩
      rw [hinv1, hinv2]
      exact shiftVelIdx_eq_self fun c ↦ by rw [coe_shiftVelIdx]; simp
    · have hinv : invK k i j = shiftVelIdx k i h.2.1 := dite_eq_left h.2.1
      have s1 : shiftVelIdx (invK k i j) (-i) h'.2.1 = k :=
        shiftVelIdx_eq_self fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp
      have s2 : shiftVelIdx (invK k i j) j h'.2.2.1 = shiftVelIdx k (i + j) h.2.2.2 :=
        shiftVelIdx_ext fun c ↦ by simp only [hinv, coe_shiftVelIdx, Pi.add_apply]; ring
      have s3 : shiftVelIdx (invK k i j) (-i + j) h'.2.2.2 = shiftVelIdx k j h.2.2.1 :=
        shiftVelIdx_ext fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp
      simp only [Φ₀, Φ₂, s1, s2, s3, hinv]; ring
  have h3 : (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if h : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          Φ₀ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
      else 0) =
      ∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            Φ₃ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
        else 0 := by
    let invK (k : VelGridIdx N_v d_v) (_ j : Fin d_v → ℤ) : VelGridIdx N_v d_v :=
      if h : InVelGrid k j then shiftVelIdx k j h else k
    refine sum_valid_dvm_inv (L_v := L_v) B invK (fun i _ ↦ i) (fun _ j ↦ -j)
      (fun k i j h ↦ ?_)
      (fun {i _} hi ↦ hi) (fun {_ j} hj ↦ neg_mem_dvmShiftBox_iff.mpr hj)
      (fun k i j h ↦ ?_) (fun i j ↦ by simp) Φ₀ Φ₃ (fun k i j h h' ↦ ?_)
    · have hinv : invK k i j = shiftVelIdx k j h.2.2.1 := dite_eq_left h.2.2.1
      rw [hinv]; exact validDvmStencil_swap_j k i j h
    · have hk := validDvmStencil_swap_j k i j h
      have hinv1 : invK k i j = shiftVelIdx k j h.2.2.1 := dite_eq_left h.2.2.1
      have hinv2 : invK (shiftVelIdx k j h.2.2.1) i (-j) =
          shiftVelIdx (shiftVelIdx k j h.2.2.1) (-j) hk.2.2.1 := dite_eq_left hk.2.2.1
      refine ⟨?_, rfl, neg_neg j⟩
      rw [hinv1, hinv2]
      exact shiftVelIdx_eq_self fun c ↦ by rw [coe_shiftVelIdx]; simp
    · have hinv : invK k i j = shiftVelIdx k j h.2.2.1 := dite_eq_left h.2.2.1
      have s1 : shiftVelIdx (invK k i j) i h'.2.1 = shiftVelIdx k (i + j) h.2.2.2 :=
        shiftVelIdx_ext fun c ↦ by simp only [hinv, coe_shiftVelIdx, Pi.add_apply]; ring
      have s2 : shiftVelIdx (invK k i j) (-j) h'.2.2.1 = k :=
        shiftVelIdx_eq_self fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp
      have s3 : shiftVelIdx (invK k i j) (i + -j) h'.2.2.2 = shiftVelIdx k i h.2.1 :=
        shiftVelIdx_ext fun c ↦ by simp only [hinv, coe_shiftVelIdx]; simp; ring
      simp only [Φ₀, Φ₃, s1, s2, s3, hinv]; ring
  have hcombine :
      (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
        if h : ValidDvmStencil k i j then
          dvmWeight L_v N_v B i j *
            (f (shiftVelIdx k i h.2.1) * f (shiftVelIdx k j h.2.2.1) -
              f k * f (shiftVelIdx k (i + j) h.2.2.2)) *
            (φ k + φ (shiftVelIdx k (i + j) h.2.2.2) -
              φ (shiftVelIdx k i h.2.1) - φ (shiftVelIdx k j h.2.2.1))
        else 0) = 4 * ∑ k, φ k * dvmCollisionOp L_v B f f k := by
    have hsum4 :
        (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              (f (shiftVelIdx k i h.2.1) * f (shiftVelIdx k j h.2.2.1) -
                f k * f (shiftVelIdx k (i + j) h.2.2.2)) *
              (φ k + φ (shiftVelIdx k (i + j) h.2.2.2) -
                φ (shiftVelIdx k i h.2.1) - φ (shiftVelIdx k j h.2.2.1))
          else 0) =
        (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              Φ₀ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
          else 0) +
        (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              Φ₁ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
          else 0) +
        (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              Φ₂ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
          else 0) +
        (∑ k, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
          if h : ValidDvmStencil k i j then
            dvmWeight L_v N_v B i j *
              Φ₃ k (shiftVelIdx k i h.2.1) (shiftVelIdx k j h.2.2.1) (shiftVelIdx k (i + j) h.2.2.2)
          else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · simp only [Φ₀, Φ₁, Φ₂, Φ₃]; ring
      · ring
    rw [hsum4, ← h1, ← h2, ← h3, ← h0]
    ring
  linarith

private lemma dvm_stencil_conservation_linear (L_v : ℝ) {N_v d_v : ℕ} (k : VelGridIdx N_v d_v)
    (i j : Fin d_v → ℤ) (h : ValidDvmStencil k i j) :
    velGridPoint L_v N_v k + velGridPoint L_v N_v (shiftVelIdx k (i + j) h.2.2.2) -
      velGridPoint L_v N_v (shiftVelIdx k i h.2.1) -
      velGridPoint L_v N_v (shiftVelIdx k j h.2.2.1) = 0 := by
  ext c
  have h1 : ((shiftVelIdx k i h.2.1 c : ℕ) : ℝ) = (k c : ℝ) + (i c : ℝ) := by
    exact_mod_cast coe_shiftVelIdx k i h.2.1 c
  have h2 : ((shiftVelIdx k j h.2.2.1 c : ℕ) : ℝ) = (k c : ℝ) + (j c : ℝ) := by
    exact_mod_cast coe_shiftVelIdx k j h.2.2.1 c
  have h3 : ((shiftVelIdx k (i + j) h.2.2.2 c : ℕ) : ℝ) = (k c : ℝ) + ((i c : ℝ) + (j c : ℝ)) := by
    have hcast : (((shiftVelIdx k (i + j) h.2.2.2 c : ℕ) : ℤ)) = (k c : ℤ) + (i c + j c) :=
      coe_shiftVelIdx k (i + j) h.2.2.2 c
    exact_mod_cast hcast
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, velGridPoint_apply,
    velGridCoord_apply, h1, h2, h3]
  ring

private lemma dvm_stencil_conservation_norm_sq (L_v : ℝ) {N_v d_v : ℕ} (k : VelGridIdx N_v d_v)
    (i j : Fin d_v → ℤ) (h : ValidDvmStencil k i j) :
    ‖velGridPoint L_v N_v k‖ ^ 2 + ‖velGridPoint L_v N_v (shiftVelIdx k (i + j) h.2.2.2)‖ ^ 2 -
      ‖velGridPoint L_v N_v (shiftVelIdx k i h.2.1)‖ ^ 2 -
      ‖velGridPoint L_v N_v (shiftVelIdx k j h.2.2.1)‖ ^ 2 = 0 := by
  rw [velGridPoint_shiftVelIdx, velGridPoint_shiftVelIdx, velGridPoint_shiftVelIdx]
  have hvec : velShiftVec L_v N_v (i + j) = velShiftVec L_v N_v i + velShiftVec L_v N_v j := by
    ext c
    simp only [velShiftVec, Pi.add_apply, Int.cast_add, PiLp.add_apply]
    ring
  rw [hvec]
  have horth : inner ℝ (velShiftVec L_v N_v i) (velShiftVec L_v N_v j) = 0 :=
    inner_velShiftVec_eq_zero L_v N_v (mem_orthLattice.mpr h.1)
  have h1 : ‖velGridPoint L_v N_v k + (velShiftVec L_v N_v i + velShiftVec L_v N_v j)‖ ^ 2 =
      ‖velGridPoint L_v N_v k‖ ^ 2 + 2 * inner ℝ (velGridPoint L_v N_v k)
        (velShiftVec L_v N_v i + velShiftVec L_v N_v j) +
        ‖velShiftVec L_v N_v i + velShiftVec L_v N_v j‖ ^ 2 := norm_add_sq_real _ _
  have h2 : ‖velShiftVec L_v N_v i + velShiftVec L_v N_v j‖ ^ 2 =
      ‖velShiftVec L_v N_v i‖ ^ 2 + ‖velShiftVec L_v N_v j‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have h3 : ‖velGridPoint L_v N_v k + velShiftVec L_v N_v i‖ ^ 2 =
      ‖velGridPoint L_v N_v k‖ ^ 2 +
        2 * inner ℝ (velGridPoint L_v N_v k) (velShiftVec L_v N_v i) +
        ‖velShiftVec L_v N_v i‖ ^ 2 := norm_add_sq_real _ _
  have h4 : ‖velGridPoint L_v N_v k + velShiftVec L_v N_v j‖ ^ 2 =
      ‖velGridPoint L_v N_v k‖ ^ 2 +
        2 * inner ℝ (velGridPoint L_v N_v k) (velShiftVec L_v N_v j) +
        ‖velShiftVec L_v N_v j‖ ^ 2 := norm_add_sq_real _ _
  rw [h1, h2, h3, h4, inner_add_right]
  ring

/-- Exact discrete mass conservation $\sum_k \mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(f, f)_k = 0$
on every finite tensor-product velocity mesh. -/
theorem sum_dvmCollisionOp_eq_zero (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f : VelGridIdx N_v d_v → ℝ) :
    (∑ k : VelGridIdx N_v d_v, dvmCollisionOp L_v B f f k) = 0 := by
  have h := sum_mul_dvmCollisionOp L_v B (fun _ ↦ 1) f
  simp only [one_mul] at h
  rw [h]
  have hzero : (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if hst : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          (f (shiftVelIdx k i hst.2.1) * f (shiftVelIdx k j hst.2.2.1) -
            f k * f (shiftVelIdx k (i + j) hst.2.2.2)) * (1 + 1 - 1 - 1)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hzero, mul_zero]

/-- Exact discrete momentum conservation
$\sum_k \mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(f, f)_k \, v_k = 0$ on every finite
tensor-product velocity mesh. -/
theorem sum_dvmCollisionOp_smul_velGridPoint_eq_zero (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f : VelGridIdx N_v d_v → ℝ) :
    (∑ k : VelGridIdx N_v d_v, dvmCollisionOp L_v B f f k • velGridPoint L_v N_v k) = 0 := by
  ext c
  have h := sum_mul_dvmCollisionOp L_v B (fun k ↦ velGridPoint L_v N_v k c) f
  have hzero : (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if hst : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          (f (shiftVelIdx k i hst.2.1) * f (shiftVelIdx k j hst.2.2.1) -
            f k * f (shiftVelIdx k (i + j) hst.2.2.2)) *
          (velGridPoint L_v N_v k c + velGridPoint L_v N_v (shiftVelIdx k (i + j) hst.2.2.2) c -
            velGridPoint L_v N_v (shiftVelIdx k i hst.2.1) c -
            velGridPoint L_v N_v (shiftVelIdx k j hst.2.2.1) c)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hst
    · have hlin := congr_arg (fun v : VelSpace d_v ↦ v c)
        (dvm_stencil_conservation_linear L_v k i j hst)
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hlin
      rw [hlin, mul_zero]
    · rfl
  rw [hzero, mul_zero] at h
  simp only [PiLp.zero_apply]
  rw [← h]
  have hsum_apply : ∀ (s : Finset (VelGridIdx N_v d_v)) (g : VelGridIdx N_v d_v → VelSpace d_v),
      (∑ k ∈ s, g k) c = ∑ k ∈ s, g k c := fun s g ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp only [Finset.sum_cons, PiLp.add_apply, ih]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Exact discrete kinetic energy conservation
$\sum_k \lVert v_k \rVert^2 \mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(f, f)_k = 0$ on every finite
tensor-product velocity mesh. -/
theorem sum_norm_sq_mul_dvmCollisionOp_eq_zero (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (f : VelGridIdx N_v d_v → ℝ) :
    (∑ k : VelGridIdx N_v d_v, ‖velGridPoint L_v N_v k‖ ^ 2 * dvmCollisionOp L_v B f f k) = 0 := by
  have h := sum_mul_dvmCollisionOp L_v B (fun k ↦ ‖velGridPoint L_v N_v k‖ ^ 2) f
  have hzero : (∑ k : VelGridIdx N_v d_v, ∑ i ∈ dvmShiftBox N_v d_v, ∑ j ∈ dvmShiftBox N_v d_v,
      if hst : ValidDvmStencil k i j then
        dvmWeight L_v N_v B i j *
          (f (shiftVelIdx k i hst.2.1) * f (shiftVelIdx k j hst.2.2.1) -
            f k * f (shiftVelIdx k (i + j) hst.2.2.2)) *
          (‖velGridPoint L_v N_v k‖ ^ 2 +
            ‖velGridPoint L_v N_v (shiftVelIdx k (i + j) hst.2.2.2)‖ ^ 2 -
            ‖velGridPoint L_v N_v (shiftVelIdx k i hst.2.1)‖ ^ 2 -
            ‖velGridPoint L_v N_v (shiftVelIdx k j hst.2.2.1)‖ ^ 2)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hst
    · rw [dvm_stencil_conservation_norm_sq L_v k i j hst, mul_zero]
    · rfl
  rw [hzero, mul_zero] at h
  exact h

/-- Discrete Boltzmann $H$-theorem: for every non-negative collision kernel $B \ge 0$, every
strictly positive grid distribution $f > 0$, and $L_v > 0$,
$\sum_k \log(f_k) \, \mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(f, f)_k \le 0$. -/
theorem sum_log_mul_dvmCollisionOp_nonpos {L_v : ℝ} {N_v d_v : ℕ} {B : ℝ → ℝ → ℝ}
    {f : VelGridIdx N_v d_v → ℝ} (hB : ∀ r s, 0 ≤ B r s) (hf : ∀ k, 0 < f k) (hL : 0 < L_v) :
    (∑ k : VelGridIdx N_v d_v, Real.log (f k) * dvmCollisionOp L_v B f f k) ≤ 0 := by
  rw [sum_mul_dvmCollisionOp L_v B (fun k ↦ Real.log (f k)) f]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  split_ifs with h
  · have hw : 0 ≤ dvmWeight L_v N_v B i j := dvmWeight_nonneg hL.le N_v hB i j
    set a := f (shiftVelIdx k i h.2.1) * f (shiftVelIdx k j h.2.2.1)
    set b := f k * f (shiftVelIdx k (i + j) h.2.2.2)
    have ha : 0 < a := mul_pos (hf _) (hf _)
    have hb : 0 < b := mul_pos (hf _) (hf _)
    have hlog : Real.log (f k) + Real.log (f (shiftVelIdx k (i + j) h.2.2.2)) -
        Real.log (f (shiftVelIdx k i h.2.1)) - Real.log (f (shiftVelIdx k j h.2.2.1)) =
        Real.log (b / a) := by
      rw [Real.log_div hb.ne' ha.ne', Real.log_mul (hf _).ne' (hf _).ne',
        Real.log_mul (hf _).ne' (hf _).ne']
      ring
    rw [hlog, mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos hw ?_
    rcases le_total a b with hab | hba
    · have hlog_nonneg : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hlog_nonneg
    · have hlog_nonpos : Real.log (b / a) ≤ 0 :=
        Real.log_nonpos (div_pos hb ha).le ((div_le_one ha).mpr hba)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba) hlog_nonpos
  · exact le_rfl

/-- Exponential discrete collision-invariant Maxwellian profile on the velocity grid:
$M_\theta(v_k) = \exp(\theta_0 + \langle \theta_v, v_k \rangle + \theta_e \lVert v_k \rVert^2)$. -/
noncomputable def expGridMaxwellian (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (θ₀ : ℝ)
    (θ_v : VelSpace d_v) (θ_e : ℝ) (k : VelGridIdx N_v d_v) : ℝ :=
  Real.exp (θ₀ + inner ℝ θ_v (velGridPoint L_v N_v k) + θ_e * ‖velGridPoint L_v N_v k‖ ^ 2)

/-- Unfolding identity for `expGridMaxwellian`. -/
theorem expGridMaxwellian_def (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (θ₀ : ℝ)
    (θ_v : VelSpace d_v) (θ_e : ℝ) (k : VelGridIdx N_v d_v) :
    expGridMaxwellian L_v N_v θ₀ θ_v θ_e k =
      Real.exp (θ₀ + inner ℝ θ_v (velGridPoint L_v N_v k) +
        θ_e * ‖velGridPoint L_v N_v k‖ ^ 2) := rfl

@[simp, grind =]
lemma expGridMaxwellian_apply (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (θ₀ : ℝ)
    (θ_v : VelSpace d_v) (θ_e : ℝ) (k : VelGridIdx N_v d_v) :
    expGridMaxwellian L_v N_v θ₀ θ_v θ_e k =
      Real.exp (θ₀ + inner ℝ θ_v (velGridPoint L_v N_v k) +
        θ_e * ‖velGridPoint L_v N_v k‖ ^ 2) := rfl

lemma expGridMaxwellian_pos (L_v : ℝ) (N_v : ℕ) {d_v : ℕ} (θ₀ : ℝ) (θ_v : VelSpace d_v)
    (θ_e : ℝ) (k : VelGridIdx N_v d_v) :
    0 < expGridMaxwellian L_v N_v θ₀ θ_v θ_e k :=
  Real.exp_pos _

/-- Exact vanishing $\mathcal{Q}^{\mathrm{DVM}}_{\mathrm{NB}}(M_\theta, M_\theta) = 0$ on every
exponential discrete Maxwellian profile. -/
@[simp]
theorem dvmCollisionOp_expGridMaxwellian (L_v : ℝ) {N_v d_v : ℕ} (B : ℝ → ℝ → ℝ)
    (θ₀ : ℝ) (θ_v : VelSpace d_v) (θ_e : ℝ) :
    dvmCollisionOp L_v B (expGridMaxwellian L_v N_v θ₀ θ_v θ_e)
      (expGridMaxwellian L_v N_v θ₀ θ_v θ_e) = 0 := by
  ext k
  simp only [dvmCollisionOp, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h
  · have hlin := dvm_stencil_conservation_linear L_v k i j h
    have hsq := dvm_stencil_conservation_norm_sq L_v k i j h
    have hexp : expGridMaxwellian L_v N_v θ₀ θ_v θ_e (shiftVelIdx k i h.2.1) *
          expGridMaxwellian L_v N_v θ₀ θ_v θ_e (shiftVelIdx k j h.2.2.1) =
        expGridMaxwellian L_v N_v θ₀ θ_v θ_e k *
          expGridMaxwellian L_v N_v θ₀ θ_v θ_e (shiftVelIdx k (i + j) h.2.2.2) := by
      simp only [expGridMaxwellian, ← Real.exp_add]
      congr 1
      have hvec : velGridPoint L_v N_v (shiftVelIdx k i h.2.1) +
            velGridPoint L_v N_v (shiftVelIdx k j h.2.2.1) =
          velGridPoint L_v N_v k + velGridPoint L_v N_v (shiftVelIdx k (i + j) h.2.2.2) := by
        rw [← sub_eq_zero]
        have hlin' : velGridPoint L_v N_v (shiftVelIdx k i h.2.1) +
              velGridPoint L_v N_v (shiftVelIdx k j h.2.2.1) -
            (velGridPoint L_v N_v k + velGridPoint L_v N_v (shiftVelIdx k (i + j) h.2.2.2)) =
            -(velGridPoint L_v N_v k + velGridPoint L_v N_v (shiftVelIdx k (i + j) h.2.2.2) -
              velGridPoint L_v N_v (shiftVelIdx k i h.2.1) -
              velGridPoint L_v N_v (shiftVelIdx k j h.2.2.1)) := by abel
        rw [hlin', hlin, neg_zero]
      have hinn : inner ℝ θ_v (velGridPoint L_v N_v (shiftVelIdx k i h.2.1)) +
            inner ℝ θ_v (velGridPoint L_v N_v (shiftVelIdx k j h.2.2.1)) =
          inner ℝ θ_v (velGridPoint L_v N_v k) +
            inner ℝ θ_v (velGridPoint L_v N_v (shiftVelIdx k (i + j) h.2.2.2)) := by
        rw [← inner_add_right, ← inner_add_right, hvec]
      linear_combination hinn - θ_e * hsq
    rw [hexp, sub_self, mul_zero]
  · rfl

/-- Restriction of any continuous two-dimensional Maxwellian profile $M_{\rho, u, T}$ (with
$\rho > 0$ and $T > 0$) to the discrete velocity grid lies in the exact kernel of
`dvmCollisionOp`. -/
theorem dvmCollisionOp_maxwellianProfile2D (L_v : ℝ) {N_v : ℕ} (B : ℝ → ℝ → ℝ)
    {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : VelSpace 2) :
    dvmCollisionOp L_v B (fun k ↦ maxwellianProfile2D ρ u T (velGridPoint L_v N_v k))
      (fun k ↦ maxwellianProfile2D ρ u T (velGridPoint L_v N_v k)) = 0 := by
  let θ₀ : ℝ := Real.log (ρ / (2 * Real.pi * T)) - ‖u‖ ^ 2 / (2 * T)
  let θ_v : VelSpace 2 := (1 / T) • u
  let θ_e : ℝ := -(1 / (2 * T))
  have hrew : (fun k : VelGridIdx N_v 2 ↦ maxwellianProfile2D ρ u T (velGridPoint L_v N_v k)) =
      expGridMaxwellian L_v N_v θ₀ θ_v θ_e := by
    ext k
    have hcoeff : 0 < ρ / (2 * Real.pi * T) := by positivity
    simp only [maxwellianProfile2D_apply, expGridMaxwellian, θ₀, θ_v, θ_e, norm_sub_sq_real,
      inner_smul_left, conj_trivial, real_inner_comm u]
    conv_lhs => rw [← Real.exp_log hcoeff, ← Real.exp_add]
    congr 1
    field_simp [hT.ne']
    ring
  rw [hrew]
  exact dvmCollisionOp_expGridMaxwellian L_v B θ₀ θ_v θ_e

end Papers.arxiv_2507_19945
