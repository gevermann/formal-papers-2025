module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# 2D Lattices Associated to Generalized Bicycle Codes and Shortest Vector Norm

This module formalizes the two-dimensional integer sublattices associated to $(2, 2)$-Generalized
Bicycle codes, their explicit basis representation
$\mathbb{L} = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1) \subseteq \mathbb{R}^2$,
the basis-independence of the 2D lattice determinant $|\det(e_1, e_2)|$, the quotient group
isomorphism $\mathbb{Z}^2 / \mathbb{L} \simeq_+ \mathbb{Z}/n\mathbb{Z}$ and determinant identity
$|\mathbb{Z}^2 / \mathbb{L}| = |\det(\mathbb{L})| = n$, and the shortest non-zero lattice vector
length $\lambda(\mathbb{L}) = \min\{\|\mathbf{u}\| \mid \mathbf{u} \in \mathbb{L} \setminus
\{0\}\}$ via the canonical `EuclideanLattice.shortestVector` on `EuclideanSpace ℝ (Fin 2)`, from
François Arnault, Philippe Gaborit, and Nicolas Saussay, *On the Generalization of Kitaev Codes as
Generalized Bicycle Codes* (`arXiv:2504.18360v1`, Section II.B).

## Main declarations

* `Papers.«arxiv-2504.18360».phiMap`: the $\mathbb{Z}$-linear homomorphism
  $\Phi : \mathbb{Z}^2 \to \mathbb{Z}/n\mathbb{Z}$, $\Phi(x, y) = xu + yv \pmod n$
  (`\label{eq:Phi}`).
* `Papers.«arxiv-2504.18360».gbKerLattice` and `Papers.«arxiv-2504.18360».gbLattice`: the kernel
  sublattice $\ker \Phi \le \mathbb{Z}^2$ and the canonical sublattice
  $\mathbb{L} = \ker \Phi_{1, \alpha} = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1)$.
* `Papers.«arxiv-2504.18360».quotientGbLatticeEquiv` and
  `Papers.«arxiv-2504.18360».card_quotient_gbLattice`: the isomorphism
  $\mathbb{Z}^2 / \mathbb{L} \simeq_+ \mathbb{Z}/n\mathbb{Z}$ and $|\mathbb{Z}^2 / \mathbb{L}| =
  n$.
* `Papers.«arxiv-2504.18360».abs_det_eq_of_int_basis_change`: basis-independence of
  $|\det(e_1, e_2)|$ for any two $\mathbb{Z}$-bases of a 2D lattice in $\mathbb{R}^2$.
* `Papers.«arxiv-2504.18360».z2ToEuclidean` and `Papers.«arxiv-2504.18360».gbEuclideanLattice`:
  canonical embedding $\mathbb{Z}^2 \hookrightarrow \mathrm{EuclideanSpace}\;\mathbb{R}\;
  (\mathrm{Fin}\;2)$ and the 2D Euclidean lattice
  $\mathbb{L} = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1) \subseteq \mathbb{R}^2$, with
  `DiscreteTopology` and `IsZLattice ℝ` instances when $n \ne 0$.
* `Papers.«arxiv-2504.18360».euclidNormSq`, `Papers.«arxiv-2504.18360».l1Norm`, and shortest-vector
  bridge lemmas for `EuclideanLattice.shortestVector (gbEuclideanLattice n α)`.

## Source correspondence

* Section II.B.1 (`main.tex` lines 290–295) ↔ `abs_det_eq_of_int_basis_change`,
  `gbEuclideanLattice`, `gbEuclideanLatticeRealBasis`, `instIsZLatticeGbEuclideanLattice`,
  `det_gbLatticeBasisMatrix`, `card_quotient_gbLattice`.
* Section II.B.2 (`main.tex` lines 298–326, `\label{eq:Phi}`, `\label{borne_inf_distance_GB}`) ↔
  `phiMap`, `gbKerLattice`, `gbLattice`, `mem_gbLattice_iff_exists_basis`,
  `gbLattice_eq_sup_zmultiples`, `gbLattice_inf_zmultiples_eq_bot`, `quotientGbLatticeEquiv`,
  `mem_gbEuclideanLattice_iff`, `shortestVector_gbEuclideanLattice_le`.
* Section III.C (`main.tex` line 473) ↔ `norm_z2ToEuclidean_le_abs_add`,
  `norm_z2ToEuclidean_le_l1Norm`.
-/

public section

namespace Papers.arxiv_2504_18360

open PaperLib

/-! ### Section 1: Kernel Sublattice `ker Φ ≤ ℤ²` (`main.tex` Section II.B.2) -/

/-- The `ℤ`-linear additive group homomorphism `Φ : ℤ × ℤ →+ ZMod n` given by
`Φ(x, y) = x * u + y * v mod n` (`main.tex` Section II.B.2, `\label{eq:Phi}`). -/
def phiMap (n : ℕ) (u v : ℤ) : ℤ × ℤ →+ ZMod n where
  toFun p := ((p.1 * u + p.2 * v : ℤ) : ZMod n)
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring

theorem phiMap_def (n : ℕ) (u v : ℤ) (p : ℤ × ℤ) :
    phiMap n u v p = ((p.1 * u + p.2 * v : ℤ) : ZMod n) :=
  by rfl

@[simp, grind =]
theorem phiMap_apply (n : ℕ) (u v : ℤ) (x y : ℤ) :
    phiMap n u v (x, y) = ((x * u + y * v : ℤ) : ZMod n) :=
  by rfl

/-- When `u = 1`, `phiMap n 1 α` is surjective onto `ZMod n`. -/
theorem phiMap_one_left_surjective (n : ℕ) (α : ℤ) :
    Function.Surjective (phiMap n 1 α) := by
  intro z
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(x, 0), by simp⟩

/-- The 2D sublattice `ker Φ ≤ ℤ × ℤ` associated to exponents `(u, v)` modulo `n`
(`main.tex` Section II.B.2, line 301). -/
def gbKerLattice (n : ℕ) (u v : ℤ) : AddSubgroup (ℤ × ℤ) :=
  (phiMap n u v).ker

theorem gbKerLattice_def (n : ℕ) (u v : ℤ) :
    gbKerLattice n u v = (phiMap n u v).ker :=
  by rfl

@[simp, grind =]
theorem mem_gbKerLattice_iff (n : ℕ) (u v : ℤ) (p : ℤ × ℤ) :
    p ∈ gbKerLattice n u v ↔ ((p.1 * u + p.2 * v : ℤ) : ZMod n) = 0 :=
  Iff.rfl

/-- Membership in `gbKerLattice n u v` characterized by divisibility in `ℤ`. -/
theorem mem_gbKerLattice_iff_dvd (n : ℕ) (u v : ℤ) (p : ℤ × ℤ) :
    p ∈ gbKerLattice n u v ↔ (n : ℤ) ∣ (p.1 * u + p.2 * v) := by
  rw [mem_gbKerLattice_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The 2D sublattice `𝕃 = ker Φ_{1, α} = ℤ(n, 0) ⊕ ℤ(-α, 1) ≤ ℤ × ℤ` associated to
`A = 1 + x` and `B = 1 + x^α` (`main.tex` lines 311, 324, 352, 656). -/
def gbLattice (n : ℕ) (α : ℤ) : AddSubgroup (ℤ × ℤ) :=
  gbKerLattice n 1 α

theorem gbLattice_def (n : ℕ) (α : ℤ) :
    gbLattice n α = gbKerLattice n 1 α :=
  by rfl

@[simp, grind =]
theorem mem_gbLattice_iff (n : ℕ) (α : ℤ) (p : ℤ × ℤ) :
    p ∈ gbLattice n α ↔ ((p.1 + α * p.2 : ℤ) : ZMod n) = 0 := by
  rw [gbLattice_def, mem_gbKerLattice_iff, mul_one, mul_comm α p.2]

/-- Membership in `gbLattice n α` characterized by `(n : ℤ) ∣ p.1 + α * p.2`. -/
theorem mem_gbLattice_iff_dvd (n : ℕ) (α : ℤ) (p : ℤ × ℤ) :
    p ∈ gbLattice n α ↔ (n : ℤ) ∣ (p.1 + α * p.2) := by
  rw [mem_gbLattice_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- When `(u : ZMod n)` is a unit and `u * α ≡ v (mod n)`, the general kernel lattice
`gbKerLattice n u v` coincides with `gbLattice n α` (`main.tex` Corollary 3.4, line 636). -/
theorem gbKerLattice_eq_gbLattice_of_isUnit {n : ℕ} {u v α : ℤ}
    (hu : IsUnit ((u : ℤ) : ZMod n))
    (hα : ((u : ℤ) : ZMod n) * ((α : ℤ) : ZMod n) = ((v : ℤ) : ZMod n)) :
    gbKerLattice n u v = gbLattice n α := by
  ext p
  rw [mem_gbKerLattice_iff, mem_gbLattice_iff]
  have hfactor : ((p.1 * u + p.2 * v : ℤ) : ZMod n) =
      ((u : ℤ) : ZMod n) * ((p.1 + α * p.2 : ℤ) : ZMod n) := by
    push_cast
    rw [← hα]
    ring
  rw [hfactor]
  exact hu.mul_right_eq_zero

/-- The first basis vector `(n, 0)` belongs to `gbLattice n α`. -/
@[grind ←]
theorem natCast_zero_mem_gbLattice (n : ℕ) (α : ℤ) :
    ((n : ℤ), (0 : ℤ)) ∈ gbLattice n α := by
  simp [mem_gbLattice_iff]

/-- The second basis vector `(-α, 1)` belongs to `gbLattice n α`. -/
@[grind ←]
theorem neg_one_mem_gbLattice (n : ℕ) (α : ℤ) :
    (-α, (1 : ℤ)) ∈ gbLattice n α := by
  simp [mem_gbLattice_iff]

/-- Any `ℤ`-linear combination `u • (n, 0) + v • (-α, 1) = (n * u - α * v, v)` belongs to
`gbLattice n α`. -/
theorem basisLinearComb_mem_gbLattice (n : ℕ) (α u v : ℤ) :
    ((n : ℤ) * u - α * v, v) ∈ gbLattice n α := by
  rw [mem_gbLattice_iff_dvd]
  exact ⟨u, by ring⟩

/-- Explicit basis representation `𝕃 = ℤ(n, 0) ⊕ ℤ(-α, 1)` (`main.tex` lines 311, 324, 656, 663):
a point `p ∈ ℤ × ℤ` belongs to `gbLattice n α` if and only if `p = (n * u - α * v, v)` for some
`u, v ∈ ℤ`. -/
theorem mem_gbLattice_iff_exists_basis (n : ℕ) (α : ℤ) (p : ℤ × ℤ) :
    p ∈ gbLattice n α ↔ ∃ u v : ℤ, p = ((n : ℤ) * u - α * v, v) := by
  rw [mem_gbLattice_iff_dvd]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, p.2, ?_⟩
    ext
    · linarith
    · rfl
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, by ring⟩

/-- `gbLattice n α` is the supremum of the cyclic subgroups generated by `(n, 0)` and `(-α, 1)`. -/
theorem gbLattice_eq_sup_zmultiples (n : ℕ) (α : ℤ) :
    gbLattice n α =
      AddSubgroup.zmultiples ((n : ℤ), (0 : ℤ)) ⊔ AddSubgroup.zmultiples (-α, (1 : ℤ)) := by
  ext p
  rw [mem_gbLattice_iff_exists_basis, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨((n : ℤ) * u, 0), AddSubgroup.mem_zmultiples_iff.mpr ⟨u, ?_⟩,
      (-(α * v), v), AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩, ?_⟩
    · ext <;> simp [mul_comm]
    · ext <;> simp [mul_comm]
    · ext <;> simp [sub_eq_add_neg]
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨u, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    obtain ⟨v, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    refine ⟨u, v, ?_⟩
    ext <;> simp [mul_comm, sub_eq_add_neg]

/-- The cyclic subgroups generated by `(n, 0)` and `(-α, 1)` intersect trivially,
confirming the direct sum decomposition `𝕃 = ℤ(n, 0) ⊕ ℤ(-α, 1)`. -/
theorem gbLattice_inf_zmultiples_eq_bot (n : ℕ) (α : ℤ) :
    AddSubgroup.zmultiples ((n : ℤ), (0 : ℤ)) ⊓ AddSubgroup.zmultiples (-α, (1 : ℤ)) = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨ha, hb⟩
  obtain ⟨u, hu⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨v, hv⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  have hv0 : v = 0 := by
    have h2 := congrArg Prod.snd (hu.trans hv.symm)
    simpa using h2.symm
  subst hv0
  simp at hv
  exact AddSubgroup.mem_bot.mpr hv.symm

/-- The canonical additive group isomorphism `(ℤ × ℤ) ⧸ gbLattice n α ≃+ ZMod n` induced by
`phiMap n 1 α` (`main.tex` lines 291, 358). -/
noncomputable def quotientGbLatticeEquiv (n : ℕ) (α : ℤ) :
    (ℤ × ℤ) ⧸ gbLattice n α ≃+ ZMod n :=
  QuotientAddGroup.quotientKerEquivOfSurjective (phiMap n 1 α) (phiMap_one_left_surjective n α)

@[simp, grind =]
theorem quotientGbLatticeEquiv_mk (n : ℕ) (α : ℤ) (p : ℤ × ℤ) :
    quotientGbLatticeEquiv n α (QuotientAddGroup.mk p) = ((p.1 + α * p.2 : ℤ) : ZMod n) := by
  change phiMap n 1 α p = _
  simp [phiMap_def, mul_comm]

/-- The cardinality of the quotient `(ℤ × ℤ) ⧸ gbLattice n α` is `n`
(`main.tex` line 291: "its determinant is equal to the cardinality of the quotient `ℤ² / 𝕃`"). -/
theorem card_quotient_gbLattice (n : ℕ) (α : ℤ) :
    Nat.card ((ℤ × ℤ) ⧸ gbLattice n α) = n := by
  rw [Nat.card_congr (quotientGbLatticeEquiv n α).toEquiv, Nat.card_zmod]

/-- The `2 × 2` basis matrix of `gbLattice n α` with rows `(n, 0)` and `(-α, 1)`. -/
def gbLatticeBasisMatrix (n : ℕ) (α : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![(n : ℤ), 0], ![-α, 1]]

/-- The determinant of the basis matrix `![![n, 0], ![-α, 1]]` of `gbLattice n α` is `n`. -/
@[simp, grind =]
theorem det_gbLatticeBasisMatrix (n : ℕ) (α : ℤ) :
    (gbLatticeBasisMatrix n α).det = (n : ℤ) := by
  rw [gbLatticeBasisMatrix, Matrix.det_fin_two]
  simp

/-- The absolute value of the determinant of `gbLatticeBasisMatrix n α` is `n`. -/
@[grind =]
theorem natAbs_det_gbLatticeBasisMatrix (n : ℕ) (α : ℤ) :
    (gbLatticeBasisMatrix n α).det.natAbs = n := by
  simp

/-- Basis-independence of the 2D lattice determinant (`main.tex` Section II.B.1, line 291):
if two real `2 × 2` basis matrices `B₁` and `B₂` are related by a unimodular integer change of
basis `U ∈ GL₂(ℤ)` (`U * V = 1` over `ℤ`, `B₂ = U.map Int.cast * B₁`), then
`|det B₂| = |det B₁|`. -/
theorem abs_det_eq_of_int_basis_change (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (U V : Matrix (Fin 2) (Fin 2) ℤ) (hUV : U * V = 1)
    (hB : B₂ = U.map (Int.cast : ℤ → ℝ) * B₁) :
    |B₂.det| = |B₁.det| := by
  have hdet_mul : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  have hdet_abs : |((U.det : ℤ) : ℝ)| = 1 := by
    have h1 : U.det = 1 ∨ U.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul |>.imp
      And.left And.left
    rcases h1 with h | h <;> simp [h]
  rw [hB, Matrix.det_mul, abs_mul]
  have hmap : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix U).det = (Int.castRingHom ℝ) U.det
    exact (RingHom.map_det (Int.castRingHom ℝ) U).symm
  rw [hmap, hdet_abs, one_mul]

/-- Reducing `α` modulo `n` leaves `gbLattice n α` unchanged (`main.tex` line 667). -/
@[simp, grind =]
theorem gbLattice_mod (n : ℕ) (α : ℤ) :
    gbLattice n (α % (n : ℤ)) = gbLattice n α := by
  ext p
  simp only [mem_gbLattice_iff, Int.cast_add, Int.cast_mul, ZMod.intCast_mod]

/-- Reducing a natural number `α` modulo `n` leaves `gbLattice n α` unchanged
(`main.tex` line 667: `GB(1 + x, 1 + x^{α mod n}, n)`). -/
@[grind =]
theorem gbLattice_natMod (n α : ℕ) :
    gbLattice n ((α % n : ℕ) : ℤ) = gbLattice n (α : ℤ) := by
  rw [Int.natCast_mod, gbLattice_mod]

/-! ### Section 2: Integer Norms and Canonical Euclidean 2D Lattice `𝕃 ⊆ ℝ²` -/

/-- The squared Euclidean norm `‖p‖² = p.1² + p.2²` of a point `p ∈ ℤ × ℤ` as a natural number. -/
def euclidNormSq (p : ℤ × ℤ) : ℕ :=
  p.1.natAbs ^ 2 + p.2.natAbs ^ 2

theorem euclidNormSq_def (p : ℤ × ℤ) :
    euclidNormSq p = p.1.natAbs ^ 2 + p.2.natAbs ^ 2 :=
  by rfl

@[simp, grind =]
theorem euclidNormSq_mk (x y : ℤ) :
    euclidNormSq (x, y) = x.natAbs ^ 2 + y.natAbs ^ 2 :=
  by rfl

@[simp, grind =]
theorem euclidNormSq_zero : euclidNormSq 0 = 0 :=
  by rfl

@[simp, grind =]
theorem euclidNormSq_neg (p : ℤ × ℤ) : euclidNormSq (-p) = euclidNormSq p := by
  simp [euclidNormSq]

@[simp, grind =]
theorem natCast_euclidNormSq_int (p : ℤ × ℤ) :
    (euclidNormSq p : ℤ) = p.1 ^ 2 + p.2 ^ 2 := by
  simp [euclidNormSq]

@[simp, grind =]
theorem natCast_euclidNormSq_real (p : ℤ × ℤ) :
    (euclidNormSq p : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  exact_mod_cast natCast_euclidNormSq_int p

@[simp, grind =]
theorem euclidNormSq_eq_zero_iff {p : ℤ × ℤ} :
    euclidNormSq p = 0 ↔ p = 0 := by
  rcases p with ⟨x, y⟩
  simp [euclidNormSq, Prod.ext_iff]

theorem euclidNormSq_pos_iff {p : ℤ × ℤ} :
    0 < euclidNormSq p ↔ p ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr euclidNormSq_eq_zero_iff)

/-- The `L¹` norm `|p.1| + |p.2|` of an integer lattice vector `p ∈ ℤ × ℤ`. -/
def l1Norm (p : ℤ × ℤ) : ℕ :=
  p.1.natAbs + p.2.natAbs

theorem l1Norm_def (p : ℤ × ℤ) : l1Norm p = p.1.natAbs + p.2.natAbs :=
  by rfl

@[simp, grind =]
theorem l1Norm_mk (x y : ℤ) : l1Norm (x, y) = x.natAbs + y.natAbs :=
  by rfl

/-- Canonical additive embedding `ℤ × ℤ →+ EuclideanSpace ℝ (Fin 2)` sending `(x, y)` to
`![(x : ℝ), (y : ℝ)]` equipped with the Euclidean `L²` norm. -/
noncomputable def z2ToEuclidean : ℤ × ℤ →+ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' p q := by
    ext i
    fin_cases i <;> simp

theorem z2ToEuclidean_def (p : ℤ × ℤ) :
    z2ToEuclidean p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] :=
  by rfl

@[simp]
theorem z2ToEuclidean_apply_zero (p : ℤ × ℤ) :
    z2ToEuclidean p 0 = (p.1 : ℝ) :=
  by rfl

@[simp]
theorem z2ToEuclidean_apply_one (p : ℤ × ℤ) :
    z2ToEuclidean p 1 = (p.2 : ℝ) :=
  by rfl

theorem z2ToEuclidean_zsmul (k : ℤ) (p : ℤ × ℤ) :
    z2ToEuclidean (k • p) = k • z2ToEuclidean p :=
  map_zsmul z2ToEuclidean k p

/-- `z2ToEuclidean` is injective. -/
theorem z2ToEuclidean_injective : Function.Injective z2ToEuclidean := by
  intro p q h
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

@[simp]
theorem z2ToEuclidean_eq_zero_iff {p : ℤ × ℤ} :
    z2ToEuclidean p = 0 ↔ p = 0 := by
  rw [← map_zero z2ToEuclidean]
  exact z2ToEuclidean_injective.eq_iff

/-- The squared Euclidean norm of `z2ToEuclidean p` equals `(p.1 : ℝ)² + (p.2 : ℝ)²`. -/
@[simp]
theorem norm_z2ToEuclidean_sq (p : ℤ × ℤ) :
    ‖z2ToEuclidean p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The squared Euclidean norm of `z2ToEuclidean p` equals `(euclidNormSq p : ℝ)`. -/
theorem norm_z2ToEuclidean_sq_eq_natCast (p : ℤ × ℤ) :
    ‖z2ToEuclidean p‖ ^ 2 = (euclidNormSq p : ℝ) := by
  rw [norm_z2ToEuclidean_sq, natCast_euclidNormSq_real]

/-- The Euclidean norm of `z2ToEuclidean p` equals `√((p.1 : ℝ)² + (p.2 : ℝ)²)`. -/
theorem norm_z2ToEuclidean (p : ℤ × ℤ) :
    ‖z2ToEuclidean p‖ = Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  rw [← norm_z2ToEuclidean_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The Euclidean norm of `z2ToEuclidean p` equals `√(euclidNormSq p)`. -/
theorem norm_z2ToEuclidean_eq_sqrt_euclidNormSq (p : ℤ × ℤ) :
    ‖z2ToEuclidean p‖ = Real.sqrt (euclidNormSq p) := by
  rw [norm_z2ToEuclidean, natCast_euclidNormSq_real]

/-- The Euclidean norm on `ℤ × ℤ` is bounded above by the `L¹` norm `|p.1| + |p.2|`
(`main.tex` Proof of Proposition 3.1, line 473). -/
theorem norm_z2ToEuclidean_le_abs_add (p : ℤ × ℤ) :
    ‖z2ToEuclidean p‖ ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := by
  rw [norm_z2ToEuclidean]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (p.1 : ℝ) ^ 2 = |(p.1 : ℝ)| ^ 2 := (sq_abs (p.1 : ℝ)).symm
  have h2 : (p.2 : ℝ) ^ 2 = |(p.2 : ℝ)| ^ 2 := (sq_abs (p.2 : ℝ)).symm
  have hmul : 0 ≤ 2 * |(p.1 : ℝ)| * |(p.2 : ℝ)| := by positivity
  linarith [sq_nonneg (|(p.1 : ℝ)| + |(p.2 : ℝ)|)]

/-- The Euclidean norm of `z2ToEuclidean p` is bounded above by `(l1Norm p : ℝ)`
(`main.tex` Proof of Proposition 3.1, line 473). -/
theorem norm_z2ToEuclidean_le_l1Norm (p : ℤ × ℤ) :
    ‖z2ToEuclidean p‖ ≤ (l1Norm p : ℝ) := by
  rw [l1Norm_def, Nat.cast_add]
  have h1 : (p.1.natAbs : ℝ) = |(p.1 : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h2 : (p.2.natAbs : ℝ) = |(p.2 : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [h1, h2]
  exact norm_z2ToEuclidean_le_abs_add p

/-- The 2D Euclidean lattice `𝕃 = ℤ(n, 0) ⊕ ℤ(-α, 1) ⊆ ℝ²` as a `ℤ`-submodule of
`EuclideanSpace ℝ (Fin 2)` (`main.tex` Section II.B.1–II.B.2, lines 290, 311, 324). -/
noncomputable def gbEuclideanLattice (n : ℕ) (α : ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ {z2ToEuclidean ((n : ℤ), (0 : ℤ)), z2ToEuclidean (-α, (1 : ℤ))}

theorem gbEuclideanLattice_def (n : ℕ) (α : ℤ) :
    gbEuclideanLattice n α =
      Submodule.span ℤ {z2ToEuclidean ((n : ℤ), (0 : ℤ)), z2ToEuclidean (-α, (1 : ℤ))} :=
  by rfl

/-- Membership in `gbEuclideanLattice n α` is equivalent to being the image under `z2ToEuclidean`
of an element of `gbLattice n α`. -/
theorem mem_gbEuclideanLattice_iff (n : ℕ) (α : ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ gbEuclideanLattice n α ↔ ∃ p ∈ gbLattice n α, z2ToEuclidean p = v := by
  rw [gbEuclideanLattice_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨((n : ℤ) * a - α * b, b), basisLinearComb_mem_gbLattice n α a b, ?_⟩
    ext i
    fin_cases i
    · simp [zsmul_eq_mul]; ring
    · simp [zsmul_eq_mul]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨u, v, rfl⟩ := (mem_gbLattice_iff_exists_basis n α p).mp hp
    refine ⟨u, v, ?_⟩
    ext i
    fin_cases i
    · simp [zsmul_eq_mul]; ring
    · simp [zsmul_eq_mul]

/-- For every `p ∈ gbLattice n α`, its Euclidean image lies in `gbEuclideanLattice n α`. -/
theorem z2ToEuclidean_mem_gbEuclideanLattice {n : ℕ} {α : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ gbLattice n α) :
    z2ToEuclidean p ∈ gbEuclideanLattice n α :=
  (mem_gbEuclideanLattice_iff n α _).mpr ⟨p, hp, rfl⟩

/-- `gbEuclideanLattice n α` is a sublattice of the standard integer lattice `ℤ² ⊆ ℝ²`. -/
theorem gbEuclideanLattice_le_stdIntLattice (n : ℕ) (α : ℤ) :
    gbEuclideanLattice n α ≤ EuclideanLattice.stdIntLattice 2 := by
  intro v hv
  obtain ⟨p, -, rfl⟩ := (mem_gbEuclideanLattice_iff n α v).mp hv
  rw [EuclideanLattice.mem_stdIntLattice_iff]
  intro i
  fin_cases i
  · exact ⟨p.1, rfl⟩
  · exact ⟨p.2, rfl⟩

/-- Reducing `α` modulo `n` leaves `gbEuclideanLattice n α` unchanged (`main.tex` line 667). -/
@[simp]
theorem gbEuclideanLattice_mod (n : ℕ) (α : ℤ) :
    gbEuclideanLattice n (α % (n : ℤ)) = gbEuclideanLattice n α := by
  ext v
  simp [mem_gbEuclideanLattice_iff]

/-- Reducing a natural number `α` modulo `n` leaves `gbEuclideanLattice n α` unchanged. -/
theorem gbEuclideanLattice_natMod (n α : ℕ) :
    gbEuclideanLattice n ((α % n : ℕ) : ℤ) = gbEuclideanLattice n (α : ℤ) := by
  rw [Int.natCast_mod, gbEuclideanLattice_mod]

/-- The ordered pair of basis vectors `((n, 0), (-α, 1))` of `gbEuclideanLattice n α` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gbLatticeGenerators (n : ℕ) (α : ℤ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![z2ToEuclidean ((n : ℤ), (0 : ℤ)), z2ToEuclidean (-α, (1 : ℤ))]

/-- When `n ≠ 0`, the generators `(n, 0)` and `(-α, 1)` form an `ℝ`-basis of
`EuclideanSpace ℝ (Fin 2)` (`main.tex` Section II.B.1, line 290). -/
noncomputable def gbEuclideanLatticeRealBasis (n : ℕ) [NeZero n] (α : ℤ) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine Module.Basis.mk (v := gbLatticeGenerators n α) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [Fin.sum_univ_two, gbLatticeGenerators, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z2ToEuclidean_apply_zero,
      z2ToEuclidean_apply_one, PiLp.zero_apply, Int.cast_natCast, Int.cast_zero, Int.cast_neg,
      Int.cast_one, mul_zero, mul_one, zero_add] at h0 h1
    have hc1 : c 1 = 0 := h1
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hn
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  · intro v _
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![(v 0 + (α : ℝ) * v 1) / (n : ℝ), v 1], ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.sum_univ_two, gbLatticeGenerators, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        z2ToEuclidean_apply_zero, Int.cast_natCast, Int.cast_neg]
      field_simp [hn]
      ring
    · simp [Fin.sum_univ_two, gbLatticeGenerators]

theorem gbEuclideanLattice_eq_span_realBasis (n : ℕ) [NeZero n] (α : ℤ) :
    gbEuclideanLattice n α =
      Submodule.span ℤ (Set.range (gbEuclideanLatticeRealBasis n α)) := by
  rw [gbEuclideanLattice_def, gbEuclideanLatticeRealBasis, Module.Basis.coe_mk, gbLatticeGenerators]
  congr 1
  ext v
  simp [or_comm]

/-- `gbEuclideanLattice n α` carries the discrete subspace topology. -/
instance instDiscreteTopologyGbEuclideanLattice (n : ℕ) [NeZero n] (α : ℤ) :
    DiscreteTopology (gbEuclideanLattice n α) := by
  rw [gbEuclideanLattice_eq_span_realBasis]
  infer_instance

/-- When `n ≠ 0`, `gbEuclideanLattice n α` is a full-rank `ℤ`-lattice in
`EuclideanSpace ℝ (Fin 2)` (`main.tex` Section II.B.1). -/
instance instIsZLatticeGbEuclideanLattice (n : ℕ) [NeZero n] (α : ℤ) :
    IsZLattice ℝ (gbEuclideanLattice n α) where
  span_top := by
    rw [gbEuclideanLattice_eq_span_realBasis]
    exact ZSpan.span_top _

/-- Any non-zero vector `p ∈ gbLattice n α` gives an upper bound on the canonical shortest vector
length `EuclideanLattice.shortestVector (gbEuclideanLattice n α)`. -/
theorem shortestVector_gbEuclideanLattice_le {n : ℕ} {α : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ gbLattice n α) (hne : p ≠ 0) :
    EuclideanLattice.shortestVector (gbEuclideanLattice n α) ≤ ‖z2ToEuclidean p‖ :=
  EuclideanLattice.shortestVector_le_norm (z2ToEuclidean_mem_gbEuclideanLattice hp)
    (fun h ↦ hne (z2ToEuclidean_eq_zero_iff.mp h))

/-- When `n ≠ 0`, `b ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n α)` holds whenever
`b ≤ ‖z2ToEuclidean p‖` for every non-zero `p ∈ gbLattice n α`. -/
theorem le_shortestVector_gbEuclideanLattice_of_forall_le {n : ℕ} [NeZero n] {α : ℤ} {b : ℝ}
    (h : ∀ p ∈ gbLattice n α, p ≠ 0 → b ≤ ‖z2ToEuclidean p‖) :
    b ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n α) := by
  refine (EuclideanLattice.le_shortestVector_iff (L := gbEuclideanLattice n α)
    (by decide)).mpr fun v hv hne ↦ ?_
  obtain ⟨p, hp, rfl⟩ := (mem_gbEuclideanLattice_iff n α v).mp hv
  exact h p hp (fun hp0 ↦ hne (by simp [hp0]))

/-- Lower bound criterion on `EuclideanLattice.shortestVector (gbEuclideanLattice n α)` from a
uniform lower bound `m ≤ euclidNormSq p` on non-zero `p ∈ gbLattice n α`. -/
theorem sqrt_le_shortestVector_gbEuclideanLattice_of_forall_le_sq {n : ℕ} [NeZero n] {α : ℤ} {m : ℕ}
    (h : ∀ p ∈ gbLattice n α, p ≠ 0 → m ≤ euclidNormSq p) :
    Real.sqrt m ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n α) := by
  refine le_shortestVector_gbEuclideanLattice_of_forall_le fun p hp hne ↦ ?_
  rw [norm_z2ToEuclidean_eq_sqrt_euclidNormSq]
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (h p hp hne))

/-- `EuclideanLattice.shortestVector (gbEuclideanLattice n α)` is strictly positive when
`[NeZero n]`. -/
theorem shortestVector_gbEuclideanLattice_pos (n : ℕ) [NeZero n] (α : ℤ) :
    0 < EuclideanLattice.shortestVector (gbEuclideanLattice n α) :=
  EuclideanLattice.shortestVector_pos (gbEuclideanLattice n α) (by decide)

end Papers.arxiv_2504_18360
