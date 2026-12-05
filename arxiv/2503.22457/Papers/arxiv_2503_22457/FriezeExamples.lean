module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_22457.TwistedAlmostPeriodic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Frieze Group $p11m$ Symmetry and $\ell_q^2$ Gain Framework Examples

This module formalizes Section 5.2 of Kastis and Kitson under standard Lean axioms. We construct
the frieze symmetry group $\Gamma = \mathbb{Z} \times \mathbb{Z}_2$, the single-vertex two-loop
gain graph and its $4$-regular covering graph (Figure 3), the real and complex affine isometric
frieze representations $\tau$, and the dual character parametrization $\chi_{\omega, \iota}$. We
then establish Example 5.3 (general two-loop orbit matrix, joint spectrum, joint spectral points,
and $2$-dimensional translation space), the directional derivative of the $\ell_q$-norm on
$\mathbb{R}^2$ ($1 < q < \infty$) with the equivariant placement $p(v_{m, j}) = (m, (-1)^{j+1})$,
Example 5.4 (two-loop $\ell_q$-gain framework $\mathcal{G}_0$, $3$-point RUM spectrum, alternating
periodic flex, and $\dim_{\mathbb{C}} \mathcal{T}(\mathcal{G}_0) = 3$ via Theorem 4.8), and
Example 5.5 (three-loop framework $\mathcal{G}_1 = \mathcal{G}_0 + e_3$, reduced RUM spectrum
$\Omega(\mathcal{G}_1) = \Omega_{js}(\tau)$, and twisted almost periodic rigidity via
Theorem 4.9).

## Main declarations

- `FriezeGroup`, `friezeGraph₀`, `friezeGraph₀_def`, `friezeGain₀`, `friezeGain₀_def`,
  `friezeCoveringGraph₀`, `friezeCoveringGraph₀_def`,
  `friezeCoveringGraph₀_adj_iff_abs_sub_eq_one`, `friezeCoveringGraph₀_degree`,
  `friezeTauReal`, `friezeTau`, `dτ_friezeTau_ofAdd_apply`, `friezeChar`, `friezeChar_bijective`
- `friezeGainFramework₀`, `friezeGainFramework₀_orbitMatrix_apply`,
  `isPointGroupGeneratingTuple_frieze`, `jointSpectrum_friezeTuple`,
  `jointSpectralPoints_friezeTau`, `span_friezeJointSpectralVecs_eq_translationSubmodule`
- `lqNorm`, `signedPow`, `lqGrad`, `hasDerivAt_lqNorm_add_smul`, `friezePlacement`,
  `friezePlacement_equivariant`, `lqGrad_friezeEdgeDiff₁`, `lqGrad_friezeEdgeDiff₂`,
  `lqGrad_friezeEdgeDiff₃`
- `friezeLqGainFramework₀`, `friezeLqGainFramework₀_def`, `friezeLq₀_orbitMatrix_apply`,
  `friezeLq₀_rumSpectrum_eq`, `friezeLq₀_ker_orbitMatrix_one_zero`,
  `friezeLq₀_ker_orbitMatrix_one_one`, `friezeLq₀_ker_orbitMatrix_neg_one_zero`,
  `friezeLq₀_chiSymVec_neg_one_zero`, `friezeLq₀_finrank_twistedAPFlexSubmodule`
- `friezeGraph₁`, `friezeGraph₁_def`, `friezeGain₁`, `friezeGain₁_def`, `friezeLqGainFramework₁`,
  `friezeLq₁_orbitMatrix_apply`, `friezeLq₁_ker_le_ker₀`, `friezeLq₁_rumSpectrum_eq`,
  `friezeLq₁_isJointSpectralChiSymVec_of_isChiSymFlex`,
  `friezeLq₁_twistedAPFlex_isTranslation`,
  `friezeLq₁_twistedAPFlexSubmodule_eq_translationSubmodule`

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`
(Section 5.2 `\label{s:frieze}`, lines 1388–1542):
- Setup, Figure 3, $\tau$, and $\widehat{\Gamma}$ (lines 1388–1406):
  `FriezeGroup`, `friezeGraph₀`, `friezeGain₀`, `friezeCoveringGraph₀`,
  `friezeCoveringGraph₀_adj_iff_abs_sub_eq_one`, `friezeCoveringGraph₀_degree`, `friezeTauReal`,
  `friezeTau`, `dτ_friezeTau_ofAdd_apply`, `friezeChar`, `friezeChar_bijective`.
- Example 5.3 (`\label{Ex:diamondlattice}`, `\eqref{Ex:dlOrbit}`, lines 1408–1431):
  `friezeGainFramework₀`, `friezeGainFramework₀_orbitMatrix_apply`,
  `isPointGroupGeneratingTuple_frieze`, `jointSpectrum_friezeTuple`,
  `jointSpectralPoints_friezeTau`, `friezeGainFramework₀_chiSymVec_jointSpectral`,
  `span_friezeJointSpectralVecs_eq_translationSubmodule`.
- $\ell_q$-norm functionals and placement $p$ (lines 1433–1441): `lqNorm`, `signedPow`,
  `hasDerivAt_lqNorm_add_smul`, `friezePlacement`, `friezePlacement_equivariant`,
  `friezeEdgeDiff₁`, `friezeEdgeDiff₂`, `friezeEdgeDiff₃`, `lqGrad_friezeEdgeDiff₁`,
  `lqGrad_friezeEdgeDiff₂`, `lqGrad_friezeEdgeDiff₃`.
- Example 5.4 (`\label{Ex:diamondlatticeA}`, `\eqref{Ex:diamondp}`, lines 1443–1468):
  `friezeLqGainFramework₀`, `friezeLq₀_orbitMatrix_apply`, `friezeLq₀_rumSpectrum_eq`,
  `friezeLq₀_ker_orbitMatrix_one_zero`, `friezeLq₀_ker_orbitMatrix_one_one`,
  `friezeLq₀_ker_orbitMatrix_neg_one_zero`, `friezeLq₀_chiSymVec_neg_one_zero`,
  `friezeLq₀_finrank_twistedAPFlexSubmodule`.
- Example 5.5 (`\label{Ex:diamondppluse3}`, lines 1519–1541): `friezeGraph₁`, `friezeGain₁`,
  `friezeLqGainFramework₁`, `friezeLq₁_orbitMatrix_apply`, `friezeLq₁_ker_le_ker₀`,
  `friezeLq₁_rumSpectrum_eq`, `friezeLq₁_isJointSpectralChiSymVec_of_isChiSymFlex`,
  `friezeLq₁_twistedAPFlex_isTranslation`,
  `friezeLq₁_twistedAPFlexSubmodule_eq_translationSubmodule`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Function Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_22457

/-! ### Section 5.2: Frieze group $p11m$, covering graph, representation, and characters -/

/-- The frieze symmetry group $\Gamma = \mathbb{Z} \times \mathbb{Z}_2$ of type $p11m$, endowed
with the discrete topology. -/
structure FriezeGroup where
  /-- The horizontal translation coordinate in $\mathbb{Z}$. -/
  fst : ℤ
  /-- The vertical reflection coordinate in $\mathbb{Z}_2$. -/
  snd : ZMod 2
  deriving DecidableEq

/-- Equivalence between `FriezeGroup` and `ℤ × ZMod 2`. -/
def friezeGroupEquiv : FriezeGroup ≃ ℤ × ZMod 2 where
  toFun g := (g.fst, g.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem friezeGroupEquiv_apply (g : FriezeGroup) : friezeGroupEquiv g = (g.fst, g.snd) := by rfl
@[simp, grind =]
theorem friezeGroupEquiv_symm_apply (p : ℤ × ZMod 2) :
    friezeGroupEquiv.symm p = ⟨p.1, p.2⟩ := by rfl

instance instAddCommGroupFriezeGroup : AddCommGroup FriezeGroup := friezeGroupEquiv.addCommGroup
instance instTopologicalSpaceFriezeGroup : TopologicalSpace FriezeGroup := ⊥
instance instDiscreteTopologyFriezeGroup : DiscreteTopology FriezeGroup := ⟨rfl⟩
instance instCountableFriezeGroup : Countable FriezeGroup := friezeGroupEquiv.injective.countable

@[ext]
theorem FriezeGroup.ext {a b : FriezeGroup} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

@[simp, grind =] theorem FriezeGroup.zero_fst : (0 : FriezeGroup).fst = 0 := by rfl
@[simp, grind =] theorem FriezeGroup.zero_snd : (0 : FriezeGroup).snd = 0 := by rfl
@[simp, grind =] theorem FriezeGroup.add_fst (a b : FriezeGroup) : (a + b).fst = a.fst + b.fst := by
  rfl
@[simp, grind =] theorem FriezeGroup.add_snd (a b : FriezeGroup) : (a + b).snd = a.snd + b.snd := by
  rfl
@[simp, grind =] theorem FriezeGroup.neg_fst (a : FriezeGroup) : (-a).fst = -a.fst := by rfl
@[simp, grind =] theorem FriezeGroup.neg_snd (a : FriezeGroup) : (-a).snd = -a.snd := by rfl
@[simp, grind =] theorem FriezeGroup.sub_fst (a b : FriezeGroup) : (a - b).fst = a.fst - b.fst := by
  change (friezeGroupEquiv.symm (friezeGroupEquiv a - friezeGroupEquiv b)).fst = _; rfl
@[simp, grind =] theorem FriezeGroup.sub_snd (a b : FriezeGroup) : (a - b).snd = a.snd - b.snd := by
  change (friezeGroupEquiv.symm (friezeGroupEquiv a - friezeGroupEquiv b)).snd = _; rfl

private theorem frieze_zmod2_cases (j : ZMod 2) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl
private theorem frieze_zmod2_val_one : (1 : ZMod 2).val = 1 := by decide

private theorem frieze_neg_one_pow_zmod2_add {R : Type*} [Ring R] (j₁ j₂ : ZMod 2) :
    (-1 : R) ^ (j₁ + j₂).val = (-1 : R) ^ j₁.val * (-1 : R) ^ j₂.val := by
  rcases frieze_zmod2_cases j₁ with rfl | rfl <;> rcases frieze_zmod2_cases j₂ with rfl | rfl
  · simp
  · simp [frieze_zmod2_val_one]
  · simp [frieze_zmod2_val_one]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, frieze_zmod2_val_one]

private theorem friezeGroup_zsmul_one_zero (m : ℤ) : m • (⟨1, 0⟩ : FriezeGroup) = ⟨m, 0⟩ := by
  induction m using Int.induction_on with
  | zero => ext <;> simp
  | succ n ih => rw [add_zsmul, ih, one_zsmul]; ext <;> simp
  | pred n ih => rw [sub_zsmul, ih, one_zsmul]; ext <;> simp [sub_eq_add_neg]

private theorem friezeGroup_decomp (m : ℤ) (j : ZMod 2) :
    (⟨m, j⟩ : FriezeGroup) = m • (⟨1, 0⟩ : FriezeGroup) + j.val • (⟨0, 1⟩ : FriezeGroup) := by
  rw [friezeGroup_zsmul_one_zero]
  rcases frieze_zmod2_cases j with rfl | rfl
  · ext <;> simp
  · rw [frieze_zmod2_val_one, one_nsmul]; ext <;> simp

private theorem friezeGroup_ofAdd_decomp (m : ℤ) (j : ZMod 2) :
    Multiplicative.ofAdd (⟨m, j⟩ : FriezeGroup) =
      Multiplicative.ofAdd (⟨1, 0⟩ : FriezeGroup) ^ m *
      Multiplicative.ofAdd (⟨0, 1⟩ : FriezeGroup) ^ j.val := by
  conv_lhs => rw [friezeGroup_decomp m j]
  rw [ofAdd_add, ofAdd_zsmul, ofAdd_nsmul]

instance instAddGroupFGFriezeGroup : AddGroup.FG FriezeGroup := by
  refine AddGroup.fg_iff.mpr ⟨{⟨1, 0⟩, ⟨0, 1⟩}, ?_, Set.toFinite _⟩
  ext g
  simp only [AddSubgroup.mem_top, iff_true]
  rcases g with ⟨m, j⟩
  rw [friezeGroup_decomp m j]
  exact AddSubgroup.add_mem _
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) m)
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) j.val)

/-- The single-vertex directed multigraph $G_0$ with two loops $e_1 = 0$ and $e_2 = 1$ of
Section 5.2. -/
def friezeGraph₀ : DirectedMultigraph Unit (Fin 2) where
  src _ := ()
  tgt _ := ()

theorem friezeGraph₀_def : friezeGraph₀ = ⟨fun _ ↦ (), fun _ ↦ ()⟩ := by rfl
@[simp, grind =] theorem friezeGraph₀_src (e : Fin 2) : friezeGraph₀.src e = () := by rfl
@[simp, grind =] theorem friezeGraph₀_tgt (e : Fin 2) : friezeGraph₀.tgt e = () := by rfl

/-- The gain assignment $m(e_1) = (1, 0)$, $m(e_2) = (1, 1)$ on the two-loop graph $G_0$. -/
def friezeGain₀ : Fin 2 → FriezeGroup := ![⟨1, 0⟩, ⟨1, 1⟩]

theorem friezeGain₀_def : friezeGain₀ = ![⟨1, 0⟩, ⟨1, 1⟩] := by rfl
@[simp, grind =] theorem friezeGain₀_zero : friezeGain₀ 0 = ⟨1, 0⟩ := by rfl
@[simp, grind =] theorem friezeGain₀_one : friezeGain₀ 1 = ⟨1, 1⟩ := by rfl

/-- The covering graph of $(G_0, m)$ on vertex set $\Gamma = \mathbb{Z} \times \mathbb{Z}_2$
(Figure 3): vertices $v$ and $w$ are adjacent when $w - v = \pm m(e_i)$ for $i \in \{0, 1\}$. -/
def friezeCoveringGraph₀ : SimpleGraph FriezeGroup where
  Adj v w := ∃ e : Fin 2, w - v = friezeGain₀ e ∨ v - w = friezeGain₀ e
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
  loopless := ⟨fun v ⟨e, h⟩ ↦ by
    rw [sub_self] at h
    fin_cases e <;>
      rcases h with h | h <;> exact absurd (congrArg FriezeGroup.fst h) (by decide)⟩

theorem friezeCoveringGraph₀_def :
    friezeCoveringGraph₀.Adj =
      fun v w ↦ ∃ e : Fin 2, w - v = friezeGain₀ e ∨ v - w = friezeGain₀ e := by rfl

@[simp, grind =]
theorem friezeCoveringGraph₀_adj_iff (v w : FriezeGroup) :
    friezeCoveringGraph₀.Adj v w ↔
      ∃ e : Fin 2, w - v = friezeGain₀ e ∨ v - w = friezeGain₀ e := by rfl

/-- Two vertices $v_{m_1, j_1}$ and $v_{m_2, j_2}$ are adjacent in the covering graph if and only
if $|m_2 - m_1| = 1$. -/
theorem friezeCoveringGraph₀_adj_iff_abs_sub_eq_one (v w : FriezeGroup) :
    friezeCoveringGraph₀.Adj v w ↔ |w.fst - v.fst| = 1 := by
  rcases v with ⟨m₁, j₁⟩
  rcases w with ⟨m₂, j₂⟩
  simp only [friezeCoveringGraph₀_adj_iff, Fin.exists_fin_two, friezeGain₀_zero, friezeGain₀_one,
    FriezeGroup.ext_iff, FriezeGroup.sub_fst, FriezeGroup.sub_snd]
  constructor
  · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)) <;>
      (try rw [h1]) <;>
      (try rw [show m₂ - m₁ = -(m₁ - m₂) by ring, h1]) <;>
      norm_num
  · intro habs
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h1 | hm1
    · rcases frieze_zmod2_cases (j₂ - j₁) with hj | hj
      · left; left; exact ⟨h1, hj⟩
      · right; left; exact ⟨h1, hj⟩
    · have h1 : m₁ - m₂ = 1 := by omega
      rcases frieze_zmod2_cases (j₁ - j₂) with hj | hj
      · left; right; exact ⟨h1, hj⟩
      · right; right; exact ⟨h1, hj⟩

/-- Explicit finite neighbor set of a vertex $v_{m, j}$ in the covering graph. -/
def friezeNeighborFinset (v : FriezeGroup) : Finset FriezeGroup :=
  {⟨v.fst + 1, 0⟩, ⟨v.fst + 1, 1⟩, ⟨v.fst - 1, 0⟩, ⟨v.fst - 1, 1⟩}

theorem friezeCoveringGraph₀_neighborSet_eq (v : FriezeGroup) :
    friezeCoveringGraph₀.neighborSet v = (friezeNeighborFinset v : Set FriezeGroup) := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, friezeCoveringGraph₀_adj_iff_abs_sub_eq_one,
    friezeNeighborFinset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, FriezeGroup.ext_iff]
  constructor
  · intro habs
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h1 | hm1
    · rcases frieze_zmod2_cases w.snd with hj | hj
      · left; exact ⟨by omega, hj⟩
      · right; left; exact ⟨by omega, hj⟩
    · rcases frieze_zmod2_cases w.snd with hj | hj
      · right; right; left; exact ⟨by omega, hj⟩
      · right; right; right; exact ⟨by omega, hj⟩
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩) <;> (rw [h1]; norm_num)

/-- Finiteness of each neighborhood in the covering graph `friezeCoveringGraph₀`. -/
scoped instance instFintypeFriezeCoveringGraph₀NeighborSet (v : FriezeGroup) :
    Fintype (friezeCoveringGraph₀.neighborSet v) :=
  Fintype.ofFinset (friezeNeighborFinset v) fun w ↦ by
    rw [← Finset.mem_coe, ← friezeCoveringGraph₀_neighborSet_eq v]

/-- Every vertex of the frieze covering graph has degree $4$ (Figure 3). -/
theorem friezeCoveringGraph₀_degree (v : FriezeGroup) : friezeCoveringGraph₀.degree v = 4 := by
  have hnb : friezeCoveringGraph₀.neighborFinset v = friezeNeighborFinset v := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_neighborSet,
      friezeCoveringGraph₀_neighborSet_eq v, Finset.mem_coe]
  rw [SimpleGraph.degree, hnb, friezeNeighborFinset]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hpm : v.fst + 1 ≠ v.fst - 1 := by omega
  have h1 : (⟨v.fst + 1, 0⟩ : FriezeGroup) ∉
      ({⟨v.fst + 1, 1⟩, ⟨v.fst - 1, 0⟩, ⟨v.fst - 1, 1⟩} : Finset FriezeGroup) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, FriezeGroup.ext_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h01 h
    · exact hpm h
    · exact hpm h
  have h2 : (⟨v.fst + 1, 1⟩ : FriezeGroup) ∉
      ({⟨v.fst - 1, 0⟩, ⟨v.fst - 1, 1⟩} : Finset FriezeGroup) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, FriezeGroup.ext_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hpm h
  have h3 : (⟨v.fst - 1, 0⟩ : FriezeGroup) ∉ ({⟨v.fst - 1, 1⟩} : Finset FriezeGroup) := by
    simp only [Finset.mem_singleton, FriezeGroup.ext_iff]
    rintro ⟨_, h⟩; exact h01 h
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-! ### Real and complex frieze representations $\tau$ and dual characters $\chi_{\omega, \iota}$ -/

/-- Helper constructing a vector in `EuclideanSpace 𝕜 (Fin 2)` from two coordinates. -/
def vec2 {𝕜 : Type*} (x y : 𝕜) : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![x, y]

theorem vec2_def {𝕜 : Type*} (x y : 𝕜) : vec2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem vec2_zero {𝕜 : Type*} (x y : 𝕜) : vec2 x y 0 = x := by rfl
@[simp, grind =] theorem vec2_one {𝕜 : Type*} (x y : 𝕜) : vec2 x y 1 = y := by rfl

/-- Linear isometric reflection $(a_1, a_2) \mapsto (a_1, -a_2)$ on $\mathbb{K}^2$. -/
def friezeRefl (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 2) where
  toFun a := vec2 (a 0) (-a 1)
  invFun a := vec2 (a 0) (-a 1)
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv a := by ext i; fin_cases i <;> simp
  norm_map' a := by
    change ‖vec2 (a 0) (-a 1)‖ = ‖a‖
    have hsq : ‖vec2 (a 0) (-a 1)‖ ^ 2 = ‖a‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (vec2 (a 0) (-a 1)), norm_nonneg a]

@[simp, grind =]
theorem friezeRefl_apply (𝕜 : Type*) [RCLike 𝕜] (a : EuclideanSpace 𝕜 (Fin 2)) :
    friezeRefl 𝕜 a = vec2 (a 0) (-a 1) := by rfl

private theorem friezeRefl_pow_apply (𝕜 : Type*) [RCLike 𝕜] (j : ZMod 2)
    (a : EuclideanSpace 𝕜 (Fin 2)) :
    (friezeRefl 𝕜 ^ j.val) a = vec2 (a 0) ((-1 : 𝕜) ^ j.val * a 1) := by
  rcases frieze_zmod2_cases j with rfl | rfl
  · ext i; fin_cases i <;> simp
  · rw [frieze_zmod2_val_one, pow_one, pow_one]
    ext i; fin_cases i <;> simp

private def friezeTauOf (𝕜 : Type*) [RCLike 𝕜] :
    Multiplicative FriezeGroup →*
      (EuclideanSpace 𝕜 (Fin 2) ≃ᵃⁱ[𝕜] EuclideanSpace 𝕜 (Fin 2)) where
  toFun g :=
    (AffineIsometryEquiv.vaddConst 𝕜 (vec2 ((Multiplicative.toAdd g).fst : 𝕜) 0)) *
      (friezeRefl 𝕜 ^ (Multiplicative.toAdd g).snd.val).toAffineIsometryEquiv
  map_one' := by
    ext a i
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
      AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      toAdd_one, FriezeGroup.zero_fst, FriezeGroup.zero_snd, Int.cast_zero, ZMod.val_zero,
      pow_zero, LinearIsometryEquiv.coe_one, id_eq, vadd_eq_add, PiLp.add_apply,
      AffineIsometryEquiv.coe_one]
    fin_cases i <;> simp
  map_mul' g₁ g₂ := by
    ext a i
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
      AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
      toAdd_mul, FriezeGroup.add_fst, FriezeGroup.add_snd, friezeRefl_pow_apply, vadd_eq_add,
      PiLp.add_apply]
    fin_cases i
    · simp only [Fin.zero_eta, vec2_zero, Int.cast_add]; ring
    · simp only [Fin.mk_one, vec2_one, add_zero, frieze_neg_one_pow_zmod2_add]; ring

private theorem friezeTauOf_ofAdd_apply (𝕜 : Type*) [RCLike 𝕜] (m : ℤ) (j : ZMod 2)
    (a : EuclideanSpace 𝕜 (Fin 2)) :
    friezeTauOf 𝕜 (Multiplicative.ofAdd ⟨m, j⟩) a =
      vec2 (a 0 + (m : 𝕜)) ((-1 : 𝕜) ^ j.val * a 1) := by
  change (AffineIsometryEquiv.vaddConst 𝕜 (vec2 (m : 𝕜) 0) *
      (friezeRefl 𝕜 ^ j.val).toAffineIsometryEquiv) a = _
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    friezeRefl_pow_apply, vadd_eq_add]
  ext i; fin_cases i <;> simp

/-- The real affine isometric representation $\tau : \Gamma \to \mathrm{Isom}(\mathbb{R}^2)$ of
the frieze group $p11m$: $\tau(m, j)(a_1, a_2) = (a_1 + m, (-1)^j a_2)$. -/
def friezeTauReal :
    Multiplicative FriezeGroup →*
      (EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  friezeTauOf ℝ

/-- The complex affine isometric representation $\tau : \Gamma \to \mathrm{Isom}(\mathbb{C}^2)$ of
the frieze group $p11m$: $\tau(m, j)(a_1, a_2) = (a_1 + m, (-1)^j a_2)$. -/
def friezeTau :
    Multiplicative FriezeGroup →*
      (EuclideanSpace ℂ (Fin 2) ≃ᵃⁱ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  friezeTauOf ℂ

@[simp, grind =]
theorem friezeTauReal_ofAdd_apply (m : ℤ) (j : ZMod 2) (a : EuclideanSpace ℝ (Fin 2)) :
    friezeTauReal (Multiplicative.ofAdd ⟨m, j⟩) a =
      vec2 (a 0 + (m : ℝ)) ((-1 : ℝ) ^ j.val * a 1) :=
  friezeTauOf_ofAdd_apply ℝ m j a

@[simp, grind =]
theorem friezeTau_ofAdd_apply (m : ℤ) (j : ZMod 2) (a : EuclideanSpace ℂ (Fin 2)) :
    friezeTau (Multiplicative.ofAdd ⟨m, j⟩) a =
      vec2 (a 0 + (m : ℂ)) ((-1 : ℂ) ^ j.val * a 1) :=
  friezeTauOf_ofAdd_apply ℂ m j a

/-- The linear part $d\tau(m, j)$ drops the horizontal translation $m$ and acts by
$(a_1, a_2) \mapsto (a_1, (-1)^j a_2)$. -/
@[simp, grind =]
theorem dτ_friezeTau_ofAdd_apply (m : ℤ) (j : ZMod 2) (a : EuclideanSpace ℂ (Fin 2)) :
    dτ friezeTau (Multiplicative.ofAdd ⟨m, j⟩) a =
      vec2 (a 0) ((-1 : ℂ) ^ j.val * a 1) := by
  rw [dτ_apply_eq_sub, friezeTau_ofAdd_apply, friezeTau_ofAdd_apply]
  ext i; fin_cases i <;> simp

private theorem frieze_zmod2_toCircle_coe (a : ZMod 2) :
    (ZMod.toCircle a : ℂ) = (-1 : ℂ) ^ a.val := by
  rcases frieze_zmod2_cases a with rfl | rfl
  · simp
  · rw [frieze_zmod2_val_one, pow_one, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl,
      ZMod.toCircle_natCast]
    have h : 2 * (Real.pi : ℂ) * I * ((1 : ℕ) : ℂ) / (2 : ℕ) = Real.pi * I := by
      push_cast; ring
    rw [h, Complex.exp_pi_mul_I]

/-- The character $\chi_{\omega, \iota} \in \widehat{\Gamma}$ on
$\Gamma = \mathbb{Z} \times \mathbb{Z}_2$, parametrized by $\omega \in \mathbb{T}$ and
$k \in \mathbb{Z}_2$ (corresponding to $\iota = (-1)^k \in \{1, -1\}$), with
$\chi_{\omega, (-1)^k}(m, j) = \omega^m (-1)^{kj}$. -/
def friezeChar (ω : Circle) (k : ZMod 2) : PontryaginDual (Multiplicative FriezeGroup) where
  toFun g := ω ^ (Multiplicative.toAdd g).fst *
    ZMod.toCircle (k * (Multiplicative.toAdd g).snd)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, FriezeGroup.add_fst, FriezeGroup.add_snd, zpow_add, mul_add,
      AddChar.map_add_eq_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := continuous_of_discreteTopology

theorem friezeChar_def (ω : Circle) (k : ZMod 2) (g : Multiplicative FriezeGroup) :
    friezeChar ω k g =
      ω ^ (Multiplicative.toAdd g).fst * ZMod.toCircle (k * (Multiplicative.toAdd g).snd) := by
  rfl

@[simp, grind =]
theorem friezeChar_apply (ω : Circle) (k : ZMod 2) (m : ℤ) (j : ZMod 2) :
    friezeChar ω k (Multiplicative.ofAdd ⟨m, j⟩) = ω ^ m * ZMod.toCircle (k * j) := by rfl

/-- Complex value of $\chi_{\omega, (-1)^k}(m, j) = \omega^m ((-1)^k)^j$. -/
theorem friezeChar_coe_ofAdd (ω : Circle) (k : ZMod 2) (m : ℤ) (j : ZMod 2) :
    (friezeChar ω k (Multiplicative.ofAdd ⟨m, j⟩) : ℂ) =
      (ω : ℂ) ^ m * ((-1 : ℂ) ^ k.val) ^ j.val := by
  rw [friezeChar_apply, Circle.coe_mul, Circle.coe_zpow, frieze_zmod2_toCircle_coe]
  congr 1
  rw [← pow_mul]
  have hkj : k * j = ((k.val * j.val : ℕ) : ZMod 2) := by simp
  rw [hkj, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod (k.val * j.val) 2
  conv_rhs => rw [← hdiv, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]

/-- The parametrization $(\omega, k) \mapsto \chi_{\omega, (-1)^k}$ is a bijection from
$\mathbb{T} \times \mathbb{Z}_2$ onto the Pontryagin dual $\widehat{\Gamma}$. -/
theorem friezeChar_bijective : Function.Bijective (Function.uncurry friezeChar) := by
  constructor
  · rintro ⟨ω₁, k₁⟩ ⟨ω₂, k₂⟩ h
    have h10 := congrArg (fun χ : PontryaginDual (Multiplicative FriezeGroup) ↦
      χ (Multiplicative.ofAdd ⟨1, 0⟩)) h
    have h01 := congrArg (fun χ : PontryaginDual (Multiplicative FriezeGroup) ↦
      (χ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)) h
    simp only [Function.uncurry_apply_pair, friezeChar_apply, zpow_one, mul_zero,
      AddChar.map_zero_eq_one, mul_one] at h10
    simp only [Function.uncurry_apply_pair, friezeChar_coe_ofAdd, zpow_zero, one_mul,
      frieze_zmod2_val_one, pow_one] at h01
    have hk : k₁ = k₂ := by
      rcases frieze_zmod2_cases k₁ with rfl | rfl <;>
        rcases frieze_zmod2_cases k₂ with rfl | rfl
      · rfl
      · simp [frieze_zmod2_val_one] at h01; norm_num at h01
      · simp [frieze_zmod2_val_one] at h01; norm_num at h01
      · rfl
    exact Prod.ext h10 hk
  · intro χ
    set ω : Circle := χ (Multiplicative.ofAdd ⟨1, 0⟩)
    set α : ℂ := (χ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)
    have hα2 : α ^ 2 = 1 := by
      have hadd : (⟨0, 1⟩ : FriezeGroup) + ⟨0, 1⟩ = 0 := by ext <;> decide
      have h := congrArg (fun g ↦ (χ g : ℂ))
        (show Multiplicative.ofAdd (⟨0, 1⟩ : FriezeGroup) *
            Multiplicative.ofAdd (⟨0, 1⟩ : FriezeGroup) = 1 by
          rw [← ofAdd_add, hadd]; rfl)
      simp only [map_mul, Circle.coe_mul, map_one, Circle.coe_one] at h
      simpa [sq] using h
    have hα_cases : α = 1 ∨ α = -1 := by
      rcases mul_eq_zero.mp (by linear_combination hα2 : (α - 1) * (α + 1) = 0) with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    obtain ⟨k, hk⟩ : ∃ k : ZMod 2, (-1 : ℂ) ^ k.val = α := by
      rcases hα_cases with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [frieze_zmod2_val_one, h]⟩
    refine ⟨(ω, k), ?_⟩
    ext g
    have hg : g = Multiplicative.ofAdd ⟨(Multiplicative.toAdd g).fst,
        (Multiplicative.toAdd g).snd⟩ := rfl
    set m := (Multiplicative.toAdd g).fst
    set j := (Multiplicative.toAdd g).snd
    rw [hg]
    change (friezeChar ω k (Multiplicative.ofAdd ⟨m, j⟩) : ℂ) =
      (χ (Multiplicative.ofAdd ⟨m, j⟩) : ℂ)
    rw [friezeChar_coe_ofAdd, hk, friezeGroup_ofAdd_decomp m j, map_mul, Circle.coe_mul,
      map_zpow, map_pow, Circle.coe_zpow, Circle.coe_pow]

/-! ### Example 5.3: General two-loop frieze gain framework -/

/-- The general two-loop frieze gain framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$ of
Example 5.3 for an arbitrary pair $\varphi = (\varphi_{e_1}, \varphi_{e_2})$ of bounded linear
functionals on $\mathbb{C}^2$. -/
def friezeGainFramework₀ (φ : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) :
    GainFramework FriezeGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 2)) ℂ where
  G₀ := friezeGraph₀
  m := friezeGain₀
  φ := φ
  τ := friezeTau

theorem friezeGainFramework₀_def (φ : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) :
    friezeGainFramework₀ φ = ⟨friezeGraph₀, friezeGain₀, φ, friezeTau⟩ := by rfl

/-- Equation `(Ex:dlOrbit)` of Example 5.3: explicit rows of the orbit matrix
$O_{\mathcal{G}_0}(\chi_{\omega, \iota})$. -/
theorem friezeGainFramework₀_orbitMatrix_apply
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ))
    (ω : Circle) (k : ZMod 2) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2))) :
    (friezeGainFramework₀ φ).orbitMatrix (friezeChar ω k) a 0 =
        φ 0 (a () - (ω : ℂ) • dτ friezeTau (Multiplicative.ofAdd ⟨1, 0⟩) (a ())) ∧
      (friezeGainFramework₀ φ).orbitMatrix (friezeChar ω k) a 1 =
        φ 1 (a () - ((ω : ℂ) * (-1 : ℂ) ^ k.val) •
          dτ friezeTau (Multiplicative.ofAdd ⟨1, 1⟩) (a ())) := by
  constructor
  · rw [GainFramework.orbitMatrix_apply]
    change φ 0 (a () - (friezeChar ω k (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ) •
      dτ friezeTau (Multiplicative.ofAdd ⟨1, 0⟩) (a ())) = _
    rw [friezeChar_coe_ofAdd]; simp
  · rw [GainFramework.orbitMatrix_apply]
    change φ 1 (a () - (friezeChar ω k (Multiplicative.ofAdd ⟨1, 1⟩) : ℂ) •
      dτ friezeTau (Multiplicative.ofAdd ⟨1, 1⟩) (a ())) = _
    rw [friezeChar_coe_ofAdd]; simp [frieze_zmod2_val_one]

/-- The generating pair $T = (d\tau(1, 0), d\tau(0, 1))$ of Example 5.3. -/
def friezeGenPair : Fin 2 → FriezeGroup := ![⟨1, 0⟩, ⟨0, 1⟩]

@[simp, grind =] theorem friezeGenPair_zero : friezeGenPair 0 = ⟨1, 0⟩ := by rfl
@[simp, grind =] theorem friezeGenPair_one : friezeGenPair 1 = ⟨0, 1⟩ := by rfl

/-- The pair $(d\tau(1, 0), d\tau(0, 1))$ generates the point group $d\tau(\Gamma)$. -/
theorem isPointGroupGeneratingTuple_frieze :
    IsPointGroupGeneratingTuple friezeTau friezeGenPair := by
  rw [isPointGroupGeneratingTuple_iff]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Multiplicative.ofAdd (friezeGenPair j), rfl⟩
  · rintro _ ⟨g, rfl⟩
    have hg : g = Multiplicative.ofAdd ⟨(Multiplicative.toAdd g).fst,
        (Multiplicative.toAdd g).snd⟩ := rfl
    set m := (Multiplicative.toAdd g).fst
    set j := (Multiplicative.toAdd g).snd
    rw [hg, friezeGroup_ofAdd_decomp m j, map_mul, map_zpow, map_pow]
    refine Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨0, rfl⟩)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨1, rfl⟩)) _)

/-- First joint eigenvector $a_{\lambda_1} = (1, 0)$ for $\lambda_1 = (1, 1)$. -/
def friezeEigVec1 : EuclideanSpace ℂ (Fin 2) := vec2 1 0
/-- Second joint eigenvector $a_{\lambda_2} = (0, 1)$ for $\lambda_2 = (1, -1)$. -/
def friezeEigVec2 : EuclideanSpace ℂ (Fin 2) := vec2 0 1

theorem friezeEigVec1_def : friezeEigVec1 = vec2 1 0 := by rfl
theorem friezeEigVec2_def : friezeEigVec2 = vec2 0 1 := by rfl

private theorem constVec_friezeEigVec1_ne_zero :
    constVec Unit friezeEigVec1 ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2)) ↦ x () 0) h
  simp [friezeEigVec1_def] at h0

private theorem constVec_friezeEigVec2_ne_zero :
    constVec Unit friezeEigVec2 ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2)) ↦ x () 1) h
  simp [friezeEigVec2_def] at h1

theorem isJointEigenvector_friezeEigVec1 :
    IsJointEigenvector (dτTuple friezeTau friezeGenPair) ![1, 1] friezeEigVec1 := by
  rw [isJointEigenvector_iff]
  refine ⟨fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
      simp [friezeEigVec1_def] at h0, fun j ↦ ?_⟩
  fin_cases j
  · ext i; fin_cases i <;>
      simp [friezeGenPair_zero, friezeEigVec1_def]
  · ext i; fin_cases i <;>
      simp [friezeGenPair_one, friezeEigVec1_def, frieze_zmod2_val_one]

theorem isJointEigenvector_friezeEigVec2 :
    IsJointEigenvector (dτTuple friezeTau friezeGenPair) ![1, -1] friezeEigVec2 := by
  rw [isJointEigenvector_iff]
  refine ⟨fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
      simp [friezeEigVec2_def] at h1, fun j ↦ ?_⟩
  fin_cases j
  · ext i; fin_cases i <;>
      simp [friezeGenPair_zero, friezeEigVec2_def]
  · ext i; fin_cases i <;>
      simp [friezeGenPair_one, friezeEigVec2_def, frieze_zmod2_val_one]

/-- Example 5.3: The joint spectrum of $T = (d\tau(1, 0), d\tau(0, 1))$ is
$\{(1, 1), (1, -1)\}$. -/
theorem jointSpectrum_friezeTuple :
    jointSpectrum (dτTuple friezeTau friezeGenPair) = {![1, 1], ![1, -1]} := by
  ext μ
  simp only [mem_jointSpectrum_iff, isJointEigenvector_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha_ne, ha_eig⟩
    have h0_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (ha_eig 0)
    have h0_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (ha_eig 0)
    have h1_0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (ha_eig 1)
    have h1_1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (ha_eig 1)
    simp only [dτCLM_apply, friezeGenPair_zero, dτ_friezeTau_ofAdd_apply, vec2_zero,
      vec2_one, ZMod.val_zero, pow_zero, one_mul, PiLp.smul_apply, smul_eq_mul] at h0_0 h0_1
    simp only [dτCLM_apply, friezeGenPair_one, dτ_friezeTau_ofAdd_apply, vec2_zero,
      vec2_one, frieze_zmod2_val_one, pow_one, neg_one_mul, PiLp.smul_apply,
      smul_eq_mul] at h1_0 h1_1
    have hxy : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha_ne (by ext i; fin_cases i <;> simp [hall.1, hall.2])
    rcases hxy with ha0 | ha1
    · left
      have hμ0 : μ 0 = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h0_0)).resolve_right ha0)
      have hμ1 : μ 1 = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1_0)).resolve_right ha0)
      ext j; fin_cases j <;> simp [hμ0, hμ1]
    · right
      have hμ0 : μ 0 = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h0_1)).resolve_right ha1)
      have hμ1 : μ 1 = -1 :=
        eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp (by linear_combination -h1_1)).resolve_right ha1)
      ext j; fin_cases j <;> simp [hμ0, hμ1]
  · rintro (rfl | rfl)
    · exact ⟨friezeEigVec1, isJointEigenvector_iff.mp isJointEigenvector_friezeEigVec1⟩
    · exact ⟨friezeEigVec2, isJointEigenvector_iff.mp isJointEigenvector_friezeEigVec2⟩

private theorem frieze_char_ext_generators
    {χ₁ χ₂ : PontryaginDual (Multiplicative FriezeGroup)}
    (h10 : (χ₁ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ) = (χ₂ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ))
    (h01 : (χ₁ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ) = (χ₂ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)) :
    χ₁ = χ₂ := by
  ext g
  have hg : g = Multiplicative.ofAdd ⟨(Multiplicative.toAdd g).fst,
      (Multiplicative.toAdd g).snd⟩ := rfl
  rw [hg, friezeGroup_ofAdd_decomp (Multiplicative.toAdd g).fst (Multiplicative.toAdd g).snd]
  change (χ₁ _ : ℂ) = (χ₂ _ : ℂ)
  simp only [map_mul, Circle.coe_mul, map_zpow, map_pow, Circle.coe_zpow, Circle.coe_pow, h10, h01]

/-- The two joint spectral characters satisfy $\bar{\chi}_{\lambda_1} = \chi_{1, 1}$ and
$\bar{\chi}_{\lambda_2} = \chi_{1, -1}$. -/
theorem jointSpectralChar_frieze_eq :
    jointSpectralChar isPointGroupGeneratingTuple_frieze
        (mem_jointSpectrum_iff.mpr ⟨friezeEigVec1, isJointEigenvector_friezeEigVec1⟩) =
        friezeChar 1 0 ∧
      jointSpectralChar isPointGroupGeneratingTuple_frieze
        (mem_jointSpectrum_iff.mpr ⟨friezeEigVec2, isJointEigenvector_friezeEigVec2⟩) =
        friezeChar 1 1 := by
  refine ⟨frieze_char_ext_generators ?_ ?_, frieze_char_ext_generators ?_ ?_⟩
  · rw [friezeChar_coe_ofAdd]
    simpa using jointSpectralChar_coe_ofAdd_gen isPointGroupGeneratingTuple_frieze
      (mem_jointSpectrum_iff.mpr ⟨friezeEigVec1, isJointEigenvector_friezeEigVec1⟩) 0
  · rw [friezeChar_coe_ofAdd]
    simpa using jointSpectralChar_coe_ofAdd_gen isPointGroupGeneratingTuple_frieze
      (mem_jointSpectrum_iff.mpr ⟨friezeEigVec1, isJointEigenvector_friezeEigVec1⟩) 1
  · rw [friezeChar_coe_ofAdd]
    simpa using jointSpectralChar_coe_ofAdd_gen isPointGroupGeneratingTuple_frieze
      (mem_jointSpectrum_iff.mpr ⟨friezeEigVec2, isJointEigenvector_friezeEigVec2⟩) 0
  · rw [friezeChar_coe_ofAdd]
    simpa [frieze_zmod2_val_one] using jointSpectralChar_coe_ofAdd_gen
      isPointGroupGeneratingTuple_frieze
      (mem_jointSpectrum_iff.mpr ⟨friezeEigVec2, isJointEigenvector_friezeEigVec2⟩) 1

/-- Example 5.3: The joint spectral points are
$\Omega_{js}(\tau) = \{\chi_{1, 1}, \chi_{1, -1}\}$. -/
theorem jointSpectralPoints_friezeTau :
    jointSpectralPoints friezeTau = {friezeChar 1 0, friezeChar 1 1} := by
  rw [jointSpectralPoints_eq_tuple isPointGroupGeneratingTuple_frieze]
  obtain ⟨h1, h2⟩ := jointSpectralChar_frieze_eq
  ext χ
  simp only [mem_jointSpectralPointsTuple_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    have hmem : μ ∈ ({![1, 1], ![1, -1]} : Set (Fin 2 → ℂ)) := by
      rwa [← jointSpectrum_friezeTuple]
    rcases hmem with rfl | rfl
    · left; exact h1
    · right; exact h2
  · rintro (rfl | rfl)
    · exact ⟨![1, 1], mem_jointSpectrum_iff.mpr ⟨friezeEigVec1, isJointEigenvector_friezeEigVec1⟩,
        h1⟩
    · exact ⟨![1, -1],
        mem_jointSpectrum_iff.mpr ⟨friezeEigVec2, isJointEigenvector_friezeEigVec2⟩, h2⟩

/-- Example 5.3: The joint spectral $\chi$-symmetric vectors are the constant translations with
values $a_{\lambda_1} = (1, 0)$ and $a_{\lambda_2} = (0, 1)$. -/
theorem friezeGainFramework₀_chiSymVec_jointSpectral
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) (γ : FriezeGroup) :
    (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 0) (constVec Unit friezeEigVec1) γ =
        constVec Unit friezeEigVec1 ∧
      (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 1) (constVec Unit friezeEigVec2) γ =
        constVec Unit friezeEigVec2 := by
  obtain ⟨h1, h2⟩ := jointSpectralChar_frieze_eq
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact (friezeGainFramework₀ φ).chiSymVec_jointSpectralChar_constVec_apply
      isPointGroupGeneratingTuple_frieze
      (mem_jointSpectrum_iff.mpr ⟨friezeEigVec1, isJointEigenvector_friezeEigVec1⟩)
      isJointEigenvector_friezeEigVec1 γ
  · rw [← h2]
    exact (friezeGainFramework₀ φ).chiSymVec_jointSpectralChar_constVec_apply
      isPointGroupGeneratingTuple_frieze
      (mem_jointSpectrum_iff.mpr ⟨friezeEigVec2, isJointEigenvector_friezeEigVec2⟩)
      isJointEigenvector_friezeEigVec2 γ

/-- Example 5.3: The two joint spectral $\chi$-symmetric vectors span the $2$-dimensional
translation space $Z_{\mathcal{G}_0}$. -/
theorem span_friezeJointSpectralVecs_eq_translationSubmodule
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) :
    Submodule.span ℂ
        {(friezeGainFramework₀ φ).chiSymVec (friezeChar 1 0) (constVec Unit friezeEigVec1),
          (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 1) (constVec Unit friezeEigVec2)} =
        (friezeGainFramework₀ φ).translationSubmodule ∧
      Module.finrank ℂ (friezeGainFramework₀ φ).translationSubmodule = 2 := by
  have h1eq :
      (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 0) (constVec Unit friezeEigVec1) =
        translationVec FriezeGroup Unit friezeEigVec1 := by
    ext γ v i
    rw [translationVec_apply, (friezeGainFramework₀_chiSymVec_jointSpectral φ γ).1]
  have h2eq :
      (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 1) (constVec Unit friezeEigVec2) =
        translationVec FriezeGroup Unit friezeEigVec2 := by
    ext γ v i
    rw [translationVec_apply, (friezeGainFramework₀_chiSymVec_jointSpectral φ γ).2]
  constructor
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro f (rfl | rfl) <;>
        rw [SetLike.mem_coe, GainFramework.mem_translationSubmodule_iff,
          GainFramework.isTranslation_iff_exists_translationVec]
      · exact ⟨friezeEigVec1, h1eq⟩
      · exact ⟨friezeEigVec2, h2eq⟩
    · intro f hf
      rw [GainFramework.mem_translationSubmodule_iff,
        GainFramework.isTranslation_iff_exists_translationVec] at hf
      obtain ⟨a, rfl⟩ := hf
      have ha : a = a 0 • friezeEigVec1 + a 1 • friezeEigVec2 := by
        ext i; fin_cases i <;> simp [friezeEigVec1_def, friezeEigVec2_def]
      have hf_eq : translationVec FriezeGroup Unit a =
          a 0 • (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 0) (constVec Unit friezeEigVec1) +
          a 1 • (friezeGainFramework₀ φ).chiSymVec (friezeChar 1 1)
            (constVec Unit friezeEigVec2) := by
        rw [h1eq, h2eq, ← translationVec_smul, ← translationVec_smul, ← translationVec_add, ← ha]
      rw [hf_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [GainFramework.finrank_translationSubmodule, finrank_euclideanSpace_fin]

/-! ### $\ell_q$-norm functionals on $\mathbb{R}^2$ ($1 < q < \infty$) and vertex placement $p$ -/

/-- The $\ell_q$-norm $\|a\|_q = (|a_1|^q + |a_2|^q)^{1/q}$ on $\mathbb{R}^2$. -/
def lqNorm (q : ℝ) (a : EuclideanSpace ℝ (Fin 2)) : ℝ := (|a 0| ^ q + |a 1| ^ q) ^ (1 / q)

theorem lqNorm_def (q : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    lqNorm q a = (|a 0| ^ q + |a 1| ^ q) ^ (1 / q) := by rfl

/-- The signed coordinate power $a^{(k)} = (\mathrm{sgn}(a_1)|a_1|^k, \mathrm{sgn}(a_2)|a_2|^k)$
on $\mathbb{R}^2$. -/
def signedPow (k : ℝ) (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (Real.sign (a 0) * |a 0| ^ k) (Real.sign (a 1) * |a 1| ^ k)

theorem signedPow_def (k : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    signedPow k a = vec2 (Real.sign (a 0) * |a 0| ^ k) (Real.sign (a 1) * |a 1| ^ k) := by rfl
@[simp, grind =] theorem signedPow_zero (k : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    signedPow k a 0 = Real.sign (a 0) * |a 0| ^ k := by rfl
@[simp, grind =] theorem signedPow_one (k : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    signedPow k a 1 = Real.sign (a 1) * |a 1| ^ k := by rfl

/-- The $\ell_q$-norm gradient vector $\|a\|_q^{1 - q} a^{(q - 1)} \in \mathbb{R}^2$. -/
def lqGrad (q : ℝ) (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (lqNorm q a) ^ (1 - q) • signedPow (q - 1) a

theorem lqGrad_def (q : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    lqGrad q a = (lqNorm q a) ^ (1 - q) • signedPow (q - 1) a := by rfl

private theorem hasDerivAt_abs_add_mul_rpow {q : ℝ} (hq : 1 < q) (x v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |x + t * v| ^ q) (q * Real.sign x * |x| ^ (q - 1) * v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpow := hlin.neg.rpow_const (p := q) (Or.inl (by simp; linarith))
    have hev : (fun t : ℝ ↦ |x + t * v| ^ q) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ (-(x + t * v)) ^ q) := by
      have hmem : (fun t : ℝ ↦ x + t * v) ⁻¹' Set.Iio 0 ∈ 𝓝 (0 : ℝ) :=
        (isOpen_Iio.preimage (by fun_prop)).mem_nhds (by simpa using hx)
      filter_upwards [hmem] with t ht; rw [abs_of_neg ht]
    have hderiv := hpow.congr_of_eventuallyEq hev
    rw [Real.sign_of_neg hx, abs_of_neg hx]
    convert hderiv using 1; simp; ring
  · simp only [zero_add, Real.sign_zero, mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hq0 : q ≠ 0 := by linarith
    have hqm1 : 0 < q - 1 := by linarith
    have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (q - 1))) :=
      ((Real.continuous_rpow_const hqm1.le).comp continuous_abs).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [abs_zero, Real.zero_rpow hqm1.ne'] at h0
    have hnorm : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1) * |v| ^ q) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using h0.mul_const (|v| ^ q)
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [Real.norm_eq_abs, smul_eq_mul, zero_add, zero_mul, abs_zero, Real.zero_rpow hq0,
      sub_zero, abs_mul, abs_inv]
    rw [Real.mul_rpow (abs_nonneg t) (abs_nonneg v),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) q)
        (Real.rpow_nonneg (abs_nonneg v) q))]
    have hdiv : |t|⁻¹ * |t| ^ q = |t| ^ (q - 1) := by
      rw [Real.rpow_sub (abs_pos.mpr ht), Real.rpow_one, div_eq_inv_mul]
    rw [← mul_assoc, hdiv]
  · have hpow := hlin.rpow_const (p := q) (Or.inl (by linarith))
    have hev : (fun t : ℝ ↦ |x + t * v| ^ q) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ (x + t * v) ^ q) := by
      have hmem : (fun t : ℝ ↦ x + t * v) ⁻¹' Set.Ioi 0 ∈ 𝓝 (0 : ℝ) :=
        (isOpen_Ioi.preimage (by fun_prop)).mem_nhds (by simpa using hx)
      filter_upwards [hmem] with t ht; rw [abs_of_pos ht]
    have hderiv := hpow.congr_of_eventuallyEq hev
    rw [Real.sign_of_pos hx, abs_of_pos hx]
    convert hderiv using 1; simp; ring

/-- For $q \in (1, \infty)$ and $a \neq 0$ in $\mathbb{R}^2$, the directional derivative of the
$\ell_q$-norm at $a$ in direction $u$ is $\|a\|_q^{1-q} \langle a^{(q-1)}, u \rangle$. -/
theorem hasDerivAt_lqNorm_add_smul {q : ℝ} (hq : 1 < q)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ lqNorm q (a + t • u))
      ((lqNorm q a) ^ (1 - q) * ⟪signedPow (q - 1) a, u⟫_ℝ) 0 := by
  have hsum := (hasDerivAt_abs_add_mul_rpow hq (a 0) (u 0)).add
    (hasDerivAt_abs_add_mul_rpow hq (a 1) (u 1))
  have hfpos : 0 < |a 0| ^ q + |a 1| ^ q := by
    have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra h; push Not at h
      exact ha (by ext i; fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr h0) q) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr h1) q)
  have hcomp := hsum.rpow_const (p := 1 / q) (Or.inl (by simpa using hfpos.ne'))
  have hfun : (fun t : ℝ ↦ lqNorm q (a + t • u)) =
      (fun t : ℝ ↦ (|a 0 + t * u 0| ^ q + |a 1 + t * u 1| ^ q) ^ (1 / q)) := by
    funext t; simp [lqNorm_def]
  rw [hfun]
  convert hcomp using 1
  have hq0 : q ≠ 0 := by linarith
  have hexp : (lqNorm q a) ^ (1 - q) = (|a 0| ^ q + |a 1| ^ q) ^ (1 / q - 1) := by
    rw [lqNorm_def, ← Real.rpow_mul hfpos.le]; congr 1; field_simp [hq0]
  have hinner : ⟪signedPow (q - 1) a, u⟫_ℝ =
      Real.sign (a 0) * |a 0| ^ (q - 1) * u 0 + Real.sign (a 1) * |a 1| ^ (q - 1) * u 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [signedPow_zero, signedPow_one, star_trivial]; ring
  rw [hexp, hinner]
  simp only [Pi.add_apply, zero_mul, add_zero]
  field_simp [hq0]

/-- The real vertex placement $p : \Gamma \to \mathbb{R}^2$ of Section 5.2:
$p(v_{m, j}) = (m, (-1)^{j + 1})$. -/
def friezePlacement (v : FriezeGroup) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (v.fst : ℝ) ((-1 : ℝ) ^ (v.snd.val + 1))

theorem friezePlacement_def (v : FriezeGroup) :
    friezePlacement v = vec2 (v.fst : ℝ) ((-1 : ℝ) ^ (v.snd.val + 1)) := by rfl
@[simp, grind =] theorem friezePlacement_zero (m : ℤ) :
    friezePlacement ⟨m, 0⟩ = vec2 (m : ℝ) (-1) := by simp [friezePlacement_def]
@[simp, grind =] theorem friezePlacement_one (m : ℤ) :
    friezePlacement ⟨m, 1⟩ = vec2 (m : ℝ) 1 := by simp [friezePlacement_def, frieze_zmod2_val_one]

/-- Equivariance of the vertex placement $p$ under the frieze representation $\tau$:
$p(v + w) = \tau(v) p(w)$ for all $v, w \in \Gamma$. -/
theorem friezePlacement_equivariant (v w : FriezeGroup) :
    friezePlacement (v + w) = friezeTauReal (Multiplicative.ofAdd v) (friezePlacement w) := by
  rcases v with ⟨m₁, j₁⟩
  rcases w with ⟨m₂, j₂⟩
  rw [friezeTauReal_ofAdd_apply]
  ext i; fin_cases i
  · simp [friezePlacement_def, add_comm]
  · simp only [Fin.mk_one, friezePlacement_def, FriezeGroup.add_snd, vec2_one, pow_succ,
      frieze_neg_one_pow_zmod2_add]; ring

/-- Edge difference vector $d_{e_1} = p(v_{0,0}) - \tau(1, 0) p(v_{0,0}) = (-1, 0)$. -/
def friezeEdgeDiff₁ : EuclideanSpace ℝ (Fin 2) :=
  friezePlacement ⟨0, 0⟩ - friezeTauReal (Multiplicative.ofAdd ⟨1, 0⟩) (friezePlacement ⟨0, 0⟩)

/-- Edge difference vector $d_{e_2} = p(v_{0,0}) - \tau(1, 1) p(v_{0,0}) = (-1, -2)$. -/
def friezeEdgeDiff₂ : EuclideanSpace ℝ (Fin 2) :=
  friezePlacement ⟨0, 0⟩ - friezeTauReal (Multiplicative.ofAdd ⟨1, 1⟩) (friezePlacement ⟨0, 0⟩)

/-- Edge difference vector $d_{e_3} = p(v_{0,0}) - \tau(2, 1) p(v_{0,0}) = (-2, -2)$. -/
def friezeEdgeDiff₃ : EuclideanSpace ℝ (Fin 2) :=
  friezePlacement ⟨0, 0⟩ - friezeTauReal (Multiplicative.ofAdd ⟨2, 1⟩) (friezePlacement ⟨0, 0⟩)

theorem friezeEdgeDiff₁_eq : friezeEdgeDiff₁ = vec2 (-1) 0 := by
  rw [friezeEdgeDiff₁, friezeTauReal_ofAdd_apply, friezePlacement_zero]
  ext i; fin_cases i <;> simp

theorem friezeEdgeDiff₂_eq : friezeEdgeDiff₂ = vec2 (-1) (-2) := by
  rw [friezeEdgeDiff₂, friezeTauReal_ofAdd_apply, friezePlacement_zero]
  ext i; fin_cases i <;> simp [frieze_zmod2_val_one]; norm_num

theorem friezeEdgeDiff₃_eq : friezeEdgeDiff₃ = vec2 (-2) (-2) := by
  rw [friezeEdgeDiff₃, friezeTauReal_ofAdd_apply, friezePlacement_zero]
  ext i; fin_cases i <;> simp [frieze_zmod2_val_one]; norm_num

/-- Exact simplified $\ell_q$-gradient for $e_1$:
$\|d_{e_1}\|_q^{1-q} d_{e_1}^{(q-1)} = (-1, 0)$ for $1 < q$. -/
theorem lqGrad_friezeEdgeDiff₁ {q : ℝ} (hq : 1 < q) :
    lqGrad q friezeEdgeDiff₁ = vec2 (-1) 0 := by
  have hq0 : q ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  rw [lqGrad_def, friezeEdgeDiff₁_eq, lqNorm_def, signedPow_def]
  ext i; fin_cases i
  · simp [Real.zero_rpow hq0, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  · simp [Real.zero_rpow hqm1]

/-- Exact simplified $\ell_q$-gradient for $e_2$:
$\|d_{e_2}\|_q^{1-q} d_{e_2}^{(q-1)} = (1 + 2^q)^{(1-q)/q} (-1, -2^{q-1})$ for $1 < q$. -/
theorem lqGrad_friezeEdgeDiff₂ {q : ℝ} (hq : 1 < q) :
    lqGrad q friezeEdgeDiff₂ =
      (1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) • vec2 (-1) (-(2 : ℝ) ^ (q - 1)) := by
  have hq0 : q ≠ 0 := by linarith
  have hpow : ((1 + (2 : ℝ) ^ q) ^ (1 / q)) ^ (1 - q) = (1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hq0]
  rw [lqGrad_def, friezeEdgeDiff₂_eq, lqNorm_def, signedPow_def]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, abs_neg, abs_one,
      Real.one_rpow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), hpow]; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, abs_neg, abs_one,
      Real.one_rpow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0), hpow]; ring

/-- Exact simplified $\ell_q$-gradient for $e_3$:
$\|d_{e_3}\|_q^{1-q} d_{e_3}^{(q-1)} = 2^{1/q - 1} (-1, -1)$ for $1 < q$. -/
theorem lqGrad_friezeEdgeDiff₃ {q : ℝ} (hq : 1 < q) :
    lqGrad q friezeEdgeDiff₃ = (2 : ℝ) ^ (1 / q - 1) • vec2 (-1) (-1) := by
  have hq0 : q ≠ 0 := by linarith
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsum : (2 : ℝ) ^ q + (2 : ℝ) ^ q = (2 : ℝ) ^ (q + 1) := by
    rw [← two_mul, Real.rpow_add h2pos, Real.rpow_one, mul_comm]
  have hcoeff : (((2 : ℝ) ^ (q + 1)) ^ (1 / q)) ^ (1 - q) * (2 : ℝ) ^ (q - 1) =
      (2 : ℝ) ^ (1 / q - 1) := by
    rw [← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos]
    congr 1; field_simp [hq0]; ring
  rw [lqGrad_def, friezeEdgeDiff₃_eq, lqNorm_def, signedPow_def]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, abs_neg,
      abs_of_pos h2pos, hsum, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)]
    linear_combination -hcoeff
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, abs_neg,
      abs_of_pos h2pos, hsum, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)]
    linear_combination -hcoeff

/-! ### Example 5.4: Two-loop $\ell_q$-gain framework $\mathcal{G}_0$ -/

/-- Bilinear dot-product functional $a \mapsto w_0 a_0 + w_1 a_1$ on $\mathbb{C}^2$. -/
def dotFunctional2 (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (w 0 : ℂ) * a 0 + (w 1 : ℂ) * a 1
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun c a ↦ by simp; ring }

@[simp, grind =]
theorem dotFunctional2_apply (w : EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℂ (Fin 2)) :
    dotFunctional2 w a = (w 0 : ℂ) * a 0 + (w 1 : ℂ) * a 1 := by rfl

/-- The two $\ell_q$-edge functionals $(\varphi_{e_1}, \varphi_{e_2})$ of Example 5.4. -/
def friezeLqPhi₀ (q : ℝ) : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
  ![dotFunctional2 (lqGrad q friezeEdgeDiff₁), dotFunctional2 (lqGrad q friezeEdgeDiff₂)]

@[simp]
theorem friezeLqPhi₀_zero {q : ℝ} (hq : 1 < q) (a : EuclideanSpace ℂ (Fin 2)) :
    friezeLqPhi₀ q 0 a = -a 0 := by
  simp only [friezeLqPhi₀, Matrix.cons_val_zero, lqGrad_friezeEdgeDiff₁ hq, dotFunctional2_apply,
    vec2_zero, vec2_one]
  push_cast; ring

@[simp]
theorem friezeLqPhi₀_one {q : ℝ} (hq : 1 < q) (a : EuclideanSpace ℂ (Fin 2)) :
    friezeLqPhi₀ q 1 a =
      -(((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) * a 0 -
        (((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) * (2 : ℝ) ^ (q - 1) : ℝ) : ℂ) * a 1 := by
  simp only [friezeLqPhi₀, Matrix.cons_val_one, Matrix.cons_val_zero, lqGrad_friezeEdgeDiff₂ hq,
    dotFunctional2_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
  push_cast; ring

/-- The two-loop $\ell_q$-gain framework $\mathcal{G}_0$ of Example 5.4. -/
def friezeLqGainFramework₀ (q : ℝ) :
    GainFramework FriezeGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 2)) ℂ :=
  friezeGainFramework₀ (friezeLqPhi₀ q)

theorem friezeLqGainFramework₀_def (q : ℝ) :
    friezeLqGainFramework₀ q = friezeGainFramework₀ (friezeLqPhi₀ q) := by rfl

/-- Equation `(Ex:diamondp)` of Example 5.4: explicit $2 \times 2$ orbit matrix of
$\mathcal{G}_0$. -/
theorem friezeLq₀_orbitMatrix_apply {q : ℝ} (hq : 1 < q)
    (ω : Circle) (k : ZMod 2) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2))) :
    (friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k) a 0 =
        -(1 - (ω : ℂ)) * a () 0 ∧
      (friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k) a 1 =
        -(((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) *
            (1 - (ω : ℂ) * (-1 : ℂ) ^ k.val) * a () 0 -
          (((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (q - 1) : ℝ) : ℂ) *
            ((ω : ℂ) * (-1 : ℂ) ^ k.val + 1) * a () 1 := by
  obtain ⟨h0, h1⟩ := friezeGainFramework₀_orbitMatrix_apply (friezeLqPhi₀ q) ω k a
  rw [friezeLqGainFramework₀_def, h0, h1, friezeLqPhi₀_zero hq, friezeLqPhi₀_one hq]
  constructor
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dτ_friezeTau_ofAdd_apply, vec2_zero]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dτ_friezeTau_ofAdd_apply, vec2_zero,
      vec2_one, frieze_zmod2_val_one, pow_one, neg_one_mul]
    push_cast; ring

private theorem frieze_scale2_ne_zero {q : ℝ} :
    (((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < (1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact_mod_cast hpos.ne'

private theorem frieze_two_rpow_ne_zero (r : ℝ) : (((2 : ℝ) ^ r : ℝ) : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  exact_mod_cast hpos.ne'

private theorem friezeLq₀_mem_ker_iff {q : ℝ} (hq : 1 < q)
    (ω : Circle) (k : ZMod 2) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2))) :
    a ∈ LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k)).toLinearMap ↔
      (1 - (ω : ℂ)) * a () 0 = 0 ∧
      (1 - (ω : ℂ) * (-1 : ℂ) ^ k.val) * a () 0 +
        (((2 : ℝ) ^ (q - 1) : ℝ) : ℂ) * ((ω : ℂ) * (-1 : ℂ) ^ k.val + 1) * a () 1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  obtain ⟨h0, h1⟩ := friezeLq₀_orbitMatrix_apply hq ω k a
  have hc : (((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) ≠ 0 := frieze_scale2_ne_zero
  constructor
  · intro ha
    have he0 : (friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k) a 0 = 0 := by rw [ha]; rfl
    have he1 : (friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k) a 1 = 0 := by rw [ha]; rfl
    rw [h0] at he0; rw [h1] at he1
    refine ⟨by linear_combination -he0, ?_⟩
    have hfac : -(((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) *
        ((1 - (ω : ℂ) * (-1 : ℂ) ^ k.val) * a () 0 +
          (((2 : ℝ) ^ (q - 1) : ℝ) : ℂ) * ((ω : ℂ) * (-1 : ℂ) ^ k.val + 1) * a () 1) = 0 := by
      linear_combination he1
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hc)
  · rintro ⟨he0, he1⟩
    ext e; fin_cases e
    · change (friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k) a 0 = 0
      rw [h0]; linear_combination -he0
    · change (friezeLqGainFramework₀ q).orbitMatrix (friezeChar ω k) a 1 = 0
      rw [h1]; linear_combination -(((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) * he1

/-- Example 5.4: For $q \in (1, \infty)$, the RUM spectrum of $\mathcal{G}_0$ is
$\Omega(\mathcal{G}_0) = \{\chi_{1, 1}, \chi_{1, -1}, \chi_{-1, 1}\}$. -/
theorem friezeLq₀_rumSpectrum_eq {q : ℝ} (hq : 1 < q) :
    (friezeLqGainFramework₀ q).rumSpectrum =
      {friezeChar 1 0, friezeChar 1 1, friezeChar (-1) 0} := by
  ext χ
  rw [GainFramework.mem_rumSpectrum_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha_ne, ha_ker⟩
    obtain ⟨⟨ω, k⟩, rfl⟩ := friezeChar_bijective.2 χ
    simp only [Function.uncurry_apply_pair] at ha_ker ⊢
    obtain ⟨he0, he1⟩ := (friezeLq₀_mem_ker_iff hq ω k a).mp ha_ker
    have h2ne : (((2 : ℝ) ^ (q - 1) : ℝ) : ℂ) ≠ 0 := frieze_two_rpow_ne_zero (q - 1)
    by_cases hω1 : (ω : ℂ) = 1
    · have hω : ω = 1 := Subtype.ext hω1
      subst hω
      rcases frieze_zmod2_cases k with rfl | rfl
      · left; rfl
      · right; left; rfl
    · have ha0 : a () 0 = 0 :=
        (mul_eq_zero.mp he0).resolve_left (sub_ne_zero.mpr (Ne.symm hω1))
      have ha1 : a () 1 ≠ 0 := fun h1 ↦ ha_ne (by ext v i; fin_cases i <;> simp [ha0, h1])
      rw [ha0, mul_zero, zero_add] at he1
      have hfac : (ω : ℂ) * (-1 : ℂ) ^ k.val + 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right ha1)).resolve_left h2ne
      rcases frieze_zmod2_cases k with rfl | rfl
      · right; right
        have hω : ω = -1 := by
          apply Subtype.ext
          simp only [ZMod.val_zero, pow_zero, mul_one] at hfac
          simp only [Circle.coe_neg, Circle.coe_one]
          exact eq_neg_of_add_eq_zero_left hfac
        rw [hω]
      · exfalso
        simp only [frieze_zmod2_val_one, pow_one, mul_neg, mul_one] at hfac
        exact hω1 (by linear_combination -hfac)
  · rintro (rfl | rfl | rfl)
    · refine ⟨constVec Unit friezeEigVec1, constVec_friezeEigVec1_ne_zero, ?_⟩
      change _ ∈ LinearMap.ker _
      rw [friezeLq₀_mem_ker_iff hq]; simp [friezeEigVec1_def]
    · refine ⟨constVec Unit friezeEigVec2, constVec_friezeEigVec2_ne_zero, ?_⟩
      change _ ∈ LinearMap.ker _
      rw [friezeLq₀_mem_ker_iff hq]; simp [friezeEigVec2_def, frieze_zmod2_val_one]
    · refine ⟨constVec Unit friezeEigVec2, constVec_friezeEigVec2_ne_zero, ?_⟩
      change _ ∈ LinearMap.ker _
      rw [friezeLq₀_mem_ker_iff hq]; simp [friezeEigVec2_def]

/-- Example 5.4: $\ker O_{\mathcal{G}_0}(\chi_{1, 1}) = \mathrm{span}_{\mathbb{C}}\{(1, 0)\}$
and has dimension $1$. -/
theorem friezeLq₀_ker_orbitMatrix_one_zero {q : ℝ} (hq : 1 < q) :
    LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar 1 0)).toLinearMap =
        Submodule.span ℂ {constVec Unit friezeEigVec1} ∧
      Module.finrank ℂ
        (LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar 1 0)).toLinearMap) =
        1 := by
  have h2ne : (((2 : ℝ) ^ (q - 1) : ℝ) : ℂ) ≠ 0 := frieze_two_rpow_ne_zero (q - 1)
  have hker :
      LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar 1 0)).toLinearMap =
        Submodule.span ℂ {constVec Unit friezeEigVec1} := by
    ext a
    rw [friezeLq₀_mem_ker_iff hq, Submodule.mem_span_singleton]
    simp only [Circle.coe_one, sub_self, zero_mul, ZMod.val_zero, pow_zero, mul_one, zero_add,
      true_and]
    constructor
    · intro h
      have ha1 : a () 1 = 0 :=
        (mul_eq_zero.mp h).resolve_left (mul_ne_zero h2ne (by norm_num))
      exact ⟨a () 0, by ext v i; fin_cases i <;> simp [friezeEigVec1_def, ha1]⟩
    · rintro ⟨c, rfl⟩; simp [friezeEigVec1_def]
  exact ⟨hker, by rw [hker, finrank_span_singleton constVec_friezeEigVec1_ne_zero]⟩

/-- Example 5.4: $\ker O_{\mathcal{G}_0}(\chi_{1, -1}) = \mathrm{span}_{\mathbb{C}}\{(0, 1)\}$
and has dimension $1$. -/
theorem friezeLq₀_ker_orbitMatrix_one_one {q : ℝ} (hq : 1 < q) :
    LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar 1 1)).toLinearMap =
        Submodule.span ℂ {constVec Unit friezeEigVec2} ∧
      Module.finrank ℂ
        (LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar 1 1)).toLinearMap) =
        1 := by
  have hker :
      LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar 1 1)).toLinearMap =
        Submodule.span ℂ {constVec Unit friezeEigVec2} := by
    ext a
    rw [friezeLq₀_mem_ker_iff hq, Submodule.mem_span_singleton]
    simp only [Circle.coe_one, sub_self, zero_mul, frieze_zmod2_val_one, pow_one, one_mul,
      sub_neg_eq_add, neg_add_cancel, mul_zero, add_zero, true_and]
    constructor
    · intro h
      have ha0 : a () 0 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact ⟨a () 1, by ext v i; fin_cases i <;> simp [friezeEigVec2_def, ha0]⟩
    · rintro ⟨c, rfl⟩; simp [friezeEigVec2_def]
  exact ⟨hker, by rw [hker, finrank_span_singleton constVec_friezeEigVec2_ne_zero]⟩

/-- Example 5.4: $\ker O_{\mathcal{G}_0}(\chi_{-1, 1}) = \mathrm{span}_{\mathbb{C}}\{(0, 1)\}$
and has dimension $1$. -/
theorem friezeLq₀_ker_orbitMatrix_neg_one_zero {q : ℝ} (hq : 1 < q) :
    LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar (-1) 0)).toLinearMap =
        Submodule.span ℂ {constVec Unit friezeEigVec2} ∧
      Module.finrank ℂ
        (LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar (-1) 0)).toLinearMap) =
        1 := by
  have hker :
      LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar (-1) 0)).toLinearMap =
        Submodule.span ℂ {constVec Unit friezeEigVec2} := by
    ext a
    rw [friezeLq₀_mem_ker_iff hq, Submodule.mem_span_singleton]
    simp only [Circle.coe_neg, Circle.coe_one, sub_neg_eq_add, ZMod.val_zero, pow_zero, mul_one,
      neg_add_cancel, mul_zero, zero_mul, add_zero, and_self]
    constructor
    · intro h
      have ha0 : a () 0 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      exact ⟨a () 1, by ext v i; fin_cases i <;> simp [friezeEigVec2_def, ha0]⟩
    · rintro ⟨c, rfl⟩; simp [friezeEigVec2_def]
  exact ⟨hker, by rw [hker, finrank_span_singleton constVec_friezeEigVec2_ne_zero]⟩

/-- Example 5.4: The alternating periodic $\chi$-symmetric flex $z(\chi_{-1, 1}, (0, 1))$ has
components $z_{(m, j)} = (0, (-1)^m (-1)^j)$. -/
theorem friezeLq₀_chiSymVec_neg_one_zero (q : ℝ) (m : ℤ) (j : ZMod 2) :
    ((friezeLqGainFramework₀ q).chiSymVec (friezeChar (-1) 0)
        (constVec Unit friezeEigVec2) ⟨m, j⟩) () =
      vec2 0 ((-1 : ℂ) ^ m * (-1 : ℂ) ^ j.val) := by
  rw [GainFramework.chiSymVec_apply, constVec_apply]
  change (friezeChar (-1) 0 (Multiplicative.ofAdd ⟨m, j⟩) : ℂ) •
      dτ friezeTau (Multiplicative.ofAdd ⟨m, j⟩) friezeEigVec2 = _
  rw [friezeChar_coe_ofAdd, dτ_friezeTau_ofAdd_apply]
  ext i; fin_cases i <;> simp [friezeEigVec2_def]

/-- Example 5.4 (via Theorem 4.8): For $q \in (1, \infty)$, the space
$\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes has dimension $3$. -/
theorem friezeLq₀_finrank_twistedAPFlexSubmodule {q : ℝ} (hq : 1 < q) :
    Module.finrank ℂ (friezeLqGainFramework₀ q).twistedAPFlexSubmodule = 3 := by
  classical
  have hrum := friezeLq₀_rumSpectrum_eq hq
  have hfin : (friezeLqGainFramework₀ q).rumSpectrum.Finite := by
    rw [hrum]; exact Set.toFinite _
  rw [GainFramework.finrank_twistedAPFlexSubmodule_eq_sum_finrank_ker_orbitMatrix _ hfin]
  have hset : hfin.toFinset = {friezeChar 1 0, friezeChar 1 1, friezeChar (-1) 0} := by
    ext χ; simp [hrum]
  have h1ne : (1 : Circle) ≠ -1 := fun h ↦ by
    have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h
    simp only [Circle.coe_one, Circle.coe_neg] at hc; norm_num at hc
  have hne1 : friezeChar 1 0 ≠ friezeChar 1 1 :=
    friezeChar_bijective.1.ne (by simp : ((1 : Circle), (0 : ZMod 2)) ≠ (1, 1))
  have hne2 : friezeChar 1 0 ≠ friezeChar (-1) 0 :=
    friezeChar_bijective.1.ne (by simp [h1ne] : ((1 : Circle), (0 : ZMod 2)) ≠ (-1, 0))
  have hne3 : friezeChar 1 1 ≠ friezeChar (-1) 0 :=
    friezeChar_bijective.1.ne (by simp [h1ne] : ((1 : Circle), (1 : ZMod 2)) ≠ (-1, 0))
  rw [hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [(friezeLq₀_ker_orbitMatrix_one_zero hq).2, (friezeLq₀_ker_orbitMatrix_one_one hq).2,
      (friezeLq₀_ker_orbitMatrix_neg_one_zero hq).2]
    norm_num
  · simp [hne3]
  · simp [hne1, hne2]

/-! ### Example 5.5: Three-loop $\ell_q$-gain framework $\mathcal{G}_1$ and twisted AP rigidity -/

/-- The single-vertex directed multigraph $G_1 = G_0 + e_3$ with three loops of Example 5.5. -/
def friezeGraph₁ : DirectedMultigraph Unit (Fin 3) where
  src _ := ()
  tgt _ := ()

theorem friezeGraph₁_def : friezeGraph₁ = ⟨fun _ ↦ (), fun _ ↦ ()⟩ := by rfl
@[simp, grind =] theorem friezeGraph₁_src (e : Fin 3) : friezeGraph₁.src e = () := by rfl
@[simp, grind =] theorem friezeGraph₁_tgt (e : Fin 3) : friezeGraph₁.tgt e = () := by rfl

/-- The extended gain assignment $m(e_1) = (1, 0)$, $m(e_2) = (1, 1)$, $m(e_3) = (2, 1)$ of
Example 5.5. -/
def friezeGain₁ : Fin 3 → FriezeGroup := ![⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩]

theorem friezeGain₁_def : friezeGain₁ = ![⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩] := by rfl
@[simp, grind =] theorem friezeGain₁_zero : friezeGain₁ 0 = ⟨1, 0⟩ := by rfl
@[simp, grind =] theorem friezeGain₁_one : friezeGain₁ 1 = ⟨1, 1⟩ := by rfl
@[simp, grind =] theorem friezeGain₁_two : friezeGain₁ 2 = ⟨2, 1⟩ := by rfl

/-- The three $\ell_q$-edge functionals $(\varphi_{e_1}, \varphi_{e_2}, \varphi_{e_3})$ of
Example 5.5. -/
def friezeLqPhi₁ (q : ℝ) : Fin 3 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) :=
  ![dotFunctional2 (lqGrad q friezeEdgeDiff₁),
    dotFunctional2 (lqGrad q friezeEdgeDiff₂),
    dotFunctional2 (lqGrad q friezeEdgeDiff₃)]

@[simp]
theorem friezeLqPhi₁_zero {q : ℝ} (hq : 1 < q) (a : EuclideanSpace ℂ (Fin 2)) :
    friezeLqPhi₁ q 0 a = -a 0 := by
  simpa [friezeLqPhi₁, friezeLqPhi₀] using friezeLqPhi₀_zero hq a

@[simp]
theorem friezeLqPhi₁_one {q : ℝ} (hq : 1 < q) (a : EuclideanSpace ℂ (Fin 2)) :
    friezeLqPhi₁ q 1 a =
      -(((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) * a 0 -
        (((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) * (2 : ℝ) ^ (q - 1) : ℝ) : ℂ) * a 1 := by
  simpa [friezeLqPhi₁, friezeLqPhi₀] using friezeLqPhi₀_one hq a

@[simp]
theorem friezeLqPhi₁_two {q : ℝ} (hq : 1 < q) (a : EuclideanSpace ℂ (Fin 2)) :
    friezeLqPhi₁ q 2 a =
      -(((2 : ℝ) ^ (1 / q - 1) : ℝ) : ℂ) * a 0 - (((2 : ℝ) ^ (1 / q - 1) : ℝ) : ℂ) * a 1 := by
  simp only [friezeLqPhi₁, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    lqGrad_friezeEdgeDiff₃ hq, dotFunctional2_apply, PiLp.smul_apply, smul_eq_mul,
    vec2_zero, vec2_one]
  push_cast; ring

/-- The three-loop $\ell_q$-gain framework $\mathcal{G}_1 = \mathcal{G}_0 + e_3$ of
Example 5.5. -/
def friezeLqGainFramework₁ (q : ℝ) :
    GainFramework FriezeGroup Unit (Fin 3) (EuclideanSpace ℂ (Fin 2)) ℂ where
  G₀ := friezeGraph₁
  m := friezeGain₁
  φ := friezeLqPhi₁ q
  τ := friezeTau

theorem friezeLqGainFramework₁_def (q : ℝ) :
    friezeLqGainFramework₁ q = ⟨friezeGraph₁, friezeGain₁, friezeLqPhi₁ q, friezeTau⟩ := by rfl

/-- Example 5.5: Explicit $3 \times 2$ orbit matrix $O_{\mathcal{G}_1}(\chi_{\omega, \iota})$
of $\mathcal{G}_1$. -/
theorem friezeLq₁_orbitMatrix_apply {q : ℝ} (hq : 1 < q)
    (ω : Circle) (k : ZMod 2) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2))) :
    (friezeLqGainFramework₁ q).orbitMatrix (friezeChar ω k) a 0 =
        -(1 - (ω : ℂ)) * a () 0 ∧
      (friezeLqGainFramework₁ q).orbitMatrix (friezeChar ω k) a 1 =
        -(((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) *
            (1 - (ω : ℂ) * (-1 : ℂ) ^ k.val) * a () 0 -
          (((1 + (2 : ℝ) ^ q) ^ ((1 - q) / q) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (q - 1) : ℝ) : ℂ) *
            ((ω : ℂ) * (-1 : ℂ) ^ k.val + 1) * a () 1 ∧
      (friezeLqGainFramework₁ q).orbitMatrix (friezeChar ω k) a 2 =
        -(((2 : ℝ) ^ (1 / q - 1) : ℝ) : ℂ) *
            (1 - (ω : ℂ) ^ 2 * (-1 : ℂ) ^ k.val) * a () 0 -
          (((2 : ℝ) ^ (1 / q - 1) : ℝ) : ℂ) *
            ((ω : ℂ) ^ 2 * (-1 : ℂ) ^ k.val + 1) * a () 1 := by
  obtain ⟨h0, h1⟩ := friezeLq₀_orbitMatrix_apply hq ω k a
  refine ⟨?_, ?_, ?_⟩
  · simpa [GainFramework.orbitMatrix_apply, friezeLqGainFramework₁_def, friezeLqGainFramework₀_def,
      friezeGainFramework₀_def, friezeLqPhi₁, friezeLqPhi₀] using h0
  · simpa [GainFramework.orbitMatrix_apply, friezeLqGainFramework₁_def, friezeLqGainFramework₀_def,
      friezeGainFramework₀_def, friezeLqPhi₁, friezeLqPhi₀] using h1
  · rw [GainFramework.orbitMatrix_apply]
    change friezeLqPhi₁ q 2 (a () - (friezeChar ω k (Multiplicative.ofAdd ⟨2, 1⟩) : ℂ) •
      dτ friezeTau (Multiplicative.ofAdd ⟨2, 1⟩) (a ())) = _
    rw [friezeChar_coe_ofAdd, friezeLqPhi₁_two hq]
    simp only [frieze_zmod2_val_one, pow_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      dτ_friezeTau_ofAdd_apply, vec2_zero, vec2_one, neg_one_mul, zpow_two]
    ring

/-- Example 5.5: Every vector in $\ker O_{\mathcal{G}_1}(\chi)$ lies in
$\ker O_{\mathcal{G}_0}(\chi)$. -/
theorem friezeLq₁_ker_le_ker₀ (q : ℝ) (χ : PontryaginDual (Multiplicative FriezeGroup)) :
    LinearMap.ker ((friezeLqGainFramework₁ q).orbitMatrix χ).toLinearMap ≤
      LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix χ).toLinearMap := by
  intro a ha
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at ha ⊢
  ext e; fin_cases e
  · have h0 := congrArg (fun y : PiLp 2 (fun _ : Fin 3 ↦ ℂ) ↦ y 0) ha
    simpa [GainFramework.orbitMatrix_apply, friezeLqGainFramework₁_def, friezeLqGainFramework₀_def,
      friezeGainFramework₀_def, friezeLqPhi₁, friezeLqPhi₀] using h0
  · have h1 := congrArg (fun y : PiLp 2 (fun _ : Fin 3 ↦ ℂ) ↦ y 1) ha
    simpa [GainFramework.orbitMatrix_apply, friezeLqGainFramework₁_def, friezeLqGainFramework₀_def,
      friezeGainFramework₀_def, friezeLqPhi₁, friezeLqPhi₀] using h1

/-- Example 5.5: For $q \in (1, \infty)$, the RUM spectrum of $\mathcal{G}_1$ equals the set of
joint spectral points $\Omega(\mathcal{G}_1) = \Omega_{js}(\tau) = \{\chi_{1,1}, \chi_{1,-1}\}$.
-/
theorem friezeLq₁_rumSpectrum_eq {q : ℝ} (hq : 1 < q) :
    (friezeLqGainFramework₁ q).rumSpectrum = jointSpectralPoints friezeTau := by
  refine Subset.antisymm ?_ (friezeLqGainFramework₁ q).jointSpectralPoints_subset_rumSpectrum
  intro χ hχ
  have hχ0 : χ ∈ (friezeLqGainFramework₀ q).rumSpectrum := by
    rw [GainFramework.mem_rumSpectrum_iff] at hχ ⊢
    obtain ⟨a, ha_ne, ha_ker⟩ := hχ
    exact ⟨a, ha_ne, friezeLq₁_ker_le_ker₀ q χ ha_ker⟩
  rw [friezeLq₀_rumSpectrum_eq hq] at hχ0
  rw [jointSpectralPoints_friezeTau]
  rcases hχ0 with rfl | rfl | rfl
  · left; rfl
  · right; rfl
  · exfalso
    rw [GainFramework.mem_rumSpectrum_iff] at hχ
    obtain ⟨a, ha_ne, ha_ker⟩ := hχ
    have ha0 : a ∈ LinearMap.ker
        ((friezeLqGainFramework₀ q).orbitMatrix (friezeChar (-1) 0)).toLinearMap :=
      friezeLq₁_ker_le_ker₀ q (friezeChar (-1) 0) ha_ker
    rw [(friezeLq₀_ker_orbitMatrix_neg_one_zero hq).1, Submodule.mem_span_singleton] at ha0
    obtain ⟨c, hc⟩ := ha0
    have hrow2 : (friezeLqGainFramework₁ q).orbitMatrix (friezeChar (-1) 0) a 2 = 0 := by
      have h' : (friezeLqGainFramework₁ q).orbitMatrix (friezeChar (-1) 0) a = 0 := ha_ker
      rw [h']; rfl
    rw [(friezeLq₁_orbitMatrix_apply hq (-1) 0 a).2.2, ← hc] at hrow2
    simp only [PiLp.smul_apply, constVec_apply, friezeEigVec2_def, vec2_zero, vec2_one,
      smul_eq_mul, mul_zero, mul_one, Circle.coe_neg, Circle.coe_one, even_two, Even.neg_pow,
      one_pow, ZMod.val_zero, pow_zero, zero_sub] at hrow2
    have h2ne : (((2 : ℝ) ^ (1 / q - 1) : ℝ) : ℂ) ≠ 0 := frieze_two_rpow_ne_zero (1 / q - 1)
    have hc0 : c = 0 :=
      (mul_eq_zero.mp (by linear_combination hrow2 :
        (-(((2 : ℝ) ^ (1 / q - 1) : ℝ) : ℂ) * (1 + 1)) * c = 0)).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr h2ne) (by norm_num))
    exact ha_ne (by rw [← hc, hc0, zero_smul])

private theorem friezeLq₁_js_and_trans_of_eig (q : ℝ)
    {χ : PontryaginDual (Multiplicative FriezeGroup)} {μ : Fin 2 → ℂ}
    {v : EuclideanSpace ℂ (Fin 2)} (hv : IsJointEigenvector (dτTuple friezeTau friezeGenPair) μ v)
    (hχ : jointSpectralChar isPointGroupGeneratingTuple_frieze
        (mem_jointSpectrum_iff.mpr ⟨v, hv⟩) = χ)
    {c : ℂ} (hc : c ≠ 0) :
    (friezeLqGainFramework₁ q).IsJointSpectralChiSymVec
        ((friezeLqGainFramework₁ q).chiSymVec χ (c • constVec Unit v)) ∧
      (friezeLqGainFramework₁ q).IsTranslation
        ((friezeLqGainFramework₁ q).chiSymVec χ (c • constVec Unit v)) := by
  subst hχ
  have heig : IsJointEigenvector (dτTuple friezeTau friezeGenPair) μ (c • v) := by
    rw [isJointEigenvector_iff]
    obtain ⟨hne, heq⟩ := isJointEigenvector_iff.mp hv
    exact ⟨smul_ne_zero hc hne, fun j ↦ by rw [map_smul, heq j, smul_comm]⟩
  have hμ : μ ∈ jointSpectrum (dτTuple friezeTau friezeGenPair) := mem_jointSpectrum_iff.mpr ⟨v, hv⟩
  have hvec : c • constVec Unit v = constVec Unit (c • v) := by ext w i; simp
  rw [GainFramework.isJointSpectralChiSymVec_def, GainFramework.isTranslation_def]
  refine ⟨⟨2, friezeGenPair, isPointGroupGeneratingTuple_frieze, μ, hμ, c • v, heig,
      by rw [hvec]; rfl⟩,
    ⟨c • v, fun γ ↦ by
      rw [hvec]
      exact (friezeLqGainFramework₁ q).chiSymVec_jointSpectralChar_constVec_apply
        isPointGroupGeneratingTuple_frieze hμ heig γ⟩⟩

/-- Example 5.5: For $q \in (1, \infty)$, every nonzero $\chi$-symmetric flex of $\mathcal{G}_1$
is a joint spectral $\chi$-symmetric vector and hence a translation. -/
theorem friezeLq₁_isJointSpectralChiSymVec_of_isChiSymFlex {q : ℝ} (hq : 1 < q)
    (χ : PontryaginDual (Multiplicative FriezeGroup))
    (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 2)))
    (ha : a ≠ 0) (hflex : (friezeLqGainFramework₁ q).IsChiSymFlex χ a) :
    (friezeLqGainFramework₁ q).IsJointSpectralChiSymVec ((friezeLqGainFramework₁ q).chiSymVec χ a) ∧
      (friezeLqGainFramework₁ q).IsTranslation ((friezeLqGainFramework₁ q).chiSymVec χ a) := by
  have hχ : χ ∈ (friezeLqGainFramework₁ q).rumSpectrum :=
    ((friezeLqGainFramework₁ q).isChiSymFlex_iff_mem_rumSpectrum_and_ker ha).mp hflex |>.1
  have hker : a ∈ LinearMap.ker ((friezeLqGainFramework₀ q).orbitMatrix χ).toLinearMap :=
    friezeLq₁_ker_le_ker₀ q χ (((friezeLqGainFramework₁ q).isChiSymFlex_iff).mp hflex)
  rw [friezeLq₁_rumSpectrum_eq hq, jointSpectralPoints_friezeTau] at hχ
  obtain ⟨hjs1, hjs2⟩ := jointSpectralChar_frieze_eq
  rcases hχ with rfl | rfl
  · rw [(friezeLq₀_ker_orbitMatrix_one_zero hq).1, Submodule.mem_span_singleton] at hker
    obtain ⟨c, rfl⟩ := hker
    exact friezeLq₁_js_and_trans_of_eig q isJointEigenvector_friezeEigVec1 hjs1
      (fun hc0 ↦ ha (by rw [hc0, zero_smul]))
  · rw [(friezeLq₀_ker_orbitMatrix_one_one hq).1, Submodule.mem_span_singleton] at hker
    obtain ⟨c, rfl⟩ := hker
    exact friezeLq₁_js_and_trans_of_eig q isJointEigenvector_friezeEigVec2 hjs2
      (fun hc0 ↦ ha (by rw [hc0, zero_smul]))

/-- Example 5.5 (via Theorem 4.9): For $q \in (1, \infty)$, every twisted almost periodic flex of
$\mathcal{G}_1$ is a translation. -/
theorem friezeLq₁_twistedAPFlex_isTranslation {q : ℝ} (hq : 1 < q) :
    ∀ f ∈ (friezeLqGainFramework₁ q).twistedAPFlexSubmodule,
      (friezeLqGainFramework₁ q).IsTranslation f :=
  ((friezeLqGainFramework₁ q).twistedAPFlex_subset_translation_iff).mpr
    ⟨friezeLq₁_rumSpectrum_eq hq,
      fun χ a ha hflex ↦ (friezeLq₁_isJointSpectralChiSymVec_of_isChiSymFlex hq χ a ha hflex).2⟩

/-- Example 5.5 (submodule-equality form): For $q \in (1, \infty)$,
$\mathcal{T}(\mathcal{G}_1) = Z_{\mathcal{G}_1}$. -/
theorem friezeLq₁_twistedAPFlexSubmodule_eq_translationSubmodule {q : ℝ} (hq : 1 < q) :
    (friezeLqGainFramework₁ q).twistedAPFlexSubmodule =
      (friezeLqGainFramework₁ q).translationSubmodule :=
  ((friezeLqGainFramework₁ q).twistedAPFlexSubmodule_eq_translationSubmodule_iff).mpr
    ⟨friezeLq₁_rumSpectrum_eq hq,
      fun χ a ha hflex ↦ (friezeLq₁_isJointSpectralChiSymVec_of_isChiSymFlex hq χ a ha hflex).2⟩

end Papers.arxiv_2503_22457
