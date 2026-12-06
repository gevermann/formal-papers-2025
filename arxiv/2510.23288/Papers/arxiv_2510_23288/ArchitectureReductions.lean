module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiyuan Li, Shreya Arya, Robert Ghrist,
   "Learning from Frustration: Torsor CNNs on Graphs", arXiv:2510.23288 (v1),
   https://arxiv.org/abs/2510.23288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2510_23288.TorsorCNN

/-!
# Homogeneous-Space Mackey Convolutions and Architectural Reductions

Formalization under standard Lean axioms of Section 2.1 (`sec:works`) and Remark 4.9 in Section 4.2
(`rem:reduction`) of Li, Arya, and Ghrist (`arXiv:2510.23288v1`):
1. Mackey feature fields on $G/H$ (`IsMackeyField`, `MackeySubmodule`), bi-equivariant kernels
   (`IsBiEquivariantKernel`), group cross-correlations (`groupCorr`) and convolutions (`groupConv`),
   the Section 2.1 Representation Theorem (`exists_isBiEquivariantKernel_groupCorr`), and
   obstructions on $G = H = \mathbb{Z}/3\mathbb{Z}$ for the literal inverse-on-$h_1$ formula.
2. Specializations of Torsor Convolution Layers (`rem:reduction`): trivial representations on
   locally finite graphs and `gridGraphZ2` (4-neighbor averaging, translation equivariance,
   $90^\circ$-rotational isotropy), subgroup potentials (`SubgroupPotential`, `so2SubgroupSO3`),
   and $\mathrm{SO}(d)$ gauge-CNN and edge-dependent kernel layers (`edgeKernelTorsorConvLayer`).

## Formalization notes

* Section 2.1 (`arXiv:2510.23288v1`, `arXiv_version.tex`, line 252) writes the bi-equivariance
  condition for kernels acting on right-covariant Mackey fields $f(gh) = \rho_V(h)^{-1} f(g)$ as
  $\kappa(h_2 g h_1) = \rho_W(h_2)\,\kappa(g)\,\rho_V(h_1)^{-1}$. Because substituting $u = v h_1$
  pairs $\kappa(\cdots h_1)$ with $f(v h_1) = \rho_V(h_1)^{-1} f(v)$, preserving `IsMackeyField`
  and representing arbitrary $G$-equivariant linear maps requires $\kappa(h_2 g h_1) =
  \rho_W(h_2)\,\kappa(g)\,\rho_V(h_1)$ (`groupConv_isMackeyField`, `groupCorr_isMackeyField`,
  `exists_isBiEquivariantKernel_groupCorr`).
* Section 2.1 (`arXiv:2510.23288v1`, `arXiv_version.tex`, lines 246–254) summarizes $G$-CNNs on
  homogeneous spaces $G/H$ for Lie groups $G$ in prose. Here `IsMackeyField`,
  `IsBiEquivariantKernel`, `MackeySubmodule`, and `leftTranslateMackey` hold for arbitrary groups
  `G` and subgroups `H ≤ G`, while the convolution/cross-correlation operators (`groupCorr`,
  `groupConv`) and representation theorem (`exists_isBiEquivariantKernel_groupCorr`) are
  formalized for finite groups `[Fintype G]` over a field with `[NeZero (Fintype.card H : k)]`,
  where every $G$-equivariant linear map is represented by a pointwise function kernel rather than
  a distribution.
-/

public section

universe u x y z₁ z₂

open scoped Sym2
open PaperLib

namespace Papers.arxiv_2510_23288

/-! ### Mackey Fields and Bi-Equivariant Convolutions (`sec:works`) -/

section Mackey

/-- Left translation `(leftTranslateField g₀ f) g = f (g₀⁻¹ * g)` on functions `G → V`. -/
@[expose, nolint defsWithUnderscore]
def leftTranslateField {G V : Type*} [Group G] (g₀ : G) (f : G → V) : G → V :=
  fun g ↦ f (g₀⁻¹ * g)

@[simp] theorem leftTranslateField_apply {G V : Type*} [Group G] (g₀ : G) (f : G → V) (g : G) :
    leftTranslateField g₀ f g = f (g₀⁻¹ * g) := rfl

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Mackey condition `f (g * h) = ρ h⁻¹ (f g)` for `H ≤ G` and `ρ : Representation k H V`. -/
@[expose, nolint defsWithUnderscore]
def IsMackeyField (H : Subgroup G) (ρ : Representation k H V) (f : G → V) : Prop :=
  ∀ (g : G) (h : H), f (g * h) = ρ h⁻¹ (f g)

/-- Bi-equivariance `κ (h₂ * g * h₁) v = ρ_out h₂ (κ g (ρ_in h₁ v))` for `H ≤ G`. -/
@[expose, nolint defsWithUnderscore]
def IsBiEquivariantKernel (H : Subgroup G)
    (ρ_in : Representation k H V) (ρ_out : Representation k H W) (κ : G → V →ₗ[k] W) : Prop :=
  ∀ (g : G) (h₁ h₂ : H) (v : V), κ (h₂ * g * h₁) v = ρ_out h₂ (κ g (ρ_in h₁ v))

/-- Left translation preserves the Mackey condition. -/
theorem leftTranslateField_isMackeyField (H : Subgroup G) (ρ : Representation k H V)
    (g₀ : G) {f : G → V} (hf : IsMackeyField H ρ f) :
    IsMackeyField H ρ (leftTranslateField g₀ f) :=
  fun g h ↦ by simp only [leftTranslateField, ← mul_assoc]; exact hf (g₀⁻¹ * g) h

/-- The `k`-submodule of `G → V` consisting of Mackey fields for `(H, ρ)`. -/
@[expose, nolint defsWithUnderscore]
def MackeySubmodule (H : Subgroup G) (ρ : Representation k H V) :
    Submodule k (G → V) where
  carrier := {f : G → V | IsMackeyField H ρ f}
  add_mem' hf₁ hf₂ g h := by simp only [Pi.add_apply, hf₁ g h, hf₂ g h, map_add]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hf g h := by simp only [Pi.smul_apply, hf g h, map_smul]

@[simp] theorem mem_mackeySubmodule (H : Subgroup G) (ρ : Representation k H V) (f : G → V) :
    f ∈ MackeySubmodule H ρ ↔ IsMackeyField H ρ f := Iff.rfl

/-- Left translation by `g₀ : G` restricted to `MackeySubmodule H ρ` as a `k`-linear map. -/
@[expose, nolint defsWithUnderscore]
def leftTranslateMackey (H : Subgroup G) (ρ : Representation k H V) (g₀ : G) :
    MackeySubmodule H ρ →ₗ[k] MackeySubmodule H ρ where
  toFun f := ⟨leftTranslateField g₀ f.1, leftTranslateField_isMackeyField H ρ g₀ f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem leftTranslateMackey_apply (H : Subgroup G) (ρ : Representation k H V) (g₀ : G)
    (f : MackeySubmodule H ρ) (g : G) :
    (leftTranslateMackey H ρ g₀ f).1 g = leftTranslateField g₀ f.1 g := rfl

/-- Group cross-correlation `(groupCorr κ f) g = ∑ u : G, κ (g⁻¹ * u) (f u)` on finite `G`. -/
@[expose, nolint defsWithUnderscore]
def groupCorr [Fintype G] (κ : G → V →ₗ[k] W) (f : G → V) : G → W :=
    fun g ↦ ∑ u : G, κ (g⁻¹ * u) (f u)

/-- Definitional characterization of `groupCorr`. -/
theorem groupCorr_def [Fintype G] (κ : G → V →ₗ[k] W) (f : G → V) (g : G) :
    groupCorr κ f g = ∑ u : G, κ (g⁻¹ * u) (f u) := rfl

/-- Group cross-correlation with a bi-equivariant kernel preserves Mackey fields. -/
theorem groupCorr_isMackeyField [Fintype G] (H : Subgroup G)
    (ρ_in : Representation k H V) (ρ_out : Representation k H W)
    {κ : G → V →ₗ[k] W} (hκ : IsBiEquivariantKernel H ρ_in ρ_out κ)
    {f : G → V} (hf : IsMackeyField H ρ_in f) : IsMackeyField H ρ_out (groupCorr κ f) := by
  intro g h
  rw [groupCorr_def, groupCorr_def, ← Fintype.sum_bijective (· * (h : G))
    (Group.mulRight_bijective (h : G)) _ _ (fun _ ↦ rfl), map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show (g * (h : G))⁻¹ * (v * (h : G)) = ((h⁻¹ : H) : G) * (g⁻¹ * v) * (h : G) by
    simp [mul_inv_rev, mul_assoc], hκ (g⁻¹ * v) h h⁻¹ (f (v * (h : G))), hf v h,
    Representation.self_inv_apply]

/-- Group cross-correlation commutes with left translations on `G`. -/
theorem groupCorr_leftTranslate [Fintype G] (κ : G → V →ₗ[k] W) (g₀ : G) (f : G → V) :
    groupCorr κ (leftTranslateField g₀ f) = leftTranslateField g₀ (groupCorr κ f) := by
  ext g; simp only [groupCorr_def, leftTranslateField]
  exact (Fintype.sum_bijective (g₀ * ·) (Group.mulLeft_bijective g₀) _ _ fun w ↦ by
    simp [mul_inv_rev, mul_assoc]).symm

/-- Group cross-correlation with a bi-equivariant kernel between Mackey submodules. -/
@[expose, nolint defsWithUnderscore]
def groupCorrMackey [Fintype G] (H : Subgroup G)
    (ρ_in : Representation k H V) (ρ_out : Representation k H W)
    (κ : G → V →ₗ[k] W) (hκ : IsBiEquivariantKernel H ρ_in ρ_out κ) :
    MackeySubmodule H ρ_in →ₗ[k] MackeySubmodule H ρ_out where
  toFun f := ⟨groupCorr κ f.1, groupCorr_isMackeyField H ρ_in ρ_out hκ f.2⟩
  map_add' _ _ := by ext g; simp [groupCorr_def, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext g; simp [groupCorr_def, map_smul, Finset.smul_sum]

@[simp] theorem groupCorrMackey_apply [Fintype G] (H : Subgroup G)
    (ρ_in : Representation k H V) (ρ_out : Representation k H W)
    (κ : G → V →ₗ[k] W) (hκ : IsBiEquivariantKernel H ρ_in ρ_out κ)
    (f : MackeySubmodule H ρ_in) (g : G) :
    (groupCorrMackey H ρ_in ρ_out κ hκ f).1 g = groupCorr κ f.1 g := rfl

private noncomputable def mackeyAtom (H : Subgroup G) (ρ : Representation k H V)
    (z : G) (v : V) (x : G) : V := by
  classical
  exact if hx : z⁻¹ * x ∈ H then ρ ⟨(z⁻¹ * x)⁻¹, H.inv_mem hx⟩ v else 0

private theorem mackeyAtom_isMackeyField (H : Subgroup G) (ρ : Representation k H V)
    (z : G) (v : V) : IsMackeyField H ρ (mackeyAtom H ρ z v) := by
  classical
  intro x h
  have hmem : z⁻¹ * (x * (h : G)) ∈ H ↔ z⁻¹ * x ∈ H :=
    by rw [← mul_assoc]; exact H.mul_mem_cancel_right h.2
  by_cases hx : z⁻¹ * x ∈ H
  · have hx' : z⁻¹ * (x * (h : G)) ∈ H := hmem.mpr hx
    simp only [mackeyAtom, hx, hx', ↓reduceDIte]
    rw [show (⟨(z⁻¹ * (x * (h : G)))⁻¹, H.inv_mem hx'⟩ : H) =
      h⁻¹ * ⟨(z⁻¹ * x)⁻¹, H.inv_mem hx⟩ by ext; simp [mul_inv_rev, mul_assoc], map_mul]; rfl
  · simp only [mackeyAtom, hx, show z⁻¹ * (x * (h : G)) ∉ H from fun h' ↦ hx (hmem.mp h'),
      ↓reduceDIte, map_zero]

private noncomputable def mackeyAtomLinear (H : Subgroup G) (ρ : Representation k H V)
    (z : G) : V →ₗ[k] MackeySubmodule H ρ where
  toFun v := ⟨mackeyAtom H ρ z v, mackeyAtom_isMackeyField H ρ z v⟩
  map_add' _ _ := by
    classical
    ext x; simp only [mackeyAtom, Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' _ _ := by
    classical
    ext x; simp only [mackeyAtom, SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

private theorem leftTranslateMackey_mackeyAtomLinear (H : Subgroup G) (ρ : Representation k H V)
    (g₀ z : G) (v : V) :
    leftTranslateMackey H ρ g₀ (mackeyAtomLinear H ρ z v) = mackeyAtomLinear H ρ (g₀ * z) v := by
  classical
  ext x; simp only [leftTranslateMackey_apply, leftTranslateField, mackeyAtomLinear,
    LinearMap.coe_mk, AddHom.coe_mk, mackeyAtom,
    show (g₀ * z)⁻¹ * x = z⁻¹ * (g₀⁻¹ * x) by simp [mul_inv_rev, mul_assoc]]

private theorem mackeyAtomLinear_mul_subgroup (H : Subgroup G) (ρ : Representation k H V)
    (z : G) (h : H) (v : V) :
    mackeyAtomLinear H ρ (z * (h : G)) v = mackeyAtomLinear H ρ z (ρ h v) := by
  classical
  ext x
  have hmem : (z * (h : G))⁻¹ * x ∈ H ↔ z⁻¹ * x ∈ H :=
    by rw [mul_inv_rev, mul_assoc]; exact H.mul_mem_cancel_left (H.inv_mem h.2)
  by_cases hx : z⁻¹ * x ∈ H
  · have hx' : (z * (h : G))⁻¹ * x ∈ H := hmem.mpr hx
    simp only [mackeyAtomLinear, LinearMap.coe_mk, AddHom.coe_mk, mackeyAtom, hx, hx', ↓reduceDIte]
    rw [show (⟨((z * (h : G))⁻¹ * x)⁻¹, H.inv_mem hx'⟩ : H) =
      ⟨(z⁻¹ * x)⁻¹, H.inv_mem hx⟩ * h by ext; simp [mul_inv_rev, mul_assoc], map_mul]; rfl
  · simp only [mackeyAtomLinear, LinearMap.coe_mk, AddHom.coe_mk, mackeyAtom, hx,
      show (z * (h : G))⁻¹ * x ∉ H from fun h' ↦ hx (hmem.mp h'), ↓reduceDIte]

private theorem sum_mackeyAtomLinear [Fintype G] (H : Subgroup G) [Fintype H]
    (ρ : Representation k H V) (f : MackeySubmodule H ρ) :
    ∑ u : G, mackeyAtomLinear H ρ u (f.1 u) = (Fintype.card H : k) • f := by
  classical
  ext x; rw [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply]
  have hterm : ∀ u : G,
      (mackeyAtomLinear H ρ u (f.1 u)).1 x = if u⁻¹ * x ∈ H then f.1 x else 0 := fun u ↦ by
    simp only [mackeyAtomLinear, LinearMap.coe_mk, AddHom.coe_mk, mackeyAtom]
    split_ifs with hx
    · conv_rhs => rw [show x = u * (⟨u⁻¹ * x, hx⟩ : H) by simp, f.2 u ⟨u⁻¹ * x, hx⟩]
      rfl
    · rfl
  simp_rw [hterm, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter fun u : G ↦ u⁻¹ * x ∈ H).card = Fintype.card H := by
    symm; refine Finset.card_bij (fun h _ ↦ x * (h : G))
      (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext (mul_left_cancel heq)) (fun u hu ↦
        ⟨⟨(u⁻¹ * x)⁻¹, H.inv_mem (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _,
          by simp [mul_inv_rev]⟩)
  rw [Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul]

end Mackey

section MackeyRep

/-- **Section 2.1 Representation Theorem (`sec:works`)**: every `k`-linear map
`Φ : MackeySubmodule H ρ_in →ₗ[k] MackeySubmodule H ρ_out` commuting with `leftTranslateMackey`
is represented by `groupCorr κ` for a bi-equivariant kernel `κ`
(`[NeZero (Fintype.card H : k)]`). -/
theorem exists_isBiEquivariantKernel_groupCorr {k G V W : Type*} [Field k] [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [NeZero (Fintype.card H : k)] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ_in : Representation k H V) (ρ_out : Representation k H W)
    (Φ : MackeySubmodule H ρ_in →ₗ[k] MackeySubmodule H ρ_out)
    (hΦ : ∀ (g₀ : G) (f : MackeySubmodule H ρ_in),
      Φ (leftTranslateMackey H ρ_in g₀ f) = leftTranslateMackey H ρ_out g₀ (Φ f)) :
    ∃ κ : G → V →ₗ[k] W, IsBiEquivariantKernel H ρ_in ρ_out κ ∧
      ∀ f : MackeySubmodule H ρ_in, (Φ f).1 = groupCorr κ f.1 := by
  classical
  let evalOne : MackeySubmodule H ρ_out →ₗ[k] W :=
    { toFun := fun s ↦ s.1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun z ↦ (Fintype.card H : k)⁻¹ • (evalOne.comp (Φ.comp (mackeyAtomLinear H ρ_in z))),
    fun g h₁ h₂ v ↦ ?_, fun f ↦ ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, evalOne, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show mackeyAtomLinear H ρ_in ((h₂ : G) * g * (h₁ : G)) v = leftTranslateMackey H ρ_in
      (h₂ : G) (mackeyAtomLinear H ρ_in g (ρ_in h₁ v)) by
      rw [mackeyAtomLinear_mul_subgroup, leftTranslateMackey_mackeyAtomLinear], hΦ]
    have hF := (Φ (mackeyAtomLinear H ρ_in g (ρ_in h₁ v))).2 1 h₂⁻¹
    simp only [inv_inv, one_mul, Subgroup.coe_inv] at hF
    simp only [leftTranslateMackey_apply, leftTranslateField, mul_one]
    rw [hF, map_smul]
  · ext g
    have hsum : (Fintype.card H : k) • (Φ f).1 g =
        ∑ u : G, (Φ (mackeyAtomLinear H ρ_in (g⁻¹ * u) (f.1 u))).1 1 := by
      have h1 := congrArg (fun s : MackeySubmodule H ρ_out ↦ s.1 g) (by
        rw [← map_smul, ← sum_mackeyAtomLinear H ρ_in f, map_sum] :
        (Fintype.card H : k) • Φ f = ∑ u : G, Φ (mackeyAtomLinear H ρ_in u (f.1 u)))
      simp only [SetLike.val_smul, Pi.smul_apply, Submodule.coe_sum, Finset.sum_apply] at h1
      refine h1.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
      rw [show mackeyAtomLinear H ρ_in u (f.1 u) = leftTranslateMackey H ρ_in g
        (mackeyAtomLinear H ρ_in (g⁻¹ * u) (f.1 u)) by
        rw [leftTranslateMackey_mackeyAtomLinear, mul_inv_cancel_left], hΦ g _]
      simp [leftTranslateMackey_apply, leftTranslateField]
    rw [← inv_smul_smul₀ (NeZero.ne (Fintype.card H : k)) ((Φ f).1 g), hsum, Finset.smul_sum]
    simp [groupCorr_def, evalOne]

end MackeyRep

section Mackey

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Group convolution `(groupConv κ f) g = ∑ u : G, κ (u⁻¹ * g) (f u)` on finite `G`. -/
@[expose, nolint defsWithUnderscore]
def groupConv [Fintype G] (κ : G → V →ₗ[k] W) (f : G → V) : G → W :=
    fun g ↦ ∑ u : G, κ (u⁻¹ * g) (f u)

/-- Definitional characterization of `groupConv`. -/
theorem groupConv_def [Fintype G] (κ : G → V →ₗ[k] W) (f : G → V) (g : G) :
    groupConv κ f g = ∑ u : G, κ (u⁻¹ * g) (f u) := rfl

/-- Group convolution with a bi-equivariant kernel preserves Mackey fields. -/
theorem groupConv_isMackeyField [Fintype G] (H : Subgroup G)
    (ρ_in : Representation k H V) (ρ_out : Representation k H W)
    {κ : G → V →ₗ[k] W} (hκ : IsBiEquivariantKernel H ρ_in ρ_out κ)
    {f : G → V} (hf : IsMackeyField H ρ_in f) : IsMackeyField H ρ_out (groupConv κ f) := by
  intro g h
  rw [groupConv_def, groupConv_def, ← Fintype.sum_bijective (· * (h : G))
    (Group.mulRight_bijective (h : G)) _ _ (fun _ ↦ rfl), map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show (v * (h : G))⁻¹ * (g * (h : G)) = ((h⁻¹ : H) : G) * (v⁻¹ * g) * (h : G) by
    simp [mul_inv_rev, mul_assoc], hκ (v⁻¹ * g) h h⁻¹ (f (v * (h : G))), hf v h,
    Representation.self_inv_apply]

/-- Group convolution commutes with left translations on `G`. -/
theorem groupConv_leftTranslate [Fintype G] (κ : G → V →ₗ[k] W) (g₀ : G) (f : G → V) :
    groupConv κ (leftTranslateField g₀ f) = leftTranslateField g₀ (groupConv κ f) := by
  ext g; simp only [groupConv_def, leftTranslateField]
  exact (Fintype.sum_bijective (g₀ * ·) (Group.mulLeft_bijective g₀) _ _ fun w ↦ by
    simp [mul_inv_rev, mul_assoc]).symm

private def zmod3RotMat : ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => 1 | 1 => !![0, -1; 1, -1] | _ => !![-1, 1; -1, 0]

private theorem zmod3RotMat_add (a b : ZMod 3) :
    zmod3RotMat (a + b).val = zmod3RotMat a.val * zmod3RotMat b.val := by
  have ha : a.val < 3 := ZMod.val_lt a; have hb : b.val < 3 := ZMod.val_lt b
  rw [ZMod.val_add]; interval_cases h1 : a.val <;> interval_cases h2 : b.val <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [zmod3RotMat, Matrix.mul_apply]

private theorem sum_zmod3_mult {M : Type*} [AddCommMonoid M] (g : Multiplicative (ZMod 3) → M) :
    ∑ x : Multiplicative (ZMod 3), g x =
      g (Multiplicative.ofAdd 0) + (g (Multiplicative.ofAdd 1) + g (Multiplicative.ofAdd 2)) := by
  rw [Fintype.sum_equiv Multiplicative.toAdd g (fun a ↦ g (Multiplicative.ofAdd a)) fun _ ↦ rfl]
  change ∑ x : Fin 3, g (Multiplicative.ofAdd x) = _; rw [Fin.sum_univ_three, add_assoc]; rfl

private def zmod3RotRep :
    Representation ℚ (⊤ : Subgroup (Multiplicative (ZMod 3))) (Fin 2 → ℚ) where
  toFun h := Matrix.mulVecLin (zmod3RotMat h.1.toAdd.val)
  map_one' := by ext v i; simp [zmod3RotMat]
  map_mul' _ _ := by ext v; simp [zmod3RotMat_add]

private def zmod3RotField : Multiplicative (ZMod 3) → (Fin 2 → ℚ) :=
  fun g ↦ Matrix.mulVec (zmod3RotMat (-g.toAdd).val) ![1, 0]

private theorem zmod3RotField_isMackeyField :
    IsMackeyField (⊤ : Subgroup (Multiplicative (ZMod 3))) zmod3RotRep zmod3RotField := by
  intro g h; ext i
  change Matrix.mulVec (zmod3RotMat (-(g.toAdd + h.1.toAdd)).val) ![1, 0] i =
    Matrix.mulVec (zmod3RotMat (-h.1.toAdd).val)
      (Matrix.mulVec (zmod3RotMat (-g.toAdd).val) ![1, 0]) i
  rw [neg_add, add_comm, zmod3RotMat_add, Matrix.mulVec_mulVec]

/-- Counterexample to the literal bi-equivariance condition
`κ (h₂ * g * h₁) v = ρ_out h₂ (κ g (ρ_in h₁⁻¹ v))` of Section 2.1 (`arXiv:2510.23288v1`,
`arXiv_version.tex`, line 252) on $G = H = \mathbb{Z}/3\mathbb{Z}$. -/
theorem section2_1_literal_biEquivariant_not_mackey :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G)
      (ρ_in ρ_out : Representation ℚ H (Fin 2 → ℚ))
      (κ : G → (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (f : G → (Fin 2 → ℚ)),
      (∀ (g : G) (h₁ h₂ : H) (v : Fin 2 → ℚ),
        κ ((h₂ : G) * g * (h₁ : G)) v = ρ_out h₂ (κ g (ρ_in h₁⁻¹ v))) ∧
      IsMackeyField H ρ_in f ∧ ¬ IsMackeyField H ρ_out (groupConv κ f) := by
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, ⊤, zmod3RotRep,
    { toFun := fun h ↦ Matrix.mulVecLin (zmod3RotMat (-h.1.toAdd).val)
      map_one' := by ext v i; simp [zmod3RotMat]
      map_mul' := fun _ _ ↦ by ext v; simp [add_comm, zmod3RotMat_add] },
    fun g ↦ Matrix.mulVecLin (zmod3RotMat (-g.toAdd).val), zmod3RotField,
    fun g h₁ h₂ v ↦ ?_, zmod3RotField_isMackeyField, fun hm ↦ ?_⟩
  · ext i
    change Matrix.mulVec (zmod3RotMat (-(h₂.1.toAdd + g.toAdd + h₁.1.toAdd)).val) v i =
      Matrix.mulVec (zmod3RotMat (-h₂.1.toAdd).val) (Matrix.mulVec (zmod3RotMat (-g.toAdd).val)
        (Matrix.mulVec (zmod3RotMat (-h₁.1.toAdd).val) v)) i
    rw [show -(h₂.1.toAdd + g.toAdd + h₁.1.toAdd) = -h₂.1.toAdd + (-g.toAdd + -h₁.1.toAdd) by ring,
      zmod3RotMat_add, zmod3RotMat_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  · have h01 := congrFun (hm (Multiplicative.ofAdd (0 : ZMod 3))
      ⟨Multiplicative.ofAdd (1 : ZMod 3), Subgroup.mem_top _⟩) (0 : Fin 2)
    simp only [groupConv_def, sum_zmod3_mult, Finset.sum_apply, zmod3RotField] at h01
    norm_num [zmod3RotMat, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl, show (-2 : ZMod 3).val = 1 from rfl,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h01

/-- On $G = H = \mathbb{Z}/3\mathbb{Z}$, a nonzero Mackey field `f : MackeySubmodule H ρ` satisfies
`groupCorr κ f.1 = 0` (hence `groupCorr κ f.1 ≠ f.1`) for every kernel `κ` obeying the literal
inverse-on-$h_1$ formula of Section 2.1 (`arXiv:2510.23288v1`, `arXiv_version.tex`, line 252). -/
theorem section2_1_literal_biEquivariant_groupCorr_eq_zero :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G)
      (ρ : Representation ℚ H (Fin 2 → ℚ)) (f : MackeySubmodule H ρ), f.1 ≠ 0 ∧
      ∀ (κ : G → (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)),
        (∀ (g : G) (h₁ h₂ : H) (v : Fin 2 → ℚ),
          κ ((h₂ : G) * g * (h₁ : G)) v = ρ h₂ (κ g (ρ h₁⁻¹ v))) →
        groupCorr κ f.1 = 0 ∧ groupCorr κ f.1 ≠ f.1 := by
  let f : MackeySubmodule (⊤ : Subgroup (Multiplicative (ZMod 3))) zmod3RotRep :=
    ⟨zmod3RotField, zmod3RotField_isMackeyField⟩
  have hf_ne : f.1 ≠ 0 := fun hf0 ↦ by
    have h0 := congrFun (congrFun hf0 (Multiplicative.ofAdd (0 : ZMod 3))) 0
    simp [f, zmod3RotField, zmod3RotMat] at h0
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, ⊤, zmod3RotRep, f, hf_ne,
    fun κ hκ ↦ ?_⟩
  have hzero : groupCorr κ f.1 = 0 := by
    ext g i; rw [groupCorr_def, Pi.zero_apply]
    have hterm : ∀ u : Multiplicative (ZMod 3), κ (g⁻¹ * u) (f.1 u) =
        κ 1 (Matrix.mulVec (zmod3RotMat (g.toAdd + u.toAdd).val) ![1, 0]) := fun u ↦ by
      let h₁ : (⊤ : Subgroup (Multiplicative (ZMod 3))) := ⟨g⁻¹ * u, Subgroup.mem_top _⟩
      have h1 := hκ 1 h₁ 1 (f.1 u)
      rw [show ((1 : (⊤ : Subgroup (Multiplicative (ZMod 3)))) : Multiplicative (ZMod 3)) * 1 *
        (h₁ : Multiplicative (ZMod 3)) = g⁻¹ * u by simp [h₁], map_one, one_apply_eq_self] at h1
      rw [h1]; congr 1; ext j
      simp only [zmod3RotRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVecLin_apply, f,
        zmod3RotField]
      rw [Matrix.mulVec_mulVec, ← zmod3RotMat_add, show (h₁⁻¹).1.toAdd + (-u.toAdd) =
        g.toAdd + u.toAdd by
        simp only [Subgroup.coe_inv, toAdd_inv, toAdd_mul, h₁]
        have h3 : (3 : ZMod 3) = 0 := rfl; linear_combination -u.toAdd * h3]
    simp_rw [hterm, ← map_sum]
    rw [(Fintype.sum_equiv (Multiplicative.toAdd.trans (Equiv.addLeft g.toAdd))
      (fun u : Multiplicative (ZMod 3) ↦
        Matrix.mulVec (zmod3RotMat (g.toAdd + u.toAdd).val) ![1, 0])
      (fun b : ZMod 3 ↦ Matrix.mulVec (zmod3RotMat b.val) ![1, 0]) fun _ ↦ rfl).trans
      (by change ∑ b : Fin 3, Matrix.mulVec (zmod3RotMat b.val) ![1, 0] = 0
          rw [Fin.sum_univ_three]
          ext j; fin_cases j <;> simp [zmod3RotMat, Matrix.vecHead, Matrix.vecTail]),
      map_zero, Pi.zero_apply]
  exact ⟨hzero, fun heq ↦ hf_ne (hzero ▸ heq.symm)⟩

private def perm3Cycle : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private def perm3Subgroup : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = perm3Cycle ∨ x = perm3Cycle * perm3Cycle}
  one_mem' := Or.inl rfl
  mul_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ perm3Subgroup) :=
  fun x ↦ inferInstanceAs (Decidable (x = 1 ∨ x = perm3Cycle ∨ x = perm3Cycle * perm3Cycle))

private def perm3Rep : Representation ℚ perm3Subgroup (Fin 3 → ℚ) where
  toFun h :=
    { toFun := fun v i ↦ v (h.1⁻¹ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; simp
  map_mul' _ _ := by ext v i; simp [mul_inv_rev]

private noncomputable def perm3Kernel :
    Equiv.Perm (Fin 3) → (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  fun g ↦ if hg : g ∈ perm3Subgroup then perm3Rep ⟨g, hg⟩ else 0

/-- Unconditional non-vacuity witness for `IsMackeyField`, `IsBiEquivariantKernel`, `groupCorr`,
and `groupConv` on the non-abelian group `Equiv.Perm (Fin 3)` with proper alternating-order-3
subgroup `H` and non-involution permutation representation `ρ`. -/
theorem mackey_witness_nontrivial :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G) (_ : Fintype H)
      (ρ : Representation ℚ H (Fin 3 → ℚ))
      (κ : G → (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (f : MackeySubmodule H ρ),
      (∃ g₁ g₂ : G, g₁ * g₂ ≠ g₂ * g₁) ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (∃ h : H, ρ h ≠ ρ h⁻¹) ∧ κ ≠ 0 ∧ f.1 ≠ 0 ∧
      IsBiEquivariantKernel H ρ ρ κ ∧
      IsMackeyField H ρ (groupCorr κ f.1) ∧ groupCorr κ f.1 ≠ 0 ∧
      IsMackeyField H ρ (groupConv κ f.1) ∧ groupConv κ f.1 ≠ 0 := by
  let v₀ : Fin 3 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let f : MackeySubmodule perm3Subgroup perm3Rep := mackeyAtomLinear perm3Subgroup perm3Rep 1 v₀
  have hnoncomm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have hH_ne_bot : perm3Subgroup ≠ ⊥ := fun h ↦ by
    have : perm3Cycle ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) := h ▸ Or.inr (Or.inl rfl)
    exact (by decide : perm3Cycle ≠ 1) this
  have hH_ne_top : perm3Subgroup ≠ ⊤ := fun h ↦ by
    have : Equiv.swap (0 : Fin 3) 1 ∈ perm3Subgroup := h ▸ Subgroup.mem_top _
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ∉ perm3Subgroup) this
  have hρ_noninv : perm3Rep ⟨perm3Cycle, Or.inr (Or.inl rfl)⟩ ≠
      perm3Rep ⟨perm3Cycle, Or.inr (Or.inl rfl)⟩⁻¹ := fun h ↦ by
    have h1 := congrFun (DFunLike.congr_fun h v₀) 1
    simp only [perm3Rep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      perm3Cycle, v₀] at h1
    exact absurd h1 (by decide)
  have hκ_ne : perm3Kernel ≠ 0 := fun h ↦ by
    have h0 : perm3Kernel 1 v₀ 0 = 0 := congrFun (DFunLike.congr_fun (congrFun h 1) v₀) 0
    have h1 : perm3Kernel 1 v₀ 0 = 1 := by
      simp only [perm3Kernel, perm3Subgroup.one_mem, ↓reduceDIte, perm3Rep, MonoidHom.coe_mk,
        OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, v₀]
      rfl
    linarith
  have hf_ne : f.1 ≠ 0 := fun h ↦ by
    have h0 : f.1 1 0 = 0 := congrFun (congrFun h 1) 0
    have h1 : f.1 1 0 = 1 := by
      change mackeyAtom perm3Subgroup perm3Rep 1 v₀ 1 0 = 1
      simp only [mackeyAtom, inv_one, one_mul, perm3Subgroup.one_mem, ↓reduceDIte, perm3Rep,
        MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, v₀]
      rfl
    linarith
  have hκ_bieq : IsBiEquivariantKernel perm3Subgroup perm3Rep perm3Rep perm3Kernel := by
    intro g h₁ h₂ v
    by_cases hg : g ∈ perm3Subgroup
    · have hmem : (h₂ : Equiv.Perm (Fin 3)) * g * h₁ ∈ perm3Subgroup :=
        perm3Subgroup.mul_mem (perm3Subgroup.mul_mem h₂.2 hg) h₁.2
      simp only [perm3Kernel, hg, hmem, ↓reduceDIte]
      rw [show (⟨(h₂ : Equiv.Perm (Fin 3)) * g * h₁, hmem⟩ : perm3Subgroup) =
        h₂ * ⟨g, hg⟩ * h₁ from rfl, map_mul, map_mul]
      rfl
    · have hmem : (h₂ : Equiv.Perm (Fin 3)) * g * h₁ ∉ perm3Subgroup := fun h' ↦ hg (by
        have := perm3Subgroup.mul_mem (perm3Subgroup.mul_mem (perm3Subgroup.inv_mem h₂.2) h')
          (perm3Subgroup.inv_mem h₁.2)
        simpa [mul_assoc] using this)
      simp only [perm3Kernel, hg, hmem, ↓reduceDIte, LinearMap.zero_apply, map_zero]
  have hcorr_ne : groupCorr perm3Kernel f.1 ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 1) 0
    simp only [groupCorr_def, inv_one, one_mul, Finset.sum_apply, Pi.zero_apply] at h0
    have hterm : ∀ u : Equiv.Perm (Fin 3),
        perm3Kernel u (f.1 u) 0 = if u ∈ perm3Subgroup then (1 : ℚ) else 0 := fun u ↦ by
      by_cases hu : u ∈ perm3Subgroup
      · have huinv : u⁻¹ ∈ perm3Subgroup := perm3Subgroup.inv_mem hu
        have hfu : f.1 u = perm3Rep ⟨u⁻¹, huinv⟩ v₀ := by
          simp [f, mackeyAtomLinear, mackeyAtom, hu]
        rw [hfu]
        simp only [perm3Kernel, hu, ↓reduceDIte, perm3Rep, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, v₀]
        change (if (u⁻¹⁻¹ * u⁻¹) 0 = 0 then (1 : ℚ) else 0) = 1
        simp
      · simp [perm3Kernel, hu]
    simp_rw [hterm] at h0
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.univ.filter (· ∈ perm3Subgroup)).card = 3 by decide] at h0
    norm_num at h0
  have hconv_ne : groupConv perm3Kernel f.1 ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 1) 0
    simp only [groupConv_def, mul_one, Finset.sum_apply, Pi.zero_apply] at h0
    have hterm : ∀ u : Equiv.Perm (Fin 3),
        perm3Kernel u⁻¹ (f.1 u) 0 =
          if u ∈ perm3Subgroup then v₀ ((u * u) 0) else 0 := fun u ↦ by
      by_cases hu : u ∈ perm3Subgroup
      · have huinv : u⁻¹ ∈ perm3Subgroup := perm3Subgroup.inv_mem hu
        have hfu : f.1 u = perm3Rep ⟨u⁻¹, huinv⟩ v₀ := by
          simp [f, mackeyAtomLinear, mackeyAtom, hu]
        rw [hfu]
        simp only [perm3Kernel, huinv, ↓reduceDIte, hu, ↓reduceIte, perm3Rep, MonoidHom.coe_mk,
          OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        change v₀ ((u⁻¹⁻¹ * u⁻¹⁻¹) 0) = v₀ ((u * u) 0)
        simp
      · have huinv : u⁻¹ ∉ perm3Subgroup := fun h' ↦ hu (by simpa using perm3Subgroup.inv_mem h')
        simp [perm3Kernel, huinv, hu]
    simp_rw [hterm] at h0
    have hfilter : Finset.univ.filter (· ∈ perm3Subgroup) =
        {1, perm3Cycle, perm3Cycle * perm3Cycle} := by
      ext u; simp [perm3Subgroup]
    rw [← Finset.sum_filter, hfilter, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h0
    have he1 : ((1 : Equiv.Perm (Fin 3)) * 1) 0 = 0 := rfl
    have he2 : (perm3Cycle * perm3Cycle) 0 = 2 := by decide
    have he3 : (perm3Cycle * perm3Cycle * (perm3Cycle * perm3Cycle)) 0 = 1 := by decide
    rw [he1, he2, he3] at h0
    norm_num [v₀] at h0
  exact ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, perm3Subgroup, inferInstance,
    perm3Rep, perm3Kernel, f, ⟨_, _, hnoncomm⟩, hH_ne_bot, hH_ne_top, ⟨_, hρ_noninv⟩,
    hκ_ne, hf_ne, hκ_bieq, groupCorr_isMackeyField _ _ _ hκ_bieq f.2, hcorr_ne,
    groupConv_isMackeyField _ _ _ hκ_bieq f.2, hconv_ne⟩

end Mackey

/-! ### Architectural Specializations (`rem:reduction`) -/

section Reductions

/-- **$G$-CNN specialization on $G/H$ (`rem:reduction`)**: edge potential valued in `H ≤ G`. -/
@[nolint defsWithUnderscore]
abbrev SubgroupPotential {V : Type u} (X : SimpleGraph V) {G : Type x} [Group G] (H : Subgroup G) :
    Type _ :=
  X.EdgePotential H

section GeneralGraph

variable {V : Type u} {X : SimpleGraph V} [X.LocallyFinite] {k : Type y} [Field k]
  {G : Type x} [Group G] {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
  {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]

/-- **Grid / Classical CNN specialization (`rem:reduction`)**: for trivial representations,
`torsorConvLayer` reduces to weight-normalized neighbor averaging followed by shared `K`. -/
theorem torsorConvLayer_trivialRep (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (w : EdgeWeight X k) (f_in : V → F_in) (v : V) :
    torsorConvLayer (Representation.trivial k G F_in) ψ K w f_in v =
      @ite _ (vertexWeightSum X w v = 0) (Classical.propDecidable _) (K (f_in v))
        ((vertexWeightSum X w v)⁻¹ • ∑ u ∈ (X.neighborFinset v).attach,
          w (neighborDart X v u) • K (f_in u.1)) := by
  classical
  simp [torsorConvLayer_apply, torsorConvApply_def]

private theorem neighborFinset_iso_sum {V : Type u} {X : SimpleGraph V} [X.LocallyFinite]
    {β : Type*} [AddCommMonoid β] (φ : X ≃g X) (v : V)
    (F₁ : X.neighborFinset (φ v) → β) (F₂ : X.neighborFinset v → β)
    (hF : ∀ (u : X.neighborFinset v) (hu' : φ u.1 ∈ X.neighborFinset (φ v)),
      F₁ ⟨φ u.1, hu'⟩ = F₂ u) :
    (∑ u ∈ (X.neighborFinset (φ v)).attach, F₁ u) =
      ∑ u ∈ (X.neighborFinset v).attach, F₂ u :=
  (Finset.sum_bij (fun u _ ↦ ⟨φ u.1, (X.mem_neighborFinset _ _).mpr
      ((φ.map_adj_iff).mpr ((X.mem_neighborFinset _ _).mp u.2))⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h)))
    (fun u _ ↦ ⟨⟨φ.symm u.1, (X.mem_neighborFinset _ _).mpr
      (by simpa using (φ.symm.map_adj_iff).mpr ((X.mem_neighborFinset _ _).mp u.2))⟩,
      Finset.mem_attach _ _, Subtype.ext (φ.apply_symm_apply u.1)⟩)
    (fun u _ ↦ (hF u _).symm)).symm

/-- For trivial representations, `torsorConvLayer` is equivariant with respect to every graph
automorphism `φ : X ≃g X` preserving edge weights. -/
theorem torsorConvLayer_trivialRep_iso_equivariant (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (w : EdgeWeight X k) (φ : X ≃g X)
    (hw : ∀ {u v : V} (h : X.Adj u v), w ⟨(φ u, φ v), (φ.map_adj_iff).mpr h⟩ = w ⟨(u, v), h⟩)
    (f_in : V → F_in) (v : V) :
    torsorConvLayer (Representation.trivial k G F_in) ψ K w (fun u ↦ f_in (φ.symm u)) (φ v) =
      torsorConvLayer (Representation.trivial k G F_in) ψ K w f_in v := by
  classical
  rw [torsorConvLayer_trivialRep, torsorConvLayer_trivialRep]
  have hsumW : vertexWeightSum X w (φ v) = vertexWeightSum X w v := by
    rw [vertexWeightSum_def, vertexWeightSum_def]
    exact neighborFinset_iso_sum φ v _ _ fun u _ ↦ hw ((neighborDart X v u).adj)
  have hsumF : (∑ u ∈ (X.neighborFinset (φ v)).attach,
        w (neighborDart X (φ v) u) • K (f_in (φ.symm u.1))) =
      ∑ u ∈ (X.neighborFinset v).attach, w (neighborDart X v u) • K (f_in u.1) :=
    neighborFinset_iso_sum φ v _ _ fun u hu' ↦ by
      have hd : w (neighborDart X (φ v) ⟨φ u.1, hu'⟩) = w (neighborDart X v u) :=
        hw ((neighborDart X v u).adj)
      rw [hd, φ.symm_apply_apply]
  rw [hsumW, hsumF]; split_ifs <;> simp

/-- On a locally finite graph discretizing $G/H$ with stabilizer subgroup `H ≤ G`, an `H`-valued
edge potential `ψ`, and an `H`-intertwiner `K`, `torsorConvLayer` is `H`-gauge-equivariant. -/
theorem torsorConvLayer_subgroup_gaugeEquivariant (H : Subgroup G)
    (ρ_in : Representation k H F_in) (ρ_out : Representation k H F_out)
    (ψ : SubgroupPotential X H) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k)
    (γ : V → H) (f_in : V → F_in) :
    torsorConvLayer ρ_in (ψ.gaugeTransform γ) K w (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (torsorConvLayer ρ_in ψ K w f_in) :=
  torsorConvLayer_gaugeEquivariant ρ_in ρ_out ψ K hK w γ f_in

end GeneralGraph

section Grid
open Combinatorics.Grid

/-- **2D Grid CNN specialization (`rem:reduction`)**: on `Combinatorics.Grid.gridGraphZ2` with unit
edge weights and trivial representations, `torsorConvLayer` evaluates to the 4-neighbor average. -/
theorem torsorConvLayer_gridGraphZ2 {k : Type y} [Field k] [NeZero (4 : k)]
    {G : Type x} [Group G] {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
    {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]
    (ψ : gridGraphZ2.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (f_in : (ℤ × ℤ) → F_in) (x y : ℤ) :
    (torsorConvLayer (Representation.trivial k G F_in) ψ K
        (EdgeWeight.unit gridGraphZ2 k) f_in) (x, y) =
      (4 : k)⁻¹ • (K (f_in (x + 1, y)) + K (f_in (x - 1, y)) +
        K (f_in (x, y + 1)) + K (f_in (x, y - 1))) := by
  classical
  rw [torsorConvLayer_trivialRep]
  have hwsum : vertexWeightSum gridGraphZ2 (EdgeWeight.unit gridGraphZ2 k) (x, y) = 4 := by
    simp [vertexWeightSum_def]
  rw [hwsum]; split_ifs with h4
  · exact absurd h4 (NeZero.ne (4 : k))
  · congr 1
    have hsum : (∑ u ∈ (gridGraphZ2.neighborFinset (x, y)).attach,
        EdgeWeight.unit gridGraphZ2 k (neighborDart gridGraphZ2 (x, y) u) • K (f_in u.1)) =
        ∑ u ∈ gridNeighbors (x, y), K (f_in u) := by
      simp only [EdgeWeight.unit_apply, one_smul]
      rw [Finset.sum_attach (gridGraphZ2.neighborFinset (x, y)) (fun u ↦ K (f_in u)),
        gridGraphZ2_neighborFinset]
    rw [hsum, gridNeighbors_def]; dsimp only
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [add_assoc]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

section GridIso

variable {k : Type y} [Field k] {G : Type x} [Group G]
  {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
  {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]

/-- Translation equivariance of the 2D grid Torsor Convolution Layer under
`Combinatorics.Grid.gridTranslateIso t` for every `t : ℤ × ℤ`. -/
theorem torsorConvLayer_gridGraphZ2_translate_equivariant (ψ : gridGraphZ2.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (t : ℤ × ℤ) (f_in : (ℤ × ℤ) → F_in) (v : ℤ × ℤ) :
    torsorConvLayer (Representation.trivial k G F_in) ψ K (EdgeWeight.unit gridGraphZ2 k)
        (fun u ↦ f_in ((gridTranslateIso t).symm u)) (gridTranslateIso t v) =
      torsorConvLayer (Representation.trivial k G F_in) ψ K (EdgeWeight.unit gridGraphZ2 k)
        f_in v :=
  torsorConvLayer_trivialRep_iso_equivariant ψ K _ (gridTranslateIso t) (fun _ ↦ rfl) f_in v

/-- $90^\circ$-rotational isotropy of the single-intertwiner 2D grid Torsor Convolution Layer
under `Combinatorics.Grid.gridRotate90Iso`. -/
theorem torsorConvLayer_gridGraphZ2_rotate90_equivariant (ψ : gridGraphZ2.EdgePotential G)
    (K : F_in →ₗ[k] F_out) (f_in : (ℤ × ℤ) → F_in) (v : ℤ × ℤ) :
    torsorConvLayer (Representation.trivial k G F_in) ψ K (EdgeWeight.unit gridGraphZ2 k)
        (fun u ↦ f_in (gridRotate90Iso.symm u)) (gridRotate90Iso v) =
      torsorConvLayer (Representation.trivial k G F_in) ψ K (EdgeWeight.unit gridGraphZ2 k)
        f_in v :=
  torsorConvLayer_trivialRep_iso_equivariant ψ K _ gridRotate90Iso (fun _ ↦ rfl) f_in v

end GridIso

end Grid

/-- The planar rotation subgroup $\mathrm{SO}(2) \le \mathrm{SO}(3)$ fixing the third coordinate
axis, realized as the range of `Matrix.SpecialOrthogonalGroup.stabilizerEmb`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def so2SubgroupSO3 : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  (Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)).range

/-- Definitional characterization of `so2SubgroupSO3`. -/
theorem so2SubgroupSO3_def :
    so2SubgroupSO3 = (Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)).range := rfl

private theorem torsorConvLayer_fin3_witness_helper {G : Type*} [Group G]
    (ρ : Representation ℝ G (EuclideanSpace ℝ (Fin 3))) (R : Fin 3 → G) (hR0 : R 0 = 1) (g₀ : G)
    (hg0 : (ρ g₀⁻¹ (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0 ≠ 1) :
    let ψ := SimpleGraph.EdgePotential.coboundary (SimpleGraph.completeGraph (Fin 3)) R
    let K : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • LinearMap.id
    let f_in : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun v ↦ ρ (R v) (EuclideanSpace.single 0 1)
    let γ : Fin 3 → G := fun v ↦ if v = 0 then g₀ else 1
    let w := EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ
    K ≠ 0 ∧ Representation.IsIntertwiningMap ρ ρ K ∧ f_in ≠ 0 ∧
      IsFeatureSynchronized ρ ψ f_in ∧ torsorConvLayer ρ ψ K w f_in ≠ 0 ∧
      IsFeatureSynchronized ρ ψ (torsorConvLayer ρ ψ K w f_in) ∧ γ ≠ 1 ∧
      torsorConvLayer ρ (ψ.gaugeTransform γ) K w (gaugeTransformFeature ρ γ f_in) =
        gaugeTransformFeature ρ γ (torsorConvLayer ρ ψ K w f_in) ∧
      gaugeTransformFeature ρ γ (torsorConvLayer ρ ψ K w f_in) ≠
        torsorConvLayer ρ ψ K w f_in := by
  intro ψ K f_in γ w
  let w₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hw₀ : w₀.ofLp 0 = 1 := by simp [w₀]
  have hf0 : f_in 0 = w₀ := by simp [f_in, hR0, w₀]
  have hK : Representation.IsIntertwiningMap ρ ρ K := ⟨fun _ _ ↦ by simp [K, map_smul]⟩
  have hsync : IsFeatureSynchronized ρ ψ f_in :=
    isFeatureSynchronized_of_groupSynchronized ρ
      (SimpleGraph.EdgePotential.coboundary_isSyncSolution R) w₀
  have hout : (torsorConvLayer ρ ψ K w f_in 0).ofLp 0 = 2 := by
    rw [torsorConvLayer_of_isFeatureSynchronized ρ ψ K w hsync 0]; simp [K, hf0, hw₀]
  refine ⟨fun h ↦ ?_, hK, fun h ↦ ?_, hsync, fun h ↦ ?_,
    torsorConvLayer_preserves_sync ρ ρ ψ K hK w hsync, fun h ↦ hg0 ?_,
    torsorConvLayer_gaugeEquivariant ρ ρ ψ K hK w γ f_in, fun heq ↦ hg0 ?_⟩
  · have h0 := congrArg (·.ofLp 0) (DFunLike.congr_fun h w₀); simp [K, hw₀] at h0
  · have h0 := congrArg (·.ofLp 0) (congrFun h 0); simp [hf0, hw₀] at h0
  · have h0 := congrArg (·.ofLp 0) (congrFun h 0); simp only [Pi.zero_apply, PiLp.zero_apply] at h0
    linarith
  · rw [show g₀ = 1 by simpa [γ] using congrFun h 0, inv_one, map_one, one_apply_eq_self, hw₀]
  · have h0 := congrArg (·.ofLp 0) (congrFun heq 0)
    rw [gaugeTransformFeature_apply, torsorConvLayer_of_isFeatureSynchronized ρ ψ K w hsync 0] at h0
    simp only [γ, ↓reduceIte, hf0, K, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      PiLp.smul_apply, smul_eq_mul] at h0; linarith

/-- Unconditional witness instantiating `torsorConvLayer_subgroup_gaugeEquivariant` on
`completeGraph (Fin 3)` with `H = so2SubgroupSO3 ≤ SO(3)`, nontrivial `ψ`, `K`, `f_in`, `γ`. -/
theorem torsorConvLayer_subgroup_witness_nontrivial :
    ∃ (ρ : Representation ℝ so2SubgroupSO3 (EuclideanSpace ℝ (Fin 3)))
      (ψ : SubgroupPotential (SimpleGraph.completeGraph (Fin 3)) so2SubgroupSO3)
      (K : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (f_in : Fin 3 → EuclideanSpace ℝ (Fin 3)) (γ : Fin 3 → so2SubgroupSO3),
      let w := EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ
      ψ ≠ 1 ∧ K ≠ 0 ∧ Representation.IsIntertwiningMap ρ ρ K ∧ f_in ≠ 0 ∧
      IsFeatureSynchronized ρ ψ f_in ∧ torsorConvLayer ρ ψ K w f_in ≠ 0 ∧
      IsFeatureSynchronized ρ ψ (torsorConvLayer ρ ψ K w f_in) ∧ γ ≠ 1 ∧
      torsorConvLayer ρ (ψ.gaugeTransform γ) K w (gaugeTransformFeature ρ γ f_in) =
        gaugeTransformFeature ρ γ (torsorConvLayer ρ ψ K w f_in) ∧
      gaugeTransformFeature ρ γ (torsorConvLayer ρ ψ K w f_in) ≠
        torsorConvLayer ρ ψ K w f_in := by
  let emb := (Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)).codRestrict
    so2SubgroupSO3 fun g ↦ ⟨g, rfl⟩
  let ρ : Representation ℝ so2SubgroupSO3 (EuclideanSpace ℝ (Fin 3)) :=
    (soOrthogonalRep 3).comp so2SubgroupSO3.subtype
  have hcoord0 (θ : ℝ) :
      (ρ (emb (planarRotation θ)) (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0 = Real.cos θ := by
    change (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
      (Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3) (planarRotation θ))
      (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0 = Real.cos θ
    rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single]
    simpa [Matrix.col_apply, planarRotation_apply_zero_zero] using
      Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE (by decide : 2 ≤ 3) (planarRotation θ) 0 0
  let R : Fin 3 → so2SubgroupSO3 := fun v ↦ emb (planarRotation (planarWitnessAngles v))
  have hg0 : (ρ (emb (planarRotation Real.pi))⁻¹ (EuclideanSpace.single 0 1)).ofLp 0 ≠ 1 := by
    rw [← map_inv, ← planarRotation_neg, hcoord0, Real.cos_neg, Real.cos_pi]; norm_num
  refine ⟨ρ, _, _, _, _, fun h ↦ ?_, torsorConvLayer_fin3_witness_helper ρ R (by simp [R])
    (emb (planarRotation Real.pi)) hg0⟩
  have hd := congrArg (fun φ ↦ ((φ ⟨(0, 1), by decide⟩ : so2SubgroupSO3) :
    Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
  simp only [SimpleGraph.EdgePotential.coboundary_apply, R, planarWitnessAngles_zero,
    planarWitnessAngles_one, ← planarRotation_neg, ← map_inv, ← map_mul,
    ← planarRotation_add, show 0 + -(Real.pi / 3) = -(Real.pi / 3) from zero_add _] at hd
  change ((Matrix.SpecialOrthogonalGroup.stabilizerEmb (by decide : 2 ≤ 3)
    (planarRotation (-(Real.pi / 3))) : Matrix (Fin 3) (Fin 3) ℝ) 0 0) = 1 at hd
  rw [show (0 : Fin 3) = Fin.castLE (by decide : 2 ≤ 3) 0 from rfl,
    Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE, planarRotation_apply_zero_zero,
    Real.cos_neg, Real.cos_pi_div_three] at hd; norm_num at hd

/-- **Gauge-CNN specialization (`rem:reduction`)**: parallel-transport edge potential in
$\mathrm{SO}(d)$. -/
@[nolint defsWithUnderscore]
abbrev SpecialOrthogonalPotential {V : Type u} (X : SimpleGraph V) (d : ℕ) : Type _ :=
  X.EdgePotential (Matrix.specialOrthogonalGroup (Fin d) ℝ)

/-- On a locally finite mesh graph with structure group $\mathrm{SO}(d)$ and edge potential `ψ`,
`torsorConvLayer` is $\mathrm{SO}(d)$-gauge-equivariant. -/
theorem torsorConvLayer_so_gaugeEquivariant {V : Type u} {X : SimpleGraph V} [X.LocallyFinite]
    (d : ℕ) {F_in : Type z₁} [AddCommGroup F_in] [Module ℝ F_in] {F_out : Type z₂}
    [AddCommGroup F_out] [Module ℝ F_out]
    (ρ_in : Representation ℝ (Matrix.specialOrthogonalGroup (Fin d) ℝ) F_in)
    (ρ_out : Representation ℝ (Matrix.specialOrthogonalGroup (Fin d) ℝ) F_out)
    (ψ : SpecialOrthogonalPotential X d) (K : F_in →ₗ[ℝ] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X ℝ)
    (γ : V → Matrix.specialOrthogonalGroup (Fin d) ℝ) (f_in : V → F_in) :
    torsorConvLayer ρ_in (ψ.gaugeTransform γ) K w (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (torsorConvLayer ρ_in ψ K w f_in) :=
  torsorConvLayer_gaugeEquivariant ρ_in ρ_out ψ K hK w γ f_in

section EdgeKernel

variable {V : Type u} {X : SimpleGraph V} [X.LocallyFinite] {k : Type y} [Field k]
  {G : Type x} [Group G] {F_in : Type z₁} [AddCommGroup F_in] [Module k F_in]
  {F_out : Type z₂} [AddCommGroup F_out] [Module k F_out]

/-- Pointwise evaluation of an edge-dependent Torsor Convolution Layer (`rem:reduction`,
Footnotes 1–2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeKernelTorsorConvApply (ψ : X.EdgePotential G)
    (κ : G → F_in →ₗ[k] F_out) (w : EdgeWeight X k) (f_in : V → F_in) (v : V) : F_out := by
  classical
  exact if vertexWeightSum X w v = 0 then κ 1 (f_in v) else (vertexWeightSum X w v)⁻¹ •
    ∑ u ∈ (X.neighborFinset v).attach,
      w (neighborDart X v u) • κ (ψ (neighborDart X v u))⁻¹ (f_in u.1)

/-- Edge-dependent Torsor Convolution Layer (`def:torsor_conv_layer`, `rem:reduction` Footnotes
1–2) as a `k`-linear map `(V → F_in) →ₗ[k] (V → F_out)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeKernelTorsorConvLayer (ψ : X.EdgePotential G)
    (κ : G → F_in →ₗ[k] F_out) (w : EdgeWeight X k) : (V → F_in) →ₗ[k] (V → F_out) where
  toFun := edgeKernelTorsorConvApply ψ κ w
  map_add' _ _ := by
    classical
    ext v; simp only [edgeKernelTorsorConvApply, Pi.add_apply]
    split_ifs <;> simp [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    classical
    ext v; simp only [edgeKernelTorsorConvApply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul, smul_comm _ c, ← Finset.smul_sum]

@[simp] theorem edgeKernelTorsorConvLayer_apply (ψ : X.EdgePotential G)
    (κ : G → F_in →ₗ[k] F_out) (w : EdgeWeight X k) (f_in : V → F_in) (v : V) :
    edgeKernelTorsorConvLayer ψ κ w f_in v = edgeKernelTorsorConvApply ψ κ w f_in v := rfl

/-- When `κ g = K ∘ₗ ρ_in g` for a `G`-intertwiner `K`, `κ` satisfies bi-equivariance and
`edgeKernelTorsorConvLayer` reduces to `torsorConvLayer`. -/
theorem edgeKernelTorsorConvLayer_comp_rep (ρ_in : Representation k G F_in)
    (ρ_out : Representation k G F_out) (ψ : X.EdgePotential G) (K : F_in →ₗ[k] F_out)
    (hK : Representation.IsIntertwiningMap ρ_in ρ_out K) (w : EdgeWeight X k) :
    (∀ (g h₁ h₂ : G) (x : F_in),
      (K.comp (ρ_in (h₂ * g * h₁))) x = ρ_out h₂ ((K.comp (ρ_in g)) (ρ_in h₁ x))) ∧
    edgeKernelTorsorConvLayer ψ (fun g ↦ K.comp (ρ_in g)) w = torsorConvLayer ρ_in ψ K w := by
  refine ⟨fun g h₁ h₂ x ↦ ?_, ?_⟩
  · simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp]
    exact hK.isIntertwining h₂ (ρ_in g (ρ_in h₁ x))
  · classical
    ext v; simp [edgeKernelTorsorConvLayer_apply, edgeKernelTorsorConvApply,
      torsorConvLayer_apply, torsorConvApply_def]

/-- **Gauge equivariance of edge-kernel Torsor Convolution Layers (`rem:reduction`, Footnotes
1–2)** for bi-equivariant kernels `κ : G → F_in →ₗ[k] F_out`. -/
theorem edgeKernelTorsorConvLayer_gaugeEquivariant (ρ_in : Representation k G F_in)
    (ρ_out : Representation k G F_out) (ψ : X.EdgePotential G) (κ : G → F_in →ₗ[k] F_out)
    (hκ : ∀ (g h₁ h₂ : G) (x : F_in), κ (h₂ * g * h₁) x = ρ_out h₂ (κ g (ρ_in h₁ x)))
    (w : EdgeWeight X k) (γ : V → G) (f_in : V → F_in) :
    edgeKernelTorsorConvLayer (ψ.gaugeTransform γ) κ w (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (edgeKernelTorsorConvLayer ψ κ w f_in) := by
  classical
  ext v; simp only [edgeKernelTorsorConvLayer_apply, edgeKernelTorsorConvApply,
    gaugeTransformFeature_apply]
  split_ifs
  · have h1 : (1 : G) = (γ v)⁻¹ * 1 * γ v := by simp
    rw [h1, hκ 1 (γ v) (γ v)⁻¹ (ρ_in (γ v)⁻¹ (f_in v)), Representation.self_inv_apply, ← h1]
  · rw [map_smul, map_sum]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show ((ψ.gaugeTransform γ) (neighborDart X v u))⁻¹ =
      (γ v)⁻¹ * (ψ (neighborDart X v u))⁻¹ * γ u.1 by
      simp [SimpleGraph.EdgePotential.gaugeTransform_apply, mul_inv_rev, mul_assoc],
      hκ (ψ (neighborDart X v u))⁻¹ (γ u.1) (γ v)⁻¹ (ρ_in (γ u.1)⁻¹ (f_in u.1)),
      Representation.self_inv_apply, map_smul]

/-- **Subgroup gauge equivariance of edge-kernel Torsor Convolution Layers (`rem:reduction`,
Footnotes 1–2)** for `H ≤ G`, an `H`-bi-equivariant kernel `κ : G → F_in →ₗ[k] F_out`, and an
`H`-valued gauge transformation `γ : V → H`. -/
theorem edgeKernelTorsorConvLayer_subgroup_gaugeEquivariant (H : Subgroup G)
    (ρ_in : Representation k H F_in) (ρ_out : Representation k H F_out)
    (ψ : X.EdgePotential G) (κ : G → F_in →ₗ[k] F_out)
    (hκ : IsBiEquivariantKernel H ρ_in ρ_out κ)
    (w : EdgeWeight X k) (γ : V → H) (f_in : V → F_in) :
    edgeKernelTorsorConvLayer (ψ.gaugeTransform (fun v ↦ (γ v : G))) κ w
        (gaugeTransformFeature ρ_in γ f_in) =
      gaugeTransformFeature ρ_out γ (edgeKernelTorsorConvLayer ψ κ w f_in) := by
  classical
  ext v; simp only [edgeKernelTorsorConvLayer_apply, edgeKernelTorsorConvApply,
    gaugeTransformFeature_apply]
  split_ifs
  · have h1 : (1 : G) = ((γ v)⁻¹ : H) * 1 * (γ v : G) := by simp
    rw [h1, hκ 1 (γ v) (γ v)⁻¹ (ρ_in (γ v)⁻¹ (f_in v)), Representation.self_inv_apply, ← h1]
  · rw [map_smul, map_sum]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show ((ψ.gaugeTransform (fun x ↦ (γ x : G))) (neighborDart X v u))⁻¹ =
      (((γ v)⁻¹ : H) : G) * (ψ (neighborDart X v u))⁻¹ * (γ u.1 : G) by
      simp [SimpleGraph.EdgePotential.gaugeTransform_apply, mul_inv_rev, mul_assoc],
      hκ (ψ (neighborDart X v u))⁻¹ (γ u.1) (γ v)⁻¹ (ρ_in (γ u.1)⁻¹ (f_in u.1)),
      Representation.self_inv_apply, map_smul]

end EdgeKernel

private def mkSO3 (M : Matrix (Fin 3) (Fin 3) ℝ) (hU : M * star M = 1) (hdet : M.det = 1) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr hU, hdet⟩⟩

/-- Unconditional witness for `d = 3` ($\mathrm{SO}(3)$) instantiating
`torsorConvLayer_so_gaugeEquivariant` on `completeGraph (Fin 3)` with non-commuting `ψ`. -/
theorem torsorConvLayer_so3_witness_nontrivial :
    ∃ (ψ : SpecialOrthogonalPotential (SimpleGraph.completeGraph (Fin 3)) 3)
      (K : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (f_in : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (γ : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      let w := EdgeWeight.unit (SimpleGraph.completeGraph (Fin 3)) ℝ
      (∃ d₁ d₂ : (SimpleGraph.completeGraph (Fin 3)).Dart, ψ d₁ * ψ d₂ ≠ ψ d₂ * ψ d₁) ∧
      K ≠ 0 ∧ Representation.IsIntertwiningMap (soOrthogonalRep 3) (soOrthogonalRep 3) K ∧
      f_in ≠ 0 ∧ IsFeatureSynchronized (soOrthogonalRep 3) ψ f_in ∧
      torsorConvLayer (soOrthogonalRep 3) ψ K w f_in ≠ 0 ∧
      IsFeatureSynchronized (soOrthogonalRep 3) ψ
        (torsorConvLayer (soOrthogonalRep 3) ψ K w f_in) ∧ γ ≠ 1 ∧
      torsorConvLayer (soOrthogonalRep 3) (ψ.gaugeTransform γ) K w
        (gaugeTransformFeature (soOrthogonalRep 3) γ f_in) =
        gaugeTransformFeature (soOrthogonalRep 3) γ
          (torsorConvLayer (soOrthogonalRep 3) ψ K w f_in) ∧
      gaugeTransformFeature (soOrthogonalRep 3) γ
        (torsorConvLayer (soOrthogonalRep 3) ψ K w f_in) ≠
        torsorConvLayer (soOrthogonalRep 3) ψ K w f_in := by
  let g₁ := mkSO3 !![0, -1, 0; 1, 0, 0; 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])
  let g₂ := mkSO3 !![1, 0, 0; 0, 0, -1; 0, 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])
  have hg_noncomm : g₁ * g₂ ≠ g₂ * g₁ := fun h ↦ by
    have e := congrFun (congrFun (congrArg Subtype.val h) 2) 0; simp [g₁, g₂, mkSO3] at e
  refine ⟨_, _, _, _, ⟨⟨(1, 0), by decide⟩, ⟨(2, 0), by decide⟩, by simp [hg_noncomm]⟩,
    torsorConvLayer_fin3_witness_helper (soOrthogonalRep 3) ![1, g₁, g₂] rfl g₁ fun h ↦ ?_⟩
  rw [soOrthogonalRep_apply, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp] at h
  have h00 : ((g₁⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := by
    change (star (g₁ : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 = 0; simp [g₁, mkSO3]
  simp [h00] at h

end Reductions

end Papers.arxiv_2510_23288
