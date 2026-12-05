module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "A Calogero Model with root
   string representatives of infinite order Coxeter orbits", arXiv:2509.01738,
   https://arxiv.org/abs/2509.01738, DOI: https://doi.org/10.1088/1742-6596/3152/1/012001.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01738.HyperbolicCoxeter
public import Papers.arxiv_2509_01738.RootStrings
public import Papers.arxiv_2509_01738.RootStringSeries

/-!
# Root-Space Calogero Summations, Weyl Invariance, and Potential Equivalences

Infinitude of the affine and hyperbolic real root systems and Weyl subgroups, general root-space
Calogero potentials and Hamiltonians with hyperbolic and affine Weyl invariance, summability over
the affine real and positive affine real root sets, bijective root-string summation and factor-$2$
identities, and exact bridges connecting the root-space potentials to `calogeroPotentialSeries`
and `calogeroPotentialTrig`, formalized under standard Lean axioms.

## Main declarations

- `affineRealRoots_infinite`, `infinite_affineRealRoots`, `infinite_affinePosRealRoots`,
  `affinePosRealRoots_infinite`, `extRealRoots_infinite`, `infinite_extRealRoots`,
  `affineWeylSubgroup_infinite`, `affineWeylSubgroup_set_infinite`,
  `hyperbolicWeylSubgroup_infinite`, `hyperbolicWeylSubgroup_set_infinite`: infinitude of the
  affine and hyperbolic real root systems and Weyl subgroups.
- `rootSpacePotential`, `rootSpaceHamiltonian`,
  `summable_rootSpacePotential_of_mem_hyperbolicWeylSubgroup`,
  `rootSpacePotential_apply_of_mem_hyperbolicWeylSubgroup`,
  `rootSpaceHamiltonian_apply_of_mem_hyperbolicWeylSubgroup`,
  `hyperbolicCalogeroPotential`, `hyperbolicCalogeroHamiltonian`,
  `hyperbolicCalogeroPotential_apply_of_mem_hyperbolicWeylSubgroup`,
  `hyperbolicCalogeroHamiltonian_apply_of_mem_hyperbolicWeylSubgroup`,
  `affineRealRootPotential`, `affineRealRootHamiltonian`,
  `affineRealRootPotential_apply_of_mem_affineWeylSubgroup`,
  `affineRealRootHamiltonian_apply_of_mem_affineWeylSubgroup`,
  `affinePosRootPotential`, `affinePosRootHamiltonian`,
  `affinePosRootPotential_apply_of_mem_affineWeylSubgroup`,
  `affinePosRootHamiltonian_apply_of_mem_affineWeylSubgroup`: general root-space Calogero
  potentials, Hamiltonians, and Weyl invariance theorems.
- `summable_rootString`, `summable_prod_rootString`, `summable_affinePosRealRoots`,
  `summable_affineRealRoots`, `affinePosRootPotential_eq_tsum_rootString`,
  `affineRealRootPotential_eq_two_mul_affinePosRootPotential`,
  `calogeroPotentialSeries_eq_affinePosRootPotential`,
  `affinePosRootPotential_eq_calogeroPotentialTrig`,
  `affineRealRootPotential_eq_two_mul_calogeroPotentialSeries`,
  `affineRealRootPotential_eq_two_mul_calogeroPotentialTrig`,
  `calogeroHamiltonianSeries_eq_affinePosRootHamiltonian`,
  `affinePosRootHamiltonian_eq_calogeroHamiltonianTrig`: summability, bijective root-string
  summation, factor-$2$ relation, and bridges to the series and trigonometric potentials.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 1 (lines 41–45), Section 2 (infinite root
  systems and Weyl groups), and Section 3 (lines 307–359).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2509_01738

/-! ### Section 1: Infinitude of Root Systems and Weyl Groups -/

/-- The affine real root set `affineRealRoots` is infinite. -/
theorem affineRealRoots_infinite : affineRealRoots.Infinite :=
  (infinite_range_rootString 0).mono (by
    rintro _ ⟨k, rfl⟩; exact rootString_mem_affineRealRoots 0 k)

/-- `Infinite` instance witness for the subtype `affineRealRoots`. -/
theorem infinite_affineRealRoots : Infinite affineRealRoots :=
  Set.infinite_coe_iff.mpr affineRealRoots_infinite

/-- `Infinite` instance witness for the subtype `affinePosRealRoots`. -/
theorem infinite_affinePosRealRoots : Infinite affinePosRealRoots :=
  (Equiv.infinite_iff posRootStringEquiv).mp inferInstance

/-- The positive affine real root set `affinePosRealRoots` is infinite. -/
theorem affinePosRealRoots_infinite : affinePosRealRoots.Infinite :=
  Set.infinite_coe_iff.mp infinite_affinePosRealRoots

/-- The extended hyperbolic real root set `extRealRoots` is infinite. -/
theorem extRealRoots_infinite : extRealRoots.Infinite :=
  affineRealRoots_infinite.mono affineRealRoots_subset_extRealRoots

/-- `Infinite` instance witness for the subtype `extRealRoots`. -/
theorem infinite_extRealRoots : Infinite extRealRoots :=
  Set.infinite_coe_iff.mpr extRealRoots_infinite

/-- The affine Weyl subgroup `affineWeylSubgroup` is infinite. -/
theorem affineWeylSubgroup_infinite : Infinite affineWeylSubgroup := by
  refine Infinite.of_injective
    (fun k : ℤ ↦ (⟨affineCoxeter ^ k, affineCoxeter_zpow_mem_affineWeylSubgroup k⟩ :
      affineWeylSubgroup)) fun k₁ k₂ h ↦ ?_
  have heq : affineCoxeter ^ (k₁ - k₂) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]; exact congrArg Subtype.val h
  exact sub_eq_zero.mp ((affineCoxeter_zpow_eq_one_iff (k₁ - k₂)).mp heq)

/-- `Set.Infinite` form of `affineWeylSubgroup_infinite`. -/
theorem affineWeylSubgroup_set_infinite :
    (affineWeylSubgroup : Set ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ))).Infinite :=
  Set.infinite_coe_iff.mp affineWeylSubgroup_infinite

/-- The extended hyperbolic Weyl subgroup `hyperbolicWeylSubgroup` is infinite. -/
theorem hyperbolicWeylSubgroup_infinite : Infinite hyperbolicWeylSubgroup := by
  refine Infinite.of_injective
    (fun k : ℤ ↦ (⟨hyperbolicCoxeter ^ k, hyperbolicCoxeter_zpow_mem_hyperbolicWeylSubgroup k⟩ :
      hyperbolicWeylSubgroup)) fun k₁ k₂ h ↦ ?_
  have heq : hyperbolicCoxeter ^ (k₁ - k₂) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]; exact congrArg Subtype.val h
  exact sub_eq_zero.mp ((hyperbolicCoxeter_zpow_eq_one_iff (k₁ - k₂)).mp heq)

/-- `Set.Infinite` form of `hyperbolicWeylSubgroup_infinite`. -/
theorem hyperbolicWeylSubgroup_set_infinite :
    (hyperbolicWeylSubgroup : Set ((Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ))).Infinite :=
  Set.infinite_coe_iff.mp hyperbolicWeylSubgroup_infinite

/-! ### Section 2: General Root-Space Calogero Potential, Hamiltonian, and Weyl Invariance -/

/-- General root-space Calogero potential `∑' α : S, c α / (α · q)^2` over a root set `S`
with root-dependent couplings `c`. -/
noncomputable def rootSpacePotential (S : Set (Fin 6 → ℝ)) (c : (Fin 6 → ℝ) → ℝ)
    (q : Fin 6 → ℝ) : ℝ :=
  ∑' α : S, c α / lorentzForm (α : Fin 6 → ℝ) q ^ 2

/-- Definitional unfolding of `rootSpacePotential`. -/
theorem rootSpacePotential_def (S : Set (Fin 6 → ℝ)) (c : (Fin 6 → ℝ) → ℝ) (q : Fin 6 → ℝ) :
    rootSpacePotential S c q = ∑' α : S, c α / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by rfl

/-- General root-space Calogero Hamiltonian `kineticEnergy p + rootSpacePotential S c q`. -/
noncomputable def rootSpaceHamiltonian (S : Set (Fin 6 → ℝ)) (c : (Fin 6 → ℝ) → ℝ)
    (p q : Fin 6 → ℝ) : ℝ :=
  kineticEnergy p + rootSpacePotential S c q

/-- Definitional unfolding of `rootSpaceHamiltonian`. -/
theorem rootSpaceHamiltonian_def (S : Set (Fin 6 → ℝ)) (c : (Fin 6 → ℝ) → ℝ)
    (p q : Fin 6 → ℝ) :
    rootSpaceHamiltonian S c p q = kineticEnergy p + rootSpacePotential S c q := by rfl

private noncomputable def hypWeylSetEquiv {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    {S : Set (Fin 6 → ℝ)} (hS : ∀ α, α ∈ S ↔ w α ∈ S) : S ≃ S where
  toFun α := ⟨w α, (hS α.1).mp α.2⟩
  invFun α := ⟨w⁻¹ α, (hS (w⁻¹ α)).mpr (by
    change w (w.symm α.1) ∈ S; simpa only [LinearEquiv.apply_symm_apply] using α.2)⟩
  left_inv α := Subtype.ext (by change w.symm (w α.1) = α.1; exact w.symm_apply_apply α.1)
  right_inv α := Subtype.ext (by change w (w.symm α.1) = α.1; exact w.apply_symm_apply α.1)

/-- Summability of `rootSpacePotential S c` is invariant under any `w ∈ hyperbolicWeylSubgroup`
preserving `S` and `c`. -/
theorem summable_rootSpacePotential_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    {S : Set (Fin 6 → ℝ)} (hS : ∀ α, α ∈ S ↔ w α ∈ S)
    {c : (Fin 6 → ℝ) → ℝ} (hc : ∀ α ∈ S, c (w α) = c α) (q : Fin 6 → ℝ) :
    Summable (fun α : S ↦ c α / lorentzForm (α : Fin 6 → ℝ) (w q) ^ 2) ↔
      Summable (fun α : S ↦ c α / lorentzForm (α : Fin 6 → ℝ) q ^ 2) := by
  have heq : (fun α : S ↦ c α / lorentzForm (α : Fin 6 → ℝ) (w q) ^ 2) ∘
      hypWeylSetEquiv hS = fun α : S ↦ c α / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by
    ext α
    change c (w α.1) / lorentzForm (w α.1) (w q) ^ 2 = c α.1 / lorentzForm α.1 q ^ 2
    rw [hc α.1 α.2, lorentzForm_apply_left_of_mem_hyperbolicWeylSubgroup hw,
      show w⁻¹ (w q) = q from w.symm_apply_apply q]
  rw [← (hypWeylSetEquiv hS).summable_iff, heq]

/-- General Weyl invariance of `rootSpacePotential S c` under any `w ∈ hyperbolicWeylSubgroup`
preserving `S` and `c`. -/
theorem rootSpacePotential_apply_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    {S : Set (Fin 6 → ℝ)} (hS : ∀ α, α ∈ S ↔ w α ∈ S)
    {c : (Fin 6 → ℝ) → ℝ} (hc : ∀ α ∈ S, c (w α) = c α) (q : Fin 6 → ℝ) :
    rootSpacePotential S c (w q) = rootSpacePotential S c q := by
  rw [rootSpacePotential_def, rootSpacePotential_def, ← (hypWeylSetEquiv hS).tsum_eq]
  refine tsum_congr fun α ↦ ?_
  change c (w α.1) / lorentzForm (w α.1) (w q) ^ 2 = c α.1 / lorentzForm α.1 q ^ 2
  rw [hc α.1 α.2, lorentzForm_apply_left_of_mem_hyperbolicWeylSubgroup hw,
    show w⁻¹ (w q) = q from w.symm_apply_apply q]

/-- General Weyl invariance of `rootSpaceHamiltonian S c` under any `w ∈ hyperbolicWeylSubgroup`
preserving `S` and `c`. -/
theorem rootSpaceHamiltonian_apply_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    {S : Set (Fin 6 → ℝ)} (hS : ∀ α, α ∈ S ↔ w α ∈ S)
    {c : (Fin 6 → ℝ) → ℝ} (hc : ∀ α ∈ S, c (w α) = c α) (p q : Fin 6 → ℝ) :
    rootSpaceHamiltonian S c (w p) (w q) = rootSpaceHamiltonian S c p q := by
  rw [rootSpaceHamiltonian_def, rootSpaceHamiltonian_def,
    kineticEnergy_apply_of_mem_hyperbolicWeylSubgroup hw p,
    rootSpacePotential_apply_of_mem_hyperbolicWeylSubgroup hw hS hc q]

/-- Full hyperbolic root-space Calogero potential over `extRealRoots` with coupling function
`c`. -/
noncomputable def hyperbolicCalogeroPotential (c : (Fin 6 → ℝ) → ℝ) (q : Fin 6 → ℝ) : ℝ :=
  rootSpacePotential extRealRoots c q

/-- Definitional unfolding of `hyperbolicCalogeroPotential`. -/
theorem hyperbolicCalogeroPotential_def (c : (Fin 6 → ℝ) → ℝ) (q : Fin 6 → ℝ) :
    hyperbolicCalogeroPotential c q = rootSpacePotential extRealRoots c q := by rfl

/-- Full hyperbolic root-space Calogero Hamiltonian over `extRealRoots`. -/
noncomputable def hyperbolicCalogeroHamiltonian (c : (Fin 6 → ℝ) → ℝ)
    (p q : Fin 6 → ℝ) : ℝ :=
  rootSpaceHamiltonian extRealRoots c p q

/-- Definitional unfolding of `hyperbolicCalogeroHamiltonian`. -/
theorem hyperbolicCalogeroHamiltonian_def (c : (Fin 6 → ℝ) → ℝ) (p q : Fin 6 → ℝ) :
    hyperbolicCalogeroHamiltonian c p q = rootSpaceHamiltonian extRealRoots c p q := by rfl

private lemma mem_extRealRoots_iff_apply {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    (hw : w ∈ hyperbolicWeylSubgroup) (α : Fin 6 → ℝ) :
    α ∈ extRealRoots ↔ w α ∈ extRealRoots :=
  ⟨mem_extRealRoots_of_mem_hyperbolicWeylSubgroup hw, fun h ↦ by
    have hinv := mem_extRealRoots_of_mem_hyperbolicWeylSubgroup (inv_mem hw) h
    simpa [LinearEquiv.coe_inv] using hinv⟩

/-- Invariance of `hyperbolicCalogeroPotential c` under any `w ∈ hyperbolicWeylSubgroup`
leaving `c` invariant on `extRealRoots`. -/
theorem hyperbolicCalogeroPotential_apply_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    {c : (Fin 6 → ℝ) → ℝ} (hc : ∀ α ∈ extRealRoots, c (w α) = c α) (q : Fin 6 → ℝ) :
    hyperbolicCalogeroPotential c (w q) = hyperbolicCalogeroPotential c q :=
  rootSpacePotential_apply_of_mem_hyperbolicWeylSubgroup hw
    (mem_extRealRoots_iff_apply hw) hc q

/-- Invariance of `hyperbolicCalogeroHamiltonian c` under any `w ∈ hyperbolicWeylSubgroup`
leaving `c` invariant on `extRealRoots`. -/
theorem hyperbolicCalogeroHamiltonian_apply_of_mem_hyperbolicWeylSubgroup
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ hyperbolicWeylSubgroup)
    {c : (Fin 6 → ℝ) → ℝ} (hc : ∀ α ∈ extRealRoots, c (w α) = c α) (p q : Fin 6 → ℝ) :
    hyperbolicCalogeroHamiltonian c (w p) (w q) = hyperbolicCalogeroHamiltonian c p q :=
  rootSpaceHamiltonian_apply_of_mem_hyperbolicWeylSubgroup hw
    (mem_extRealRoots_iff_apply hw) hc p q

/-- Affine root-space Calogero potential summed over all affine real roots `affineRealRoots`
with uniform coupling `g`. -/
noncomputable def affineRealRootPotential (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  rootSpacePotential affineRealRoots (fun _ ↦ g) q

/-- Definitional unfolding of `affineRealRootPotential`. -/
theorem affineRealRootPotential_def (g : ℝ) (q : Fin 6 → ℝ) :
    affineRealRootPotential g q = rootSpacePotential affineRealRoots (fun _ ↦ g) q := by rfl

/-- Affine root-space Calogero Hamiltonian over `affineRealRoots`. -/
noncomputable def affineRealRootHamiltonian (g : ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  rootSpaceHamiltonian affineRealRoots (fun _ ↦ g) p q

/-- Definitional unfolding of `affineRealRootHamiltonian`. -/
theorem affineRealRootHamiltonian_def (g : ℝ) (p q : Fin 6 → ℝ) :
    affineRealRootHamiltonian g p q = rootSpaceHamiltonian affineRealRoots (fun _ ↦ g) p q := by
  rfl

private lemma mem_affineRealRoots_iff_apply {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    (hw : w ∈ affineWeylSubgroup) (α : Fin 6 → ℝ) :
    α ∈ affineRealRoots ↔ w α ∈ affineRealRoots :=
  ⟨mem_affineRealRoots_of_mem_affineWeylSubgroup hw, fun h ↦ by
    have hinv := mem_affineRealRoots_of_mem_affineWeylSubgroup (inv_mem hw) h
    simpa [LinearEquiv.coe_inv] using hinv⟩

/-- Invariance of `affineRealRootPotential g` under every element of `affineWeylSubgroup`. -/
theorem affineRealRootPotential_apply_of_mem_affineWeylSubgroup (g : ℝ)
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) (q : Fin 6 → ℝ) :
    affineRealRootPotential g (w q) = affineRealRootPotential g q :=
  rootSpacePotential_apply_of_mem_hyperbolicWeylSubgroup
    (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw)
    (mem_affineRealRoots_iff_apply hw) (fun _ _ ↦ rfl) q

/-- Invariance of `affineRealRootHamiltonian g` under every element of `affineWeylSubgroup`. -/
theorem affineRealRootHamiltonian_apply_of_mem_affineWeylSubgroup (g : ℝ)
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) (p q : Fin 6 → ℝ) :
    affineRealRootHamiltonian g (w p) (w q) = affineRealRootHamiltonian g p q :=
  rootSpaceHamiltonian_apply_of_mem_hyperbolicWeylSubgroup
    (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw)
    (mem_affineRealRoots_iff_apply hw) (fun _ _ ↦ rfl) p q

/-- Positive affine root-space Calogero potential summed over `affinePosRealRoots` with uniform
coupling `g`. -/
noncomputable def affinePosRootPotential (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  rootSpacePotential affinePosRealRoots (fun _ ↦ g) q

/-- Definitional unfolding of `affinePosRootPotential`. -/
theorem affinePosRootPotential_def (g : ℝ) (q : Fin 6 → ℝ) :
    affinePosRootPotential g q = rootSpacePotential affinePosRealRoots (fun _ ↦ g) q := by rfl

/-- Positive affine root-space Calogero Hamiltonian over `affinePosRealRoots`. -/
noncomputable def affinePosRootHamiltonian (g : ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  rootSpaceHamiltonian affinePosRealRoots (fun _ ↦ g) p q

/-- Definitional unfolding of `affinePosRootHamiltonian`. -/
theorem affinePosRootHamiltonian_def (g : ℝ) (p q : Fin 6 → ℝ) :
    affinePosRootHamiltonian g p q =
      rootSpaceHamiltonian affinePosRealRoots (fun _ ↦ g) p q := by rfl

private noncomputable def affPosWeylFun {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    (hw : w ∈ affineWeylSubgroup) (α : affinePosRealRoots) : affinePosRealRoots := by
  classical
  have hreal : w α.1 ∈ affineRealRoots :=
    mem_affineRealRoots_of_mem_affineWeylSubgroup hw (affinePosRealRoots_subset_affineRealRoots α.2)
  exact if h : w α.1 ∈ affinePosRealRoots then ⟨w α.1, h⟩
    else ⟨-(w α.1), ((mem_affinePosRealRoots_xor_neg_mem _ hreal).resolve_left fun h' ↦ h h'.1).1⟩

private lemma affPosWeylFun_val_eq_or_neg {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    (hw : w ∈ affineWeylSubgroup) (α : affinePosRealRoots) :
    (affPosWeylFun hw α : Fin 6 → ℝ) = w α.1 ∨
      (affPosWeylFun hw α : Fin 6 → ℝ) = -(w α.1) := by
  classical
  dsimp only [affPosWeylFun]; split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma affPosWeylFun_inv_apply {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    (hw : w ∈ affineWeylSubgroup) (α : affinePosRealRoots) :
    affPosWeylFun (inv_mem hw) (affPosWeylFun hw α) = α := by
  apply Subtype.ext
  have hreal : α.1 ∈ affineRealRoots := affinePosRealRoots_subset_affineRealRoots α.2
  have hnot : -α.1 ∉ affinePosRealRoots :=
    (mem_affinePosRealRoots_xor_neg_mem _ hreal).resolve_right (fun h ↦ h.2 α.2) |>.2
  rcases affPosWeylFun_val_eq_or_neg (inv_mem hw) (affPosWeylFun hw α) with h1 | h1 <;>
    rcases affPosWeylFun_val_eq_or_neg hw α with h2 | h2
  · rw [h1, h2]; change w.symm (w α.1) = α.1; exact w.symm_apply_apply α.1
  · exfalso; apply hnot
    have heq : (affPosWeylFun (inv_mem hw) (affPosWeylFun hw α) : Fin 6 → ℝ) = -α.1 := by
      rw [h1, h2, map_neg]; change -(w.symm (w α.1)) = -α.1; rw [w.symm_apply_apply]
    exact heq ▸ (affPosWeylFun (inv_mem hw) (affPosWeylFun hw α)).2
  · exfalso; apply hnot
    have heq : (affPosWeylFun (inv_mem hw) (affPosWeylFun hw α) : Fin 6 → ℝ) = -α.1 := by
      rw [h1, h2]; change -(w.symm (w α.1)) = -α.1; rw [w.symm_apply_apply]
    exact heq ▸ (affPosWeylFun (inv_mem hw) (affPosWeylFun hw α)).2
  · rw [h1, h2, map_neg, neg_neg]; change w.symm (w α.1) = α.1; exact w.symm_apply_apply α.1

private noncomputable def affPosWeylEquiv {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)}
    (hw : w ∈ affineWeylSubgroup) : affinePosRealRoots ≃ affinePosRealRoots where
  toFun := affPosWeylFun hw
  invFun := affPosWeylFun (inv_mem hw)
  left_inv := affPosWeylFun_inv_apply hw
  right_inv α := by
    have h := affPosWeylFun_inv_apply (inv_mem hw) α
    simpa only [inv_inv] using h

/-- Invariance of `affinePosRootPotential g` under every element of `affineWeylSubgroup`. -/
theorem affinePosRootPotential_apply_of_mem_affineWeylSubgroup (g : ℝ)
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) (q : Fin 6 → ℝ) :
    affinePosRootPotential g (w q) = affinePosRootPotential g q := by
  rw [affinePosRootPotential_def, affinePosRootPotential_def, rootSpacePotential_def,
    rootSpacePotential_def, ← (affPosWeylEquiv hw).tsum_eq]
  refine tsum_congr fun α ↦ ?_
  change g / lorentzForm (affPosWeylFun hw α : Fin 6 → ℝ) (w q) ^ 2 =
    g / lorentzForm α.1 q ^ 2
  have hsq : lorentzForm (affPosWeylFun hw α : Fin 6 → ℝ) (w q) ^ 2 = lorentzForm α.1 q ^ 2 := by
    have hww : lorentzForm (w α.1) (w q) = lorentzForm α.1 q :=
      lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
        (affineWeylSubgroup_le_hyperbolicWeylSubgroup hw) α.1 q
    rcases affPosWeylFun_val_eq_or_neg hw α with h | h
    · rw [h, hww]
    · rw [h, map_neg, LinearMap.neg_apply, neg_sq, hww]
  rw [hsq]

/-- Invariance of `affinePosRootHamiltonian g` under every element of `affineWeylSubgroup`. -/
theorem affinePosRootHamiltonian_apply_of_mem_affineWeylSubgroup (g : ℝ)
    {w : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)} (hw : w ∈ affineWeylSubgroup) (p q : Fin 6 → ℝ) :
    affinePosRootHamiltonian g (w p) (w q) = affinePosRootHamiltonian g p q := by
  rw [affinePosRootHamiltonian_def, affinePosRootHamiltonian_def,
    rootSpaceHamiltonian_def, rootSpaceHamiltonian_def,
    ← affinePosRootPotential_def, ← affinePosRootPotential_def,
    kineticEnergy_apply_of_mem_affineWeylSubgroup hw p,
    affinePosRootPotential_apply_of_mem_affineWeylSubgroup g hw q]

/-! ### Section 3: Bijective Root-String Summation and Equivalence with Series & Trig Models -/

/-- Each individual root-string series `fun n : ℤ ↦ g / lorentzForm (rootString j n) q ^ 2`
is summable whenever `q 5 ≠ 0`. -/
theorem summable_rootString (g : ℝ) (j : Fin 6) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun n : ℤ ↦ g / lorentzForm (rootString j n) q ^ 2 :=
  summable_rootStringTerm j g hq6

private def equivFinSixProd (α : Type*) :
    ((α ⊕ α) ⊕ (α ⊕ α)) ⊕ (α ⊕ α) ≃ Fin 6 × α where
  toFun s := match s with
    | Sum.inl (Sum.inl (Sum.inl x)) => (0, x)
    | Sum.inl (Sum.inl (Sum.inr x)) => (1, x)
    | Sum.inl (Sum.inr (Sum.inl x)) => (2, x)
    | Sum.inl (Sum.inr (Sum.inr x)) => (3, x)
    | Sum.inr (Sum.inl x) => (4, x)
    | Sum.inr (Sum.inr x) => (5, x)
  invFun p := match p.1 with
    | 0 => Sum.inl (Sum.inl (Sum.inl p.2))
    | 1 => Sum.inl (Sum.inl (Sum.inr p.2))
    | 2 => Sum.inl (Sum.inr (Sum.inl p.2))
    | 3 => Sum.inl (Sum.inr (Sum.inr p.2))
    | 4 => Sum.inr (Sum.inl p.2)
    | 5 => Sum.inr (Sum.inr p.2)
  left_inv s := by rcases s with ((x | x) | (x | x)) | (x | x) <;> rfl
  right_inv p := by rcases p with ⟨j, x⟩; fin_cases j <;> rfl

/-- Joint summability over `Fin 6 × ℤ` of `g / lorentzForm (rootString p.1 p.2) q ^ 2`
whenever `q 5 ≠ 0`. -/
theorem summable_prod_rootString (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun p : Fin 6 × ℤ ↦ g / lorentzForm (rootString p.1 p.2) q ^ 2 := by
  refine ((equivFinSixProd ℤ).summable_iff).mp ?_
  refine Summable.sum _ (Summable.sum _
    (Summable.sum _ (summable_rootString g 0 hq6) (summable_rootString g 1 hq6))
    (Summable.sum _ (summable_rootString g 2 hq6) (summable_rootString g 3 hq6)))
    (Summable.sum _ (summable_rootString g 4 hq6) (summable_rootString g 5 hq6))

/-- Summability of `affinePosRootPotential g q` over `affinePosRealRoots` whenever `q 5 ≠ 0`. -/
theorem summable_affinePosRealRoots (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun α : affinePosRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by
  refine (posRootStringEquiv.summable_iff).mp ?_
  refine (summable_prod_rootString g hq6).congr fun p ↦ ?_
  dsimp only [Function.comp_def]; rw [lorentzForm_posRootStringEquiv_sq]

/-- Summability of `affineRealRootPotential g q` over `affineRealRoots` whenever `q 5 ≠ 0`. -/
theorem summable_affineRealRoots (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    Summable fun α : affineRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by
  refine (signedRootStringEquiv.summable_iff).mp ?_
  let eBool : (Fin 6 × ℤ) ⊕ (Fin 6 × ℤ) ≃ Bool × Fin 6 × ℤ :=
    { toFun := Sum.elim (fun p ↦ (true, p)) (fun p ↦ (false, p))
      invFun := fun ⟨b, p⟩ ↦ if b then Sum.inl p else Sum.inr p
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun ⟨b, p⟩ ↦ by cases b <;> rfl }
  refine (eBool.summable_iff).mp ?_
  refine Summable.sum _ ?_ ?_
  · refine (summable_prod_rootString g hq6).congr fun p ↦ ?_
    change g / lorentzForm (rootString p.1 p.2) q ^ 2 =
      g / lorentzForm (signedRootStringEquiv (true, p) : Fin 6 → ℝ) q ^ 2
    rw [coe_signedRootStringEquiv_apply]; simp only [↓reduceIte]
  · refine (summable_prod_rootString g hq6).congr fun p ↦ ?_
    change g / lorentzForm (rootString p.1 p.2) q ^ 2 =
      g / lorentzForm (signedRootStringEquiv (false, p) : Fin 6 → ℝ) q ^ 2
    rw [coe_signedRootStringEquiv_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, map_neg, LinearMap.neg_apply, neg_sq]

/-- Bijective root-string summation identity: for `q 5 ≠ 0`, `affinePosRootPotential g q` equals
the finite sum over `j : Fin 6` of the six root-string series. -/
theorem affinePosRootPotential_eq_tsum_rootString (g : ℝ) {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    affinePosRootPotential g q =
      ∑ j : Fin 6, ∑' n : ℤ, g / lorentzForm (rootString j n) q ^ 2 := by
  rw [affinePosRootPotential_def, rootSpacePotential_def, ← posRootStringEquiv.tsum_eq]
  have hcongr : (∑' p : Fin 6 × ℤ, g / lorentzForm (posRootStringEquiv p : Fin 6 → ℝ) q ^ 2) =
      ∑' p : Fin 6 × ℤ, g / lorentzForm (rootString p.1 p.2) q ^ 2 :=
    tsum_congr fun p ↦ by rw [lorentzForm_posRootStringEquiv_sq]
  rw [hcongr, (summable_prod_rootString g hq6).tsum_prod, tsum_fintype]

private noncomputable def signedPosEquiv :
    affinePosRealRoots ⊕ affinePosRealRoots ≃ affineRealRoots :=
  let toF : affinePosRealRoots ⊕ affinePosRealRoots → affineRealRoots :=
    Sum.elim (fun α ↦ ⟨α.1, affinePosRealRoots_subset_affineRealRoots α.2⟩)
      (fun α ↦ ⟨-α.1, neg_mem_affineRealRoots (affinePosRealRoots_subset_affineRealRoots α.2)⟩)
  have hbij : Function.Bijective toF := by
    refine ⟨fun s₁ s₂ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · have hv : (toF s₁ : Fin 6 → ℝ) = (toF s₂ : Fin 6 → ℝ) := congrArg Subtype.val h
      rcases s₁ with α₁ | α₁ <;> rcases s₂ with α₂ | α₂
      · exact congrArg Sum.inl (Subtype.ext hv)
      · exfalso
        change α₁.1 = -α₂.1 at hv
        have hneg : -α₂.1 ∈ affinePosRealRoots := hv ▸ α₁.2
        exact ((mem_affinePosRealRoots_xor_neg_mem _
          (affinePosRealRoots_subset_affineRealRoots α₂.2)).resolve_right
          (fun hh ↦ hh.2 α₂.2)).2 hneg
      · exfalso
        change -α₁.1 = α₂.1 at hv
        have hneg : -α₁.1 ∈ affinePosRealRoots := hv.symm ▸ α₂.2
        exact ((mem_affinePosRealRoots_xor_neg_mem _
          (affinePosRealRoots_subset_affineRealRoots α₁.2)).resolve_right
          (fun hh ↦ hh.2 α₁.2)).2 hneg
      · exact congrArg Sum.inr (Subtype.ext (neg_inj.mp hv))
    · rcases mem_affinePosRealRoots_xor_neg_mem α hα with ⟨hp, -⟩ | ⟨hn, -⟩
      · exact ⟨Sum.inl ⟨α, hp⟩, Subtype.ext rfl⟩
      · exact ⟨Sum.inr ⟨-α, hn⟩, Subtype.ext (neg_neg α)⟩
  Equiv.ofBijective toF hbij

/-- Exact factor-$2$ relation `affineRealRootPotential g q = 2 * affinePosRootPotential g q`,
holding unconditionally for all `g : ℝ` and `q : Fin 6 → ℝ`. -/
theorem affineRealRootPotential_eq_two_mul_affinePosRootPotential (g : ℝ) (q : Fin 6 → ℝ) :
    affineRealRootPotential g q = 2 * affinePosRootPotential g q := by
  rw [affineRealRootPotential_def, affinePosRootPotential_def, rootSpacePotential_def,
    rootSpacePotential_def, ← signedPosEquiv.tsum_eq]
  let f : affinePosRealRoots → ℝ := fun α ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2
  let fsum : affinePosRealRoots ⊕ affinePosRealRoots → ℝ := Sum.elim f f
  have hfun : (fun s : affinePosRealRoots ⊕ affinePosRealRoots ↦
      g / lorentzForm (signedPosEquiv s : Fin 6 → ℝ) q ^ 2) = fsum := by
    ext s; dsimp only [signedPosEquiv, Equiv.ofBijective_apply, fsum, f]
    cases s with
    | inl α => rfl
    | inr α =>
      change g / lorentzForm (-α.1) q ^ 2 = g / lorentzForm α.1 q ^ 2
      rw [map_neg, LinearMap.neg_apply, neg_sq]
  rw [hfun]
  by_cases hs : Summable f
  · have hsum : ∑' s, fsum s = (∑' α, f α) + (∑' α, f α) :=
      hs.tsum_sum (f := fsum) hs
    rw [hsum]; change (∑' α, f α) + (∑' α, f α) = 2 * ∑' α, f α; ring
  · have hns : ¬ Summable fsum := fun h ↦ hs (h.comp_injective Sum.inl_injective)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, mul_zero]

/-- Whenever `q 5 ≠ 0`, the root-string series potential `calogeroPotentialSeries g q` equals
`affinePosRootPotential g q`. -/
theorem calogeroPotentialSeries_eq_affinePosRootPotential (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) : calogeroPotentialSeries g q = affinePosRootPotential g q := by
  rw [affinePosRootPotential_eq_tsum_rootString g hq6, calogeroPotentialSeries_def]
  exact Finset.sum_congr rfl fun j _ ↦ rootStringPotential_def j g q

/-- On the regular affine locus with `q 5 ≠ 0`, `affinePosRootPotential g q` evaluates in closed
form to `calogeroPotentialTrig g q`. -/
theorem affinePosRootPotential_eq_calogeroPotentialTrig (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    affinePosRootPotential g q = calogeroPotentialTrig g q := by
  rw [← calogeroPotentialSeries_eq_affinePosRootPotential g hq6]
  exact calogeroPotentialSeries_eq_calogeroPotentialTrig g hq6 hreg

/-- Whenever `q 5 ≠ 0`, `affineRealRootPotential g q` equals
`2 * calogeroPotentialSeries g q`. -/
theorem affineRealRootPotential_eq_two_mul_calogeroPotentialSeries (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) : affineRealRootPotential g q = 2 * calogeroPotentialSeries g q := by
  rw [affineRealRootPotential_eq_two_mul_affinePosRootPotential,
    calogeroPotentialSeries_eq_affinePosRootPotential g hq6]

/-- On the regular affine locus with `q 5 ≠ 0`, `affineRealRootPotential g q` equals
`2 * calogeroPotentialTrig g q`. -/
theorem affineRealRootPotential_eq_two_mul_calogeroPotentialTrig (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    affineRealRootPotential g q = 2 * calogeroPotentialTrig g q := by
  rw [affineRealRootPotential_eq_two_mul_affinePosRootPotential,
    affinePosRootPotential_eq_calogeroPotentialTrig g hq6 hreg]

/-- Whenever `q 5 ≠ 0`, the root-string series Hamiltonian `calogeroHamiltonianSeries g p q`
equals `affinePosRootHamiltonian g p q`. -/
theorem calogeroHamiltonianSeries_eq_affinePosRootHamiltonian (g : ℝ) (p : Fin 6 → ℝ)
    {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) :
    calogeroHamiltonianSeries g p q = affinePosRootHamiltonian g p q := by
  rw [calogeroHamiltonianSeries_def, affinePosRootHamiltonian_def, rootSpaceHamiltonian_def,
    ← affinePosRootPotential_def, calogeroPotentialSeries_eq_affinePosRootPotential g hq6]

/-- On the regular affine locus with `q 5 ≠ 0`, `affinePosRootHamiltonian g p q` equals
`calogeroHamiltonianTrig g p q`. -/
theorem affinePosRootHamiltonian_eq_calogeroHamiltonianTrig (g : ℝ) (p : Fin 6 → ℝ)
    {q : Fin 6 → ℝ} (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    affinePosRootHamiltonian g p q = calogeroHamiltonianTrig g p q := by
  rw [affinePosRootHamiltonian_def, rootSpaceHamiltonian_def, ← affinePosRootPotential_def,
    calogeroHamiltonianTrig_def, affinePosRootPotential_eq_calogeroPotentialTrig g hq6 hreg]

end Papers.arxiv_2509_01738
