module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Triple.TwoTransitive
public import Papers.arxiv_2511_01604.IsotropicCone

import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Partition of $\mathbb{P}C$, Diagonal Two-Point Stabilizer, and Orbit Structure

This module formalizes the parametric decomposition of the projective Hermitian quadratic cone
$\mathbb{P}C$, its cardinality $q^3 + 1$, the diagonal matrix structure of the two-point
stabilizer $U(3, q^2)_{[u], [v]}$, and its orbit decomposition on
$\mathbb{P}C \setminus \{[u], [v]\} = \Omega_0 \sqcup \Omega'$ under standard Lean axioms:

1. **Parametric isotropic lines and partition of $\mathbb{P}C$**:
   `ptOmega0 ha0 ha` constructs $[a u + v]$ for $a \in F^\times$ with $a + \sigma(a) = 0$, and
   `ptOmegaPrime hbc` constructs $[b u + v + c w]$ for $b + \sigma(b) + c \sigma(c) = 0$.
   The subsets `omega0 F σ` ($\Omega_0$) and `omegaPrime F σ` ($\Omega'$) together with
   $\{[u], [v]\}$ partition `IsotropicCone F σ` into pairwise disjoint pieces
   (`univ_eq_pair_union_omega0_union_omegaPrime`, `compl_pair_eq_omega0_union_omegaPrime`).
2. **Trace/norm fibers, coset quotients, and cardinalities**:
   Using the surjectivity and fiber sizes of the relative trace and norm maps of a quadratic
   involution on a finite field, we establish $|\Omega_0| = q - 1$ (`natCard_omega0`),
   $|\Omega'| = q(q^2 - 1)$ (`natCard_omegaPrime`), $|\mathbb{P}C| = q^3 + 1$
   (`natCard_isotropicCone`), and compare the $F_0^\times$-coset counts on
   $\{b \in F : b + \sigma(b) \ne 0\}$ ($q$ cosets, `natCard_traceNeZeroCosetQuotient`) and on
   $F^\times$ ($q + 1$ cosets, `natCard_unitsCosetQuotient`).
3. **Two-point stabilizer $U(3, q^2)_{[u], [v]}$ and its orbits on $\Omega_0$ and $\Omega'$**:
   `mem_unitaryTwoPointStab_iff` characterizes `unitaryTwoPointStab F σ` as the subgroup of
   diagonal matrices $\mathrm{diag}(r, \sigma(r)^{-1}, t)$ with $r \ne 0$ and $t \sigma(t) = 1$
   (`diagUnitary`). It acts transitively on $\Omega_0$ (`orbit_unitaryTwoPointStab_eq_omega0`)
   and decomposes $\Omega'$ into $q$ orbits of size $q^2 - 1$ indexed by $F_0^\times$-cosets in
   $F \setminus \ker T$ (`ptOmegaPrime_mem_orbit_iff`, `natCard_orbit_ptOmegaPrime`,
   `natCard_orbits_unitaryTwoPointStab_omegaPrime`), yielding $q + 1$ total orbits on
   $\mathbb{P}C \setminus \{[u], [v]\}$ (`natCard_orbits_ofFixingSubgroup_ptU_ptV`).
-/

public section

namespace Papers.arxiv_2511_01604

open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Parametric Isotropic Lines and Disjoint-Union Partition of $\mathbb{P}C$ -/

section ParametricPartition

private lemma ptU_eq_lineMk (F : Type*) [Field F] (σ : F →+* F) :
    ptU F σ = lineMk (vecU_ne_zero F) (hermitianForm_vecU_vecU σ) := rfl

private lemma ptV_eq_lineMk (F : Type*) [Field F] (σ : F →+* F) :
    ptV F σ = lineMk (vecV_ne_zero F) (hermitianForm_vecV_vecV σ) := rfl

/-- The vector `a • vecU F + vecV F` has `1`-coordinate `1`, hence is nonzero. -/
theorem vecOmega0_ne_zero {F : Type*} [Field F] (a : F) : a • vecU F + vecV F ≠ 0 := by
  intro h; have h1 := congrFun h 1; simp at h1

/-- Isotropy of `a • vecU F + vecV F` when `a + σ a = 0`. -/
theorem hermitianForm_vecOmega0 {F : Type*} [Field F] {σ : F →+* F} {a : F} (ha : a + σ a = 0) :
    hermitianForm σ (a • vecU F + vecV F) (a • vecU F + vecV F) = 0 := by
  simpa [hermitianForm_def] using ha

/-- The vector `b • vecU F + vecV F + c • vecW F` has `1`-coordinate `1`, hence is nonzero. -/
theorem vecOmegaPrime_ne_zero {F : Type*} [Field F] (b c : F) :
    b • vecU F + vecV F + c • vecW F ≠ 0 := by
  intro h; have h1 := congrFun h 1; simp at h1

/-- Isotropy of `b • vecU F + vecV F + c • vecW F` when `b + σ b + c * σ c = 0`. -/
theorem hermitianForm_vecOmegaPrime {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) :
    hermitianForm σ (b • vecU F + vecV F + c • vecW F)
      (b • vecU F + vecV F + c • vecW F) = 0 := by
  simpa [hermitianForm_def] using hbc

/-- Parametric isotropic line `[a u + v]` for `a ≠ 0` satisfying `a + σ a = 0`. -/
def ptOmega0 {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (_ha0 : a ≠ 0) (ha : a + σ a = 0) : IsotropicCone F σ :=
  lineMk (vecOmega0_ne_zero a) (hermitianForm_vecOmega0 ha)

/-- Definitional expansion of `ptOmega0` in terms of `lineMk`. -/
theorem ptOmega0_def {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    ptOmega0 ha0 ha = lineMk (vecOmega0_ne_zero a) (hermitianForm_vecOmega0 ha) := by rfl

/-- Underlying projective line of `ptOmega0 ha0 ha`. -/
@[simp] theorem ptOmega0_val {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    (ptOmega0 ha0 ha).1 = Projectivization.mk F (a • vecU F + vecV F) (vecOmega0_ne_zero a) := by
  rfl

/-- Parametric isotropic line `[b u + v + c w]` for `b + σ b + c * σ c = 0`. -/
def ptOmegaPrime {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) : IsotropicCone F σ :=
  lineMk (vecOmegaPrime_ne_zero b c) (hermitianForm_vecOmegaPrime hbc)

/-- Definitional expansion of `ptOmegaPrime` in terms of `lineMk`. -/
theorem ptOmegaPrime_def {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) :
    ptOmegaPrime hbc = lineMk (vecOmegaPrime_ne_zero b c) (hermitianForm_vecOmegaPrime hbc) := by
  rfl

/-- Underlying projective line of `ptOmegaPrime hbc`. -/
@[simp] theorem ptOmegaPrime_val {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) :
    (ptOmegaPrime hbc).1 =
      Projectivization.mk F (b • vecU F + vecV F + c • vecW F) (vecOmegaPrime_ne_zero b c) := by
  rfl

private lemma ptOmega0_eq_ptOmegaPrime {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (_ha0 : a ≠ 0) (ha : a + σ a = 0) :
    ptOmega0 _ha0 ha = ptOmegaPrime (b := a) (c := 0) (by simpa using ha) := by
  rw [ptOmega0_def, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
  exact ⟨1, by simp⟩

private lemma ptV_eq_ptOmegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    ptV F σ = ptOmegaPrime (b := (0 : F)) (c := 0) (by simp) := by
  rw [ptV_eq_lineMk, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
  exact ⟨1, by simp⟩

/-- Parametric uniqueness for `ptOmegaPrime`: `[b u + v + c w] = [b' u + v + c' w]` iff
`b = b' ∧ c = c'`. -/
@[simp] theorem ptOmegaPrime_eq_ptOmegaPrime_iff {F : Type*} [Field F] {σ : F →+* F}
    {b c b' c' : F} (hbc : b + σ b + c * σ c = 0) (hbc' : b' + σ b' + c' * σ c' = 0) :
    ptOmegaPrime hbc = ptOmegaPrime hbc' ↔ b = b' ∧ c = c' := by
  rw [ptOmegaPrime_def, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨hb, hc⟩ ↦ ⟨1, by subst hb; subst hc; simp⟩⟩
  have hd1 : d = 1 := by simpa using congrFun hd 1
  exact ⟨by simpa [hd1] using (congrFun hd 0).symm,
    by simpa [hd1] using (congrFun hd 2).symm⟩

/-- Parametric uniqueness for `ptOmega0`: `[a u + v] = [a' u + v]` iff `a = a'`. -/
@[simp] theorem ptOmega0_eq_ptOmega0_iff {F : Type*} [Field F] {σ : F →+* F} {a a' : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (ha0' : a' ≠ 0) (ha' : a' + σ a' = 0) :
    ptOmega0 ha0 ha = ptOmega0 ha0' ha' ↔ a = a' := by
  simp [ptOmega0_eq_ptOmegaPrime ha0 ha, ptOmega0_eq_ptOmegaPrime ha0' ha']

/-- Every point `ptOmegaPrime hbc` is distinct from `[u]`. -/
theorem ptOmegaPrime_ne_ptU {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) : ptOmegaPrime hbc ≠ ptU F σ := by
  rw [ptOmegaPrime_def, ptU_eq_lineMk, ne_eq, lineMk_eq_lineMk_iff']
  rintro ⟨d, hd⟩; have h1 := congrFun hd 1; simp at h1

/-- Every point `ptOmega0 ha0 ha` is distinct from `[u]`. -/
theorem ptOmega0_ne_ptU {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) : ptOmega0 ha0 ha ≠ ptU F σ := by
  rw [ptOmega0_eq_ptOmegaPrime ha0 ha]; exact ptOmegaPrime_ne_ptU _

/-- `ptOmegaPrime hbc` equals `[v]` if and only if `b = 0` and `c = 0`. -/
@[simp] theorem ptOmegaPrime_eq_ptV_iff {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) : ptOmegaPrime hbc = ptV F σ ↔ b = 0 ∧ c = 0 := by
  rw [ptV_eq_ptOmegaPrime F σ, ptOmegaPrime_eq_ptOmegaPrime_iff]

/-- Every point `ptOmega0 ha0 ha` is distinct from `[v]`. -/
theorem ptOmega0_ne_ptV {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) : ptOmega0 ha0 ha ≠ ptV F σ := by
  rw [ptOmega0_eq_ptOmegaPrime ha0 ha, ne_eq, ptOmegaPrime_eq_ptV_iff]; exact fun h ↦ ha0 h.1

/-- When `b + σ b ≠ 0`, `ptOmegaPrime hbc` is distinct from `[v]`. -/
theorem ptOmegaPrime_ne_ptV {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) : ptOmegaPrime hbc ≠ ptV F σ := by
  rw [ne_eq, ptOmegaPrime_eq_ptV_iff]; rintro ⟨rfl, _⟩; simp at hb

/-- `ptOmegaPrime hbc` equals `ptOmega0 ha0 ha` if and only if `b = a` and `c = 0`. -/
@[simp] theorem ptOmegaPrime_eq_ptOmega0_iff {F : Type*} [Field F] {σ : F →+* F} {a b c : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (hbc : b + σ b + c * σ c = 0) :
    ptOmegaPrime hbc = ptOmega0 ha0 ha ↔ b = a ∧ c = 0 := by
  rw [ptOmega0_eq_ptOmegaPrime ha0 ha, ptOmegaPrime_eq_ptOmegaPrime_iff]

/-- When `b + σ b ≠ 0`, `ptOmegaPrime hbc` is distinct from every `ptOmega0 ha0 ha`. -/
theorem ptOmegaPrime_ne_ptOmega0 {F : Type*} [Field F] {σ : F →+* F} {a b c : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) :
    ptOmegaPrime hbc ≠ ptOmega0 ha0 ha := by
  rw [ne_eq, ptOmegaPrime_eq_ptOmega0_iff]; rintro ⟨rfl, _⟩; exact hb ha

/-- The subset $\Omega_0 = \{[a u + v] \in \mathbb{P}C : a \in F^\times,\; a + \sigma(a) = 0\}$.
-/
def omega0 (F : Type*) [Field F] (σ : F →+* F) : Set (IsotropicCone F σ) :=
  {p | ∃ (a : F) (ha0 : a ≠ 0) (ha : a + σ a = 0), p = ptOmega0 ha0 ha}

/-- Definitional characterization of `omega0`. -/
theorem omega0_def (F : Type*) [Field F] (σ : F →+* F) :
    omega0 F σ = {p | ∃ (a : F) (ha0 : a ≠ 0) (ha : a + σ a = 0), p = ptOmega0 ha0 ha} := by rfl

/-- Membership in `omega0 F σ`. -/
@[simp, grind =] theorem mem_omega0_iff {F : Type*} [Field F] {σ : F →+* F}
    {p : IsotropicCone F σ} :
    p ∈ omega0 F σ ↔ ∃ (a : F) (ha0 : a ≠ 0) (ha : a + σ a = 0), p = ptOmega0 ha0 ha := by rfl

/-- Every `ptOmega0 ha0 ha` belongs to `omega0 F σ`. -/
theorem ptOmega0_mem_omega0 {F : Type*} [Field F] {σ : F →+* F} {a : F}
    (ha0 : a ≠ 0) (ha : a + σ a = 0) : ptOmega0 ha0 ha ∈ omega0 F σ := ⟨a, ha0, ha, rfl⟩

/-- `[u]` does not belong to `omega0 F σ`. -/
theorem ptU_notMem_omega0 (F : Type*) [Field F] (σ : F →+* F) : ptU F σ ∉ omega0 F σ := by
  rintro ⟨a, ha0, ha, heq⟩; exact ptOmega0_ne_ptU ha0 ha heq.symm

/-- `[v]` does not belong to `omega0 F σ`. -/
theorem ptV_notMem_omega0 (F : Type*) [Field F] (σ : F →+* F) : ptV F σ ∉ omega0 F σ := by
  rintro ⟨a, ha0, ha, heq⟩; exact ptOmega0_ne_ptV ha0 ha heq.symm

/-- The subset $\Omega'$ of isotropic lines $[b u + v + c w]$ with
$b + \sigma(b) + c \sigma(c) = 0$ and $b + \sigma(b) \ne 0$. -/
def omegaPrime (F : Type*) [Field F] (σ : F →+* F) : Set (IsotropicCone F σ) :=
  {p | ∃ (b c : F) (_ : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0), p = ptOmegaPrime hbc}

/-- Definitional characterization of `omegaPrime`. -/
theorem omegaPrime_def (F : Type*) [Field F] (σ : F →+* F) :
    omegaPrime F σ =
      {p | ∃ (b c : F) (_ : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0),
        p = ptOmegaPrime hbc} := by rfl

/-- Membership in `omegaPrime F σ`. -/
@[simp, grind =] theorem mem_omegaPrime_iff {F : Type*} [Field F] {σ : F →+* F}
    {p : IsotropicCone F σ} :
    p ∈ omegaPrime F σ ↔
      ∃ (b c : F) (_ : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0), p = ptOmegaPrime hbc := by rfl

/-- `ptOmegaPrime hbc` belongs to `omegaPrime F σ` if and only if `b + σ b ≠ 0`. -/
theorem ptOmegaPrime_mem_omegaPrime_iff {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hbc : b + σ b + c * σ c = 0) : ptOmegaPrime hbc ∈ omegaPrime F σ ↔ b + σ b ≠ 0 := by
  refine ⟨fun ⟨b', c', hb', hbc', heq⟩ ↦ ?_, fun hb ↦ ⟨b, c, hb, hbc, rfl⟩⟩
  obtain ⟨rfl, _⟩ := (ptOmegaPrime_eq_ptOmegaPrime_iff hbc hbc').mp heq; exact hb'

/-- `ptOmegaPrime hbc` belongs to `omegaPrime F σ` whenever `b + σ b ≠ 0`. -/
theorem ptOmegaPrime_mem_omegaPrime {F : Type*} [Field F] {σ : F →+* F} {b c : F}
    (hb : b + σ b ≠ 0) (hbc : b + σ b + c * σ c = 0) : ptOmegaPrime hbc ∈ omegaPrime F σ :=
  ⟨b, c, hb, hbc, rfl⟩

/-- `[u]` does not belong to `omegaPrime F σ`. -/
theorem ptU_notMem_omegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    ptU F σ ∉ omegaPrime F σ := by
  rintro ⟨b, c, _, hbc, heq⟩; exact ptOmegaPrime_ne_ptU hbc heq.symm

/-- `[v]` does not belong to `omegaPrime F σ`. -/
theorem ptV_notMem_omegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    ptV F σ ∉ omegaPrime F σ := by
  rintro ⟨b, c, hb, hbc, heq⟩; exact ptOmegaPrime_ne_ptV hb hbc heq.symm

/-- `{[u], [v]}` and `omega0 F σ` are disjoint. -/
theorem disjoint_pair_omega0 (F : Type*) [Field F] (σ : F →+* F) :
    Disjoint ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ)) (omega0 F σ) := by
  rw [Set.disjoint_left]; rintro p (rfl | rfl)
  · exact ptU_notMem_omega0 F σ
  · exact ptV_notMem_omega0 F σ

/-- `{[u], [v]}` and `omegaPrime F σ` are disjoint. -/
theorem disjoint_pair_omegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    Disjoint ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ)) (omegaPrime F σ) := by
  rw [Set.disjoint_left]; rintro p (rfl | rfl)
  · exact ptU_notMem_omegaPrime F σ
  · exact ptV_notMem_omegaPrime F σ

/-- `omega0 F σ` and `omegaPrime F σ` are disjoint. -/
theorem disjoint_omega0_omegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    Disjoint (omega0 F σ) (omegaPrime F σ) := by
  rw [Set.disjoint_left]; rintro p ⟨a, ha0, ha, rfl⟩ ⟨b, c, hb, hbc, heq⟩
  exact ptOmegaPrime_ne_ptOmega0 ha0 ha hb hbc heq.symm

/-- Every point of `IsotropicCone F σ` lies in `{[u], [v]}`, `omega0 F σ`, or `omegaPrime F σ`. -/
theorem univ_eq_pair_union_omega0_union_omegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    (Set.univ : Set (IsotropicCone F σ)) =
      {ptU F σ, ptV F σ} ∪ omega0 F σ ∪ omegaPrime F σ := by
  ext p; refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ p⟩
  induction p using IsotropicCone.ind with | h x hx hiso =>
  by_cases hx1 : x 1 = 0
  · have hx2 : x 2 = 0 := by
      have h := hiso
      simp only [hermitianForm_def, hx1, map_zero, mul_zero, zero_mul, add_zero, zero_add,
        mul_eq_zero, map_eq_zero_iff σ σ.injective, or_self] at h
      exact h
    have hptU : lineMk hx hiso = ptU F σ := by
      rw [ptU_eq_lineMk, lineMk_eq_lineMk_iff']
      exact ⟨x 0, by ext i; fin_cases i <;> simp [hx1, hx2]⟩
    exact Or.inl (Or.inl (Set.mem_insert_iff.mpr (Or.inl hptU)))
  · let b : F := (x 1)⁻¹ * x 0
    let c : F := (x 1)⁻¹ * x 2
    let y : Fin 3 → F := b • vecU F + vecV F + c • vecW F
    have hy_eq : (x 1)⁻¹ • x = y := by ext i; fin_cases i <;> simp [y, b, c, inv_mul_cancel₀ hx1]
    have hbc : b + σ b + c * σ c = 0 := by
      have hy_iso : hermitianForm σ y y = 0 := by
        rw [← hy_eq, hermitianForm_smul_left, hermitianForm_smul_right, hiso, mul_zero, mul_zero]
      simpa [y, hermitianForm_def] using hy_iso
    have hpt : lineMk hx hiso = ptOmegaPrime hbc := by
      rw [ptOmegaPrime_def, lineMk_eq_lineMk_iff']
      exact ⟨x 1, by change x 1 • y = x; rw [← hy_eq, smul_inv_smul₀ hx1]⟩
    by_cases hb : b + σ b = 0
    · have hc0 : c = 0 := by
        have hc_norm : c * σ c = 0 := by linear_combination hbc - hb
        simpa [mul_eq_zero, map_eq_zero_iff σ σ.injective] using hc_norm
      by_cases hb0 : b = 0
      · exact Or.inl (Or.inl (Set.mem_insert_of_mem _
          (hpt.trans ((ptOmegaPrime_eq_ptV_iff hbc).mpr ⟨hb0, hc0⟩))))
      · exact Or.inl (Or.inr
          (hpt.trans ((ptOmegaPrime_eq_ptOmega0_iff hb0 hb hbc).mpr ⟨rfl, hc0⟩) ▸
            ptOmega0_mem_omega0 hb0 hb))
    · exact Or.inr (hpt ▸ ptOmegaPrime_mem_omegaPrime hb hbc)

/-- Complement of `{[u], [v]}` in `IsotropicCone F σ` equals `omega0 F σ ∪ omegaPrime F σ`. -/
theorem compl_pair_eq_omega0_union_omegaPrime (F : Type*) [Field F] (σ : F →+* F) :
    ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ))ᶜ = omega0 F σ ∪ omegaPrime F σ := by
  ext p; constructor
  · intro hp
    have huniv : p ∈ ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ)) ∪
        omega0 F σ ∪ omegaPrime F σ := by
      rw [← univ_eq_pair_union_omega0_union_omegaPrime F σ]; exact Set.mem_univ p
    rcases huniv with (hpair | h0) | hprime
    · exact absurd hpair hp
    · exact Or.inl h0
    · exact Or.inr hprime
  · rintro (h0 | hprime) hp
    · exact (disjoint_pair_omega0 F σ).le_bot ⟨hp, h0⟩
    · exact (disjoint_pair_omegaPrime F σ).le_bot ⟨hp, hprime⟩

/-- Membership in `SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ) {[u], [v]}` holds iff the
point lies in `omega0 F σ ∪ omegaPrime F σ`. -/
theorem mem_ofFixingSubgroup_ptU_ptV_iff {F : Type*} [Field F] {σ : F →+* F}
    {p : IsotropicCone F σ} :
    p ∈ SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ)
        ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ)) ↔
      p ∈ omega0 F σ ∪ omegaPrime F σ := by
  rw [SubMulAction.mem_ofFixingSubgroup_iff, ← Set.mem_compl_iff,
    compl_pair_eq_omega0_union_omegaPrime]

end ParametricPartition

/-! ### 2. Trace/Norm Fiber Counts, Cardinality of $\mathbb{P}C$, and $F_0^\times$-Coset Counts -/

section CardinalitiesAndCosets

/-- Any `b : F` with `b + σ b ≠ 0` is nonzero. -/
theorem ne_zero_of_add_map_ne_zero {F : Type*} [Field F] {σ : F →+* F} {b : F}
    (hb : b + σ b ≠ 0) : b ≠ 0 := by rintro rfl; simp at hb

/-- Identification $F \setminus \ker T = \{b \in F^\times : b + \sigma(b) \ne 0\}$. -/
theorem ne_zero_and_add_map_ne_zero_iff {F : Type*} [Field F] {σ : F →+* F} {b : F} :
    b ≠ 0 ∧ b + σ b ≠ 0 ↔ b + σ b ≠ 0 :=
  ⟨And.right, fun hb ↦ ⟨ne_zero_of_add_map_ne_zero hb, hb⟩⟩

/-- Lying in the same $F_0^\times$-coset preserves nonvanishing of `b + σ b`. -/
theorem add_map_ne_zero_iff_of_sameF0Coset {F : Type*} [Field F] {σ : F →+* F} {b₁ b₂ : F}
    (h : sameF0Coset σ b₁ b₂) : b₁ + σ b₁ ≠ 0 ↔ b₂ + σ b₂ ≠ 0 := by
  rcases h with ⟨r, ⟨hr0, hσr⟩, rfl⟩
  rw [show r * b₂ + σ (r * b₂) = r * (b₂ + σ b₂) by rw [map_mul, hσr]; ring,
    mul_ne_zero_iff, and_iff_right hr0]

/-- Any nontrivial field involution admits a nonzero trace-zero element `a + σ a = 0`. -/
theorem exists_ne_zero_add_map_eq_zero {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id F) :
    ∃ a : F, a ≠ 0 ∧ a + σ a = 0 := by
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hne
  refine ⟨θ - σ θ, sub_ne_zero.mpr fun h ↦ hθ (RingHom.mem_eqLocusField.mpr h.symm), ?_⟩
  rw [map_sub, hσ θ]; ring

private noncomputable def omega0ParamA {F : Type*} [Field F] {σ : F →+* F} (p : omega0 F σ) : F :=
  p.2.choose

private lemma omega0ParamA_ne_zero {F : Type*} [Field F] {σ : F →+* F} (p : omega0 F σ) :
    omega0ParamA p ≠ 0 := p.2.choose_spec.choose

private lemma omega0ParamA_tr {F : Type*} [Field F] {σ : F →+* F} (p : omega0 F σ) :
    omega0ParamA p + σ (omega0ParamA p) = 0 := p.2.choose_spec.choose_spec.choose

private lemma ptOmega0_omega0ParamA {F : Type*} [Field F] {σ : F →+* F} (p : omega0 F σ) :
    ptOmega0 (omega0ParamA_ne_zero p) (omega0ParamA_tr p) = p.1 :=
  p.2.choose_spec.choose_spec.choose_spec.symm

private noncomputable def omegaPrimeParamB {F : Type*} [Field F] {σ : F →+* F}
    (p : omegaPrime F σ) : F := p.2.choose

private noncomputable def omegaPrimeParamC {F : Type*} [Field F] {σ : F →+* F}
    (p : omegaPrime F σ) : F := p.2.choose_spec.choose

private lemma omegaPrimeParamB_tr {F : Type*} [Field F] {σ : F →+* F} (p : omegaPrime F σ) :
    omegaPrimeParamB p + σ (omegaPrimeParamB p) ≠ 0 := p.2.choose_spec.choose_spec.choose

private lemma omegaPrimeParam_rel {F : Type*} [Field F] {σ : F →+* F} (p : omegaPrime F σ) :
    omegaPrimeParamB p + σ (omegaPrimeParamB p) +
      omegaPrimeParamC p * σ (omegaPrimeParamC p) = 0 :=
  p.2.choose_spec.choose_spec.choose_spec.choose

private lemma ptOmegaPrime_omegaPrimeParam {F : Type*} [Field F] {σ : F →+* F}
    (p : omegaPrime F σ) : ptOmegaPrime (omegaPrimeParam_rel p) = p.1 :=
  p.2.choose_spec.choose_spec.choose_spec.choose_spec.symm

/-- Equivalence between `{a : F // a ≠ 0 ∧ a + σ a = 0}` and `omega0 F σ` via `ptOmega0`. -/
noncomputable def omega0Equiv (F : Type*) [Field F] (σ : F →+* F) :
    {a : F // a ≠ 0 ∧ a + σ a = 0} ≃ omega0 F σ where
  toFun a := ⟨ptOmega0 a.2.1 a.2.2, ptOmega0_mem_omega0 a.2.1 a.2.2⟩
  invFun p := ⟨omega0ParamA p, omega0ParamA_ne_zero p, omega0ParamA_tr p⟩
  left_inv a := Subtype.ext <| (ptOmega0_eq_ptOmega0_iff _ _ a.2.1 a.2.2).mp
    (ptOmega0_omega0ParamA ⟨ptOmega0 a.2.1 a.2.2, ptOmega0_mem_omega0 a.2.1 a.2.2⟩)
  right_inv p := Subtype.ext (ptOmega0_omega0ParamA p)

/-- Equivalence between `(b, c)` parameters with `b + σ b ≠ 0` and `b + σ b + c * σ c = 0` and
the subset `omegaPrime F σ`. -/
noncomputable def omegaPrimeEquiv (F : Type*) [Field F] (σ : F →+* F) :
    (Σ b : {b : F // b + σ b ≠ 0}, {c : F // b.1 + σ b.1 + c * σ c = 0}) ≃ omegaPrime F σ where
  toFun bc := ⟨ptOmegaPrime bc.2.2, ptOmegaPrime_mem_omegaPrime bc.1.2 bc.2.2⟩
  invFun p :=
    ⟨⟨omegaPrimeParamB p, omegaPrimeParamB_tr p⟩, ⟨omegaPrimeParamC p, omegaPrimeParam_rel p⟩⟩
  left_inv := fun ⟨⟨b, hb⟩, ⟨c, hbc⟩⟩ ↦ by
    have hp := ptOmegaPrime_omegaPrimeParam ⟨ptOmegaPrime hbc, ptOmegaPrime_mem_omegaPrime hb hbc⟩
    obtain ⟨hb_eq, hc_eq⟩ := (ptOmegaPrime_eq_ptOmegaPrime_iff _ hbc).mp hp
    ext <;> [exact hb_eq; exact hc_eq]
  right_inv p := Subtype.ext (ptOmegaPrime_omegaPrimeParam p)

/-- Setoid on `F` given by the multiplicative $F_0^\times$-coset relation `sameF0Coset σ`. -/
def sameF0CosetSetoid (F : Type*) [Field F] (σ : F →+* F) : Setoid F :=
  ⟨sameF0Coset σ, sameF0Coset_equivalence σ⟩

/-- Definitional relation of `sameF0CosetSetoid`. -/
@[simp] theorem sameF0CosetSetoid_rel {F : Type*} [Field F] {σ : F →+* F} {x y : F} :
    (sameF0CosetSetoid F σ).r x y ↔ sameF0Coset σ x y := by rfl

/-- Restriction of `sameF0Coset σ` to `{b : F // b + σ b ≠ 0}` ($F \setminus \ker T$). -/
def traceNeZeroCosetSetoid (F : Type*) [Field F] (σ : F →+* F) :
    Setoid {b : F // b + σ b ≠ 0} :=
  Setoid.comap Subtype.val (sameF0CosetSetoid F σ)

/-- Definitional relation of `traceNeZeroCosetSetoid`. -/
@[simp] theorem traceNeZeroCosetSetoid_rel {F : Type*} [Field F] {σ : F →+* F}
    {x y : {b : F // b + σ b ≠ 0}} :
    (traceNeZeroCosetSetoid F σ).r x y ↔ sameF0Coset σ x.1 y.1 := by rfl

/-- Quotient of `{b : F // b + σ b ≠ 0}` by the multiplicative action of $F_0^\times$. -/
abbrev TraceNeZeroCosetQuotient (F : Type*) [Field F] (σ : F →+* F) : Type _ :=
  Quotient (traceNeZeroCosetSetoid F σ)

/-- Equality of coset classes in `TraceNeZeroCosetQuotient F σ` via `sameF0Coset σ`. -/
theorem traceNeZeroCosetQuotient_mk_eq_iff {F : Type*} [Field F] {σ : F →+* F}
    {x y : {b : F // b + σ b ≠ 0}} :
    Quotient.mk (traceNeZeroCosetSetoid F σ) x = Quotient.mk (traceNeZeroCosetSetoid F σ) y ↔
      sameF0Coset σ x.1 y.1 := Quotient.eq

/-- Restriction of `sameF0Coset σ` to `{x : F // x ≠ 0}` ($F^\times$). -/
def unitsCosetSetoid (F : Type*) [Field F] (σ : F →+* F) : Setoid {x : F // x ≠ 0} :=
  Setoid.comap Subtype.val (sameF0CosetSetoid F σ)

/-- Definitional relation of `unitsCosetSetoid`. -/
@[simp] theorem unitsCosetSetoid_rel {F : Type*} [Field F] {σ : F →+* F}
    {x y : {x : F // x ≠ 0}} :
    (unitsCosetSetoid F σ).r x y ↔ sameF0Coset σ x.1 y.1 := by rfl

/-- Quotient of `{x : F // x ≠ 0}` by the multiplicative action of $F_0^\times$
($F^\times / F_0^\times$). -/
abbrev UnitsCosetQuotient (F : Type*) [Field F] (σ : F →+* F) : Type _ :=
  Quotient (unitsCosetSetoid F σ)

/-- Equality of coset classes in `UnitsCosetQuotient F σ` via `sameF0Coset σ`. -/
theorem unitsCosetQuotient_mk_eq_iff {F : Type*} [Field F] {σ : F →+* F}
    {x y : {x : F // x ≠ 0}} :
    Quotient.mk (unitsCosetSetoid F σ) x = Quotient.mk (unitsCosetSetoid F σ) y ↔
      sameF0Coset σ x.1 y.1 := Quotient.eq

private lemma natCard_subtype_ne {α : Type*} [Finite α] (a₀ : α) :
    Nat.card {a : α // a ≠ a₀} = Nat.card α - 1 := by
  classical
  have heq : Nat.card α = 1 + Nat.card {a : α // a ≠ a₀} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun a : α ↦ a = a₀)), Nat.card_sum]
    have _ : Unique {a : α // a = a₀} := ⟨⟨a₀, rfl⟩, fun ⟨_, ha⟩ ↦ Subtype.ext ha⟩
    rw [Nat.card_unique]
  omega

private def quotientSigmaFiberEquiv {α : Type*} (s : Setoid α) :
    (Σ q : Quotient s, {x : α // Quotient.mk s x = q}) ≃ α :=
  ⟨fun qx ↦ qx.2.1, fun x ↦ ⟨Quotient.mk s x, ⟨x, rfl⟩⟩, fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, fun _ ↦ rfl⟩

section FiniteFieldCounts

variable (F : Type*) [Field F] [Finite F] (σ : F →+* F) [hσ : FiniteField.IsQuadraticInvolution σ]

/-- Every `b : F` admits at least one `c : F` solving `b + σ b + c * σ c = 0`. -/
theorem exists_add_map_add_mul_map_eq_zero (b : F) : ∃ c : F, b + σ b + c * σ c = 0 := by
  have hmem : -(b + σ b) ∈ σ.eqLocusField (RingHom.id F) := by
    rw [RingHom.mem_eqLocusField, map_neg, map_add, hσ.involutive b, RingHom.id_apply, add_comm]
  obtain ⟨c, hc⟩ :=
    FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := σ) ⟨-(b + σ b), hmem⟩
  have hval : c * σ c = -(b + σ b) := by
    simpa [RingHom.coe_relNorm_apply] using congrArg Subtype.val hc
  exact ⟨c, by linear_combination hval⟩

/-- There exists a nonzero element `a : F` with `a + σ a = 0`. -/
theorem exists_ne_zero_traceZero : ∃ a : F, a ≠ 0 ∧ a + σ a = 0 :=
  exists_ne_zero_add_map_eq_zero hσ.involutive hσ.ne_id

/-- `omega0 F σ` is nonempty over a finite field with quadratic involution `σ`. -/
theorem omega0_nonempty : (omega0 F σ).Nonempty := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_traceZero F σ
  exact ⟨ptOmega0 ha0 ha, ptOmega0_mem_omega0 ha0 ha⟩

omit hσ in
/-- Cardinality of $F_0^\times$: `Nat.card {r : F // inF0Units σ r} = q - 1`. -/
theorem natCard_inF0Units : Nat.card {r : F // inF0Units σ r} = qParam F σ - 1 := by
  have e : {r : F // inF0Units σ r} ≃ {x : fixedSubfield F σ // x ≠ 0} :=
    ⟨fun ⟨r, hr0, hσr⟩ ↦
      ⟨⟨r, mem_fixedSubfield_iff.mpr hσr⟩, fun h0 ↦ hr0 (congrArg Subtype.val h0)⟩,
     fun ⟨⟨r, hr⟩, hr0⟩ ↦ ⟨r, fun h0 ↦ hr0 (Subtype.ext h0), mem_fixedSubfield_iff.mp hr⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, natCard_subtype_ne 0, ← qParam_def]

/-- Cardinality of $F^\times$: `Nat.card {x : F // x ≠ 0} = q^2 - 1`. -/
theorem natCard_ne_zero : Nat.card {x : F // x ≠ 0} = qParam F σ ^ 2 - 1 := by
  rw [natCard_subtype_ne (0 : F), natCard_eq_qParam_sq (σ := σ)]

/-- Cardinality of the norm-$1$ torus $\{t \in F : t \sigma(t) = 1\}$ equals $q + 1$. -/
theorem natCard_normOne : Nat.card {t : F // t * σ t = 1} = qParam F σ + 1 := by
  have hiff (t : F) : t * σ t = 1 ↔ σ.relNorm hσ.involutive t = 1 := by
    rw [Subtype.ext_iff, RingHom.coe_relNorm_apply, OneMemClass.coe_one]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
    FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero (σ := σ) one_ne_zero,
    ← fixedSubfield_def, ← qParam_def]

/-- Cardinality of $\ker T = \{a \in F : a + \sigma(a) = 0\}$ equals $q$. -/
theorem natCard_traceZero : Nat.card {a : F // a + σ a = 0} = qParam F σ := by
  have hiff (a : F) : a + σ a = 0 ↔ σ.relTrace hσ.involutive a = 0 := by
    rw [Subtype.ext_iff, RingHom.coe_relTrace_apply, ZeroMemClass.coe_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
    FiniteField.IsQuadraticInvolution.natCard_relTrace_fiber (σ := σ) 0,
    ← fixedSubfield_def, ← qParam_def]

/-- Cardinality of $\ker T \setminus \{0\} = \{a \in F : a \ne 0 \land a + \sigma(a) = 0\}$
equals $q - 1$. -/
theorem natCard_traceZero_ne_zero :
    Nat.card {a : F // a ≠ 0 ∧ a + σ a = 0} = qParam F σ - 1 := by
  have e : {a : F // a ≠ 0 ∧ a + σ a = 0} ≃
      {x : {a : F // a + σ a = 0} // x ≠ ⟨0, by simp⟩} :=
    ⟨fun ⟨a, ha0, ha⟩ ↦ ⟨⟨a, ha⟩, fun h ↦ ha0 (congrArg Subtype.val h)⟩,
     fun ⟨⟨a, ha⟩, hne⟩ ↦ ⟨a, fun h0 ↦ hne (Subtype.ext h0), ha⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, natCard_subtype_ne, natCard_traceZero F σ]

/-- Cardinality of $\Omega_0$ equals $q - 1$. -/
theorem natCard_omega0 : Nat.card (omega0 F σ) = qParam F σ - 1 := by
  rw [← Nat.card_congr (omega0Equiv F σ), natCard_traceZero_ne_zero F σ]

/-- Cardinality of $F \setminus \ker T = \{b \in F : b + \sigma(b) \ne 0\}$ equals $q^2 - q$. -/
theorem natCard_traceNeZero :
    Nat.card {b : F // b + σ b ≠ 0} = qParam F σ ^ 2 - qParam F σ := by
  classical
  have hsum : Nat.card F =
      Nat.card {b : F // b + σ b = 0} + Nat.card {b : F // b + σ b ≠ 0} := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun b : F ↦ b + σ b = 0)), Nat.card_sum]
  rw [natCard_eq_qParam_sq (σ := σ), natCard_traceZero F σ] at hsum; omega

variable {F σ} in
/-- For any `b : F` with `b + σ b ≠ 0`, there are `q + 1` elements `c : F` satisfying
`b + σ b + c * σ c = 0`. -/
theorem natCard_norm_eq_neg_trace {b : F} (hb : b + σ b ≠ 0) :
    Nat.card {c : F // b + σ b + c * σ c = 0} = qParam F σ + 1 := by
  let t₀ : σ.eqLocusField (RingHom.id F) := -σ.relTrace hσ.involutive b
  have ht₀ : t₀ ≠ 0 := by
    intro h0; apply hb
    have hval : -(b + σ b) = 0 := by
      simpa only [t₀, NegMemClass.coe_neg, RingHom.coe_relTrace_apply, ZeroMemClass.coe_zero]
        using congrArg Subtype.val h0
    linear_combination -hval
  have hiff (c : F) : b + σ b + c * σ c = 0 ↔ σ.relNorm hσ.involutive c = t₀ := by
    rw [Subtype.ext_iff, RingHom.coe_relNorm_apply, NegMemClass.coe_neg,
      RingHom.coe_relTrace_apply]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
    FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero (σ := σ) ht₀,
    ← fixedSubfield_def, ← qParam_def]

/-- Cardinality of $\Omega'$ equals $q(q^2 - 1)$. -/
theorem natCard_omegaPrime : Nat.card (omegaPrime F σ) = qParam F σ * (qParam F σ ^ 2 - 1) := by
  rw [← Nat.card_congr (omegaPrimeEquiv F σ),
    Nat.card_sigma_of_forall_card_eq (fun b ↦ natCard_norm_eq_neg_trace b.2),
    natCard_traceNeZero F σ]
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  zify [hq.le, show 1 ≤ qParam F σ ^ 2 by nlinarith,
    show qParam F σ ≤ qParam F σ ^ 2 by nlinarith]
  ring

/-- `omegaPrime F σ` is nonempty over a finite field with quadratic involution `σ`. -/
theorem omegaPrime_nonempty : (omegaPrime F σ).Nonempty := by
  by_contra! hemp
  have h0 : Nat.card (omegaPrime F σ) = 0 := by simp [hemp]
  rw [natCard_omegaPrime F σ] at h0
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  have hsq : 1 < qParam F σ ^ 2 := by nlinarith
  have hpos : 0 < qParam F σ * (qParam F σ ^ 2 - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- Cardinality of the projective Hermitian quadratic cone $\mathbb{P}C$ equals $q^3 + 1$. -/
theorem natCard_isotropicCone : Nat.card (IsotropicCone F σ) = qParam F σ ^ 3 + 1 := by
  classical
  let sPair : Set (IsotropicCone F σ) := {ptU F σ, ptV F σ}
  have huniv : Nat.card (IsotropicCone F σ) =
      Nat.card ↥(sPair ∪ omega0 F σ ∪ omegaPrime F σ) := by
    rw [← univ_eq_pair_union_omega0_union_omegaPrime F σ]
    exact (Nat.card_congr (Equiv.Set.univ (IsotropicCone F σ))).symm
  have hdisj12 : Disjoint sPair (omega0 F σ) := disjoint_pair_omega0 F σ
  have hdisj123 : Disjoint (sPair ∪ omega0 F σ) (omegaPrime F σ) :=
    (disjoint_pair_omegaPrime F σ).union_left (disjoint_omega0_omegaPrime F σ)
  have hpair : Nat.card sPair = 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_pair (ptU_ne_ptV F σ)]
  rw [huniv, Nat.card_congr (Equiv.Set.union hdisj123), Nat.card_sum,
    Nat.card_congr (Equiv.Set.union hdisj12), Nat.card_sum,
    hpair, natCard_omega0 F σ, natCard_omegaPrime F σ]
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  zify [hq.le, show 1 ≤ qParam F σ ^ 2 by nlinarith]; ring

variable {F σ} in
omit hσ in
/-- Every nonzero $F_0^\times$-coset `{x : F // sameF0Coset σ x y}` (`y ≠ 0`) has size `q - 1`. -/
theorem natCard_sameF0Coset_fiber {y : F} (hy : y ≠ 0) :
    Nat.card {x : F // sameF0Coset σ x y} = qParam F σ - 1 := by
  have e : {r : F // inF0Units σ r} ≃ {x : F // sameF0Coset σ x y} :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r * y, ⟨r, hr, rfl⟩⟩,
     fun ⟨x, hx⟩ ↦ ⟨x / y, (sameF0Coset_iff_div hy).mp hx⟩,
     fun ⟨r, _⟩ ↦ Subtype.ext (mul_div_cancel_right₀ r hy),
     fun ⟨x, _⟩ ↦ Subtype.ext (div_mul_cancel₀ x hy)⟩
  rw [← Nat.card_congr e, natCard_inF0Units F σ]

omit hσ in
private lemma natCard_cosetQuotient_mul {P : F → Prop}
    (hne : ∀ x, P x → x ≠ 0) (hclosed : ∀ {x y}, sameF0Coset σ x y → P y → P x) :
    (qParam F σ - 1) * Nat.card (Quotient (Setoid.comap Subtype.val (sameF0CosetSetoid F σ) :
      Setoid {x : F // P x})) = Nat.card {x : F // P x} := by
  let s : Setoid {x : F // P x} := Setoid.comap Subtype.val (sameF0CosetSetoid F σ)
  have hfib (q : Quotient s) :
      Nat.card {x : {x : F // P x} // Quotient.mk s x = q} = qParam F σ - 1 := by
    induction q using Quotient.inductionOn with | h y₀ =>
    have e : {x : {x : F // P x} // Quotient.mk s x = Quotient.mk s y₀} ≃
        {x : F // sameF0Coset σ x y₀.1} :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, Quotient.exact hx⟩,
       fun ⟨x, hx⟩ ↦ ⟨⟨x, hclosed hx y₀.2⟩, Quotient.sound hx⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, natCard_sameF0Coset_fiber (hne y₀.1 y₀.2)]
  have htot := Nat.card_congr (quotientSigmaFiberEquiv s)
  rw [Nat.card_sigma_of_forall_card_eq hfib] at htot; exact htot

/-- The number of $F_0^\times$-cosets in $\{b \in F : b + \sigma(b) \ne 0\}$ equals $q$. -/
theorem natCard_traceNeZeroCosetQuotient :
    Nat.card (TraceNeZeroCosetQuotient F σ) = qParam F σ := by
  have htot := natCard_cosetQuotient_mul F σ (fun _ hb ↦ ne_zero_of_add_map_ne_zero hb)
    (fun h ↦ (add_map_ne_zero_iff_of_sameF0Coset h).mpr)
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  have hsub : qParam F σ ^ 2 - qParam F σ = (qParam F σ - 1) * qParam F σ := by
    zify [hq.le, show qParam F σ ≤ qParam F σ ^ 2 by nlinarith]; ring
  rw [natCard_traceNeZero F σ, hsub] at htot
  exact Nat.eq_of_mul_eq_mul_left (by omega) htot

/-- The number of $F_0^\times$-cosets in $F^\times$ (`{x : F // x ≠ 0}`) equals $q + 1$. -/
theorem natCard_unitsCosetQuotient : Nat.card (UnitsCosetQuotient F σ) = qParam F σ + 1 := by
  have htot := natCard_cosetQuotient_mul F σ (fun _ hx ↦ hx)
    (fun ⟨r, hr, hEq⟩ hy ↦ hEq ▸ mul_ne_zero hr.1 hy)
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  have hsub : qParam F σ ^ 2 - 1 = (qParam F σ - 1) * (qParam F σ + 1) := by
    zify [hq.le, show 1 ≤ qParam F σ ^ 2 by nlinarith]; ring
  rw [natCard_ne_zero F σ, hsub] at htot
  exact Nat.eq_of_mul_eq_mul_left (by omega) htot

end FiniteFieldCounts

end CardinalitiesAndCosets

/-! ### 3. Two-Point Stabilizer $U(3, q^2)_{[u], [v]}$, Diagonal Form, and Orbit Decomposition -/

section TwoPointStabilizerOrbits

/-- The two-point stabilizer $U(3, q^2)_{[u], [v]}$ of the canonical isotropic pair
`([u], [v])` in `UnitaryGroup3 F σ`. -/
noncomputable abbrev unitaryTwoPointStab (F : Type*) [Field F] (σ : F →+* F) :
    Subgroup (UnitaryGroup3 F σ) :=
  AssociationScheme.Triple.twoPointStab (UnitaryGroup3 F σ) (ptU F σ) (ptV F σ)

/-- Membership in `unitaryTwoPointStab F σ` by fixing `[u]` and `[v]`. -/
theorem mem_unitaryTwoPointStab_iff_smul {F : Type*} [Field F] {σ : F →+* F}
    {g : UnitaryGroup3 F σ} :
    g ∈ unitaryTwoPointStab F σ ↔ g • ptU F σ = ptU F σ ∧ g • ptV F σ = ptV F σ :=
  AssociationScheme.Triple.mem_twoPointStab_iff

private lemma diag_mulVec_vecOmegaPrime {F : Type*} [Field F] {σ : F →+* F} {r t : F}
    (hr : r ≠ 0) (b c : F) :
    Matrix.diagonal ![r, (σ r)⁻¹, t] *ᵥ (b • vecU F + vecV F + c • vecW F) =
      (σ r)⁻¹ • ((r * σ r * b) • vecU F + vecV F + (t * σ r * c) • vecW F) := by
  have hσr : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp

private lemma diag_structure_of_mem_unitaryTwoPointStab {F : Type*} [Field F] {σ : F →+* F}
    {g : UnitaryGroup3 F σ} (hg : g ∈ unitaryTwoPointStab F σ) :
    ∃ r t : F, r ≠ 0 ∧ σ (σ r) = r ∧ t * σ t = 1 ∧
      g.1.1 = Matrix.diagonal ![r, (σ r)⁻¹, t] := by
  obtain ⟨hgu, hgv⟩ := mem_unitaryTwoPointStab_iff_smul.mp hg
  rw [ptU_eq_lineMk, smul_lineMk, lineMk_eq_lineMk_iff] at hgu
  rw [ptV_eq_lineMk, smul_lineMk, lineMk_eq_lineMk_iff] at hgv
  obtain ⟨ru, hru⟩ := hgu; obtain ⟨sv, hsv⟩ := hgv
  let r : F := ru; let s : F := sv
  have hr0 : r ≠ 0 := ru.ne_zero
  have hs0 : s ≠ 0 := sv.ne_zero
  have hgu_vec : g.1.1 *ᵥ vecU F = r • vecU F := by simpa [r, Units.smul_def] using hru.symm
  have hgv_vec : g.1.1 *ᵥ vecV F = s • vecV F := by simpa [s, Units.smul_def] using hsv.symm
  have hunit := mem_unitaryGroup3_iff.mp g.2
  have huv : r * σ s = 1 := by
    have h := hunit (vecU F) (vecV F)
    rwa [hgu_vec, hgv_vec, hermitianForm_smul_left, hermitianForm_smul_right,
      hermitianForm_vecU_vecV, mul_one] at h
  have hvu : s * σ r = 1 := by
    have h := hunit (vecV F) (vecU F)
    rwa [hgv_vec, hgu_vec, hermitianForm_smul_left, hermitianForm_smul_right,
      hermitianForm_vecV_vecU, mul_one] at h
  have hσr0 : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr0
  have hσs0 : σ s ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs0
  have hs_eq : s = (σ r)⁻¹ := eq_inv_of_mul_eq_one_left hvu
  have hσσr : σ (σ r) = r := by
    have h1 : σ s = r⁻¹ := eq_inv_of_mul_eq_one_right huv
    rw [hs_eq, map_inv₀] at h1; exact inv_injective h1
  let w' : Fin 3 → F := g.1.1 *ᵥ vecW F
  have hw1 : w' 1 = 0 := by
    have h := hunit (vecW F) (vecU F)
    change hermitianForm σ w' (g.1.1 *ᵥ vecU F) = hermitianForm σ (vecW F) (vecU F) at h
    rw [hgu_vec, hermitianForm_vecW_vecU, hermitianForm_def] at h
    simp only [Pi.smul_apply, vecU_zero, vecU_one, vecU_two, smul_eq_mul, mul_one, mul_zero,
      map_zero, add_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hσr0
  have hw0 : w' 0 = 0 := by
    have h := hunit (vecW F) (vecV F)
    change hermitianForm σ w' (g.1.1 *ᵥ vecV F) = hermitianForm σ (vecW F) (vecV F) at h
    rw [hgv_vec, hermitianForm_vecW_vecV, hermitianForm_def] at h
    simp only [Pi.smul_apply, vecV_zero, vecV_one, vecV_two, smul_eq_mul, mul_one, mul_zero,
      map_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hσs0
  have hwt : w' 2 * σ (w' 2) = 1 := by
    have h := hunit (vecW F) (vecW F)
    change hermitianForm σ w' w' = hermitianForm σ (vecW F) (vecW F) at h
    rw [hermitianForm_vecW_vecW, hermitianForm_def, hw0, hw1] at h; simpa using h
  refine ⟨r, w' 2, hr0, hσσr, hwt, ?_⟩
  ext i j; fin_cases j
  · have hi := congrFun hgu_vec i
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  · have hi := congrFun hgv_vec i; rw [hs_eq] at hi
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  · have hi : (g.1.1 *ᵥ vecW F) i = w' i := rfl
    fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw1] using hi

/-- `unitaryTwoPointStab F σ` stabilizes `omega0 F σ`. -/
theorem smul_mem_omega0 {F : Type*} [Field F] {σ : F →+* F} {g : UnitaryGroup3 F σ}
    (hg : g ∈ unitaryTwoPointStab F σ) {p : IsotropicCone F σ} (hp : p ∈ omega0 F σ) :
    g • p ∈ omega0 F σ := by
  obtain ⟨r, t, hr0, hσσr, _, hmat⟩ := diag_structure_of_mem_unitaryTwoPointStab hg
  obtain ⟨a, ha0, ha, rfl⟩ := hp
  have hσr0 : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr0
  have ha'0 : r * σ r * a ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hσr0) ha0
  have ha' : r * σ r * a + σ (r * σ r * a) = 0 := by
    rw [map_mul, map_mul, hσσr]; linear_combination r * σ r * ha
  refine ⟨r * σ r * a, ha'0, ha', ?_⟩
  rw [ptOmega0_eq_ptOmegaPrime ha0 ha, ptOmega0_eq_ptOmegaPrime ha'0 ha',
    ptOmegaPrime_def, smul_lineMk, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
  exact ⟨(σ r)⁻¹, by simpa [hmat] using (diag_mulVec_vecOmegaPrime hr0 a 0).symm⟩

/-- `unitaryTwoPointStab F σ` stabilizes `omegaPrime F σ`. -/
theorem smul_mem_omegaPrime {F : Type*} [Field F] {σ : F →+* F} {g : UnitaryGroup3 F σ}
    (hg : g ∈ unitaryTwoPointStab F σ) {p : IsotropicCone F σ} (hp : p ∈ omegaPrime F σ) :
    g • p ∈ omegaPrime F σ := by
  obtain ⟨r, t, hr0, hσσr, ht, hmat⟩ := diag_structure_of_mem_unitaryTwoPointStab hg
  obtain ⟨b, c, hb, hbc, rfl⟩ := hp
  have hσr0 : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr0
  let b' : F := r * σ r * b; let c' : F := t * σ r * c
  have hb'_tr : b' + σ b' = r * σ r * (b + σ b) := by
    dsimp [b']; rw [map_mul, map_mul, hσσr]; ring
  have hb' : b' + σ b' ≠ 0 := hb'_tr ▸ mul_ne_zero (mul_ne_zero hr0 hσr0) hb
  have hbc' : b' + σ b' + c' * σ c' = 0 := by
    have hc'_norm : c' * σ c' = r * σ r * (c * σ c) := by
      dsimp [c']; rw [map_mul, map_mul, hσσr]
      calc (t * σ r * c) * (σ t * r * σ c) = (t * σ t) * (r * σ r * (c * σ c)) := by ring
        _ = r * σ r * (c * σ c) := by rw [ht, one_mul]
    rw [hb'_tr, hc'_norm]; linear_combination r * σ r * hbc
  refine ⟨b', c', hb', hbc', ?_⟩
  rw [ptOmegaPrime_def, smul_lineMk, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
  exact ⟨(σ r)⁻¹, by rw [hmat]; exact (diag_mulVec_vecOmegaPrime hr0 b c).symm⟩

/-- Induced scalar action of `unitaryTwoPointStab F σ` on `omega0 F σ`. -/
noncomputable instance (priority := low) instSMul_unitaryTwoPointStab_omega0
    (F : Type*) [Field F] (σ : F →+* F) : SMul (unitaryTwoPointStab F σ) (omega0 F σ) where
  smul g p := ⟨(g : UnitaryGroup3 F σ) • p.1, smul_mem_omega0 g.2 p.2⟩

/-- Evaluative coercion lemma for the action of `unitaryTwoPointStab F σ` on `omega0 F σ`. -/
@[simp] theorem coe_smul_omega0 {F : Type*} [Field F] {σ : F →+* F}
    (g : unitaryTwoPointStab F σ) (p : omega0 F σ) :
    ((g • p : omega0 F σ) : IsotropicCone F σ) =
      (g : UnitaryGroup3 F σ) • (p : IsotropicCone F σ) := by rfl

/-- Induced `MulAction` of `unitaryTwoPointStab F σ` on `omega0 F σ`. -/
noncomputable instance (priority := low) instMulAction_unitaryTwoPointStab_omega0
    (F : Type*) [Field F] (σ : F →+* F) : MulAction (unitaryTwoPointStab F σ) (omega0 F σ) where
  one_smul p := Subtype.ext (one_smul (UnitaryGroup3 F σ) p.1)
  mul_smul g₁ g₂ p :=
    Subtype.ext (mul_smul (g₁ : UnitaryGroup3 F σ) (g₂ : UnitaryGroup3 F σ) p.1)

/-- Induced scalar action of `unitaryTwoPointStab F σ` on `omegaPrime F σ`. -/
noncomputable instance (priority := low) instSMul_unitaryTwoPointStab_omegaPrime
    (F : Type*) [Field F] (σ : F →+* F) : SMul (unitaryTwoPointStab F σ) (omegaPrime F σ) where
  smul g p := ⟨(g : UnitaryGroup3 F σ) • p.1, smul_mem_omegaPrime g.2 p.2⟩

/-- Evaluative coercion lemma for the action of `unitaryTwoPointStab F σ` on `omegaPrime F σ`. -/
@[simp] theorem coe_smul_omegaPrime {F : Type*} [Field F] {σ : F →+* F}
    (g : unitaryTwoPointStab F σ) (p : omegaPrime F σ) :
    ((g • p : omegaPrime F σ) : IsotropicCone F σ) =
      (g : UnitaryGroup3 F σ) • (p : IsotropicCone F σ) := by rfl

/-- Induced `MulAction` of `unitaryTwoPointStab F σ` on `omegaPrime F σ`. -/
noncomputable instance (priority := low) instMulAction_unitaryTwoPointStab_omegaPrime
    (F : Type*) [Field F] (σ : F →+* F) :
    MulAction (unitaryTwoPointStab F σ) (omegaPrime F σ) where
  one_smul p := Subtype.ext (one_smul (UnitaryGroup3 F σ) p.1)
  mul_smul g₁ g₂ p :=
    Subtype.ext (mul_smul (g₁ : UnitaryGroup3 F σ) (g₂ : UnitaryGroup3 F σ) p.1)

section FiniteInvolutionOrbits

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [hσ : FiniteField.IsQuadraticInvolution σ]

private lemma diagUnitary_matrix_mem {r t : F} (hr : r ≠ 0) (ht : t * σ t = 1) :
    ((Matrix.diagonal ![r, (σ r)⁻¹, t]).map σ)ᵀ * gramQ F *
      Matrix.diagonal ![r, (σ r)⁻¹, t] = gramQ F := by
  have hσr : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr
  have hσt : σ t * t = 1 := by rw [mul_comm, ht]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, gramQ_apply, hσ.involutive r,
      mul_inv_cancel₀ hσr, inv_mul_cancel₀ hr, hσt]

/-- Diagonal unitary matrix `diag(r, (σ r)⁻¹, t)` in `UnitaryGroup3 F σ` for `r ≠ 0` and
`t * σ t = 1`. -/
def diagUnitary {r t : F} (hr : r ≠ 0) (ht : t * σ t = 1) : UnitaryGroup3 F σ :=
  unitaryOfMatrix (Matrix.diagonal ![r, (σ r)⁻¹, t]) (diagUnitary_matrix_mem hr ht)

/-- Underlying $3 \times 3$ matrix of `diagUnitary hr ht`. -/
@[simp] theorem diagUnitary_val {r t : F} (hr : r ≠ 0) (ht : t * σ t = 1) :
    ((diagUnitary hr ht : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      Matrix.diagonal ![r, (σ r)⁻¹, t] := by rfl

/-- `diagUnitary hr ht` fixes `[u]`. -/
@[simp] theorem diagUnitary_smul_ptU {r t : F} (hr : r ≠ 0) (ht : t * σ t = 1) :
    diagUnitary hr ht • ptU F σ = ptU F σ := by
  rw [ptU_eq_lineMk, smul_lineMk, lineMk_eq_lineMk_iff']
  exact ⟨r, by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- `diagUnitary hr ht` fixes `[v]`. -/
@[simp] theorem diagUnitary_smul_ptV {r t : F} (hr : r ≠ 0) (ht : t * σ t = 1) :
    diagUnitary hr ht • ptV F σ = ptV F σ := by
  rw [ptV_eq_lineMk, smul_lineMk, lineMk_eq_lineMk_iff']
  exact ⟨(σ r)⁻¹,
    by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩

/-- Every `diagUnitary hr ht` belongs to the two-point stabilizer `unitaryTwoPointStab F σ`. -/
theorem diagUnitary_mem_unitaryTwoPointStab {r t : F} (hr : r ≠ 0) (ht : t * σ t = 1) :
    diagUnitary hr ht ∈ unitaryTwoPointStab F σ :=
  mem_unitaryTwoPointStab_iff_smul.mpr ⟨diagUnitary_smul_ptU hr ht, diagUnitary_smul_ptV hr ht⟩

/-- Complete characterization of `unitaryTwoPointStab F σ` as the subgroup of diagonal unitary
matrices `diag(r, (σ r)⁻¹, t)` with `r ≠ 0` and `t * σ t = 1`. -/
theorem mem_unitaryTwoPointStab_iff {g : UnitaryGroup3 F σ} :
    g ∈ unitaryTwoPointStab F σ ↔
      ∃ (r t : F) (hr : r ≠ 0) (ht : t * σ t = 1), g = diagUnitary hr ht := by
  refine ⟨fun hg ↦ ?_, fun ⟨r, t, hr, ht, hEq⟩ ↦ hEq ▸ diagUnitary_mem_unitaryTwoPointStab hr ht⟩
  obtain ⟨r, t, hr, _, ht, hmat⟩ := diag_structure_of_mem_unitaryTwoPointStab hg
  exact ⟨r, t, hr, ht, Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦
    congrFun (congrFun hmat i) j)⟩

/-- Action of `diagUnitary hr ht` on `ptOmegaPrime hbc`:
`[b u + v + c w] ↦ [(r * σ r * b) u + v + (t * σ r * c) w]`. -/
theorem diagUnitary_smul_ptOmegaPrime {r t b c : F} (hr : r ≠ 0) (ht : t * σ t = 1)
    (hbc : b + σ b + c * σ c = 0) :
    diagUnitary hr ht • ptOmegaPrime hbc =
      ptOmegaPrime (b := r * σ r * b) (c := t * σ r * c) (by
        rw [map_mul, map_mul, map_mul, map_mul, hσ.involutive r]
        calc r * σ r * b + σ r * r * σ b + t * σ r * c * (σ t * r * σ c)
            = r * σ r * (b + σ b) + (t * σ t) * (r * σ r * (c * σ c)) := by ring
          _ = r * σ r * (b + σ b + c * σ c) := by rw [ht, one_mul]; ring
          _ = 0 := by rw [hbc, mul_zero]) := by
  rw [ptOmegaPrime_def, smul_lineMk, ptOmegaPrime_def, lineMk_eq_lineMk_iff']
  exact ⟨(σ r)⁻¹, (diag_mulVec_vecOmegaPrime hr b c).symm⟩

/-- Action of `diagUnitary hr ht` on `ptOmega0 ha0 ha`:
`[a u + v] ↦ [(r * σ r * a) u + v]`. -/
theorem diagUnitary_smul_ptOmega0 {r t a : F} (hr : r ≠ 0) (ht : t * σ t = 1)
    (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    diagUnitary hr ht • ptOmega0 ha0 ha =
      ptOmega0
        (mul_ne_zero (mul_ne_zero hr ((map_ne_zero_iff σ σ.injective).mpr hr)) ha0)
        (by rw [map_mul, map_mul, hσ.involutive r]; linear_combination r * σ r * ha) := by
  rw [ptOmega0_eq_ptOmegaPrime ha0 ha, diagUnitary_smul_ptOmegaPrime, ptOmega0_eq_ptOmegaPrime,
    ptOmegaPrime_eq_ptOmegaPrime_iff]
  exact ⟨rfl, mul_zero _⟩

variable (F σ) in
/-- `unitaryTwoPointStab F σ` acts pretransitively on `omega0 F σ`. -/
instance instIsPretransitive_unitaryTwoPointStab_omega0 :
    MulAction.IsPretransitive (unitaryTwoPointStab F σ) (omega0 F σ) where
  exists_smul_eq := by
    rintro ⟨p₁, a₁, ha₁0, ha₁, rfl⟩ ⟨p₂, a₂, ha₂0, ha₂, rfl⟩
    have hq_unit : inF0Units σ (a₂ / a₁) := ⟨div_ne_zero ha₂0 ha₁0, by
      rw [map_div₀, eq_neg_of_add_eq_zero_right ha₂, eq_neg_of_add_eq_zero_right ha₁,
        neg_div_neg_eq]⟩
    obtain ⟨r, hr0, hr_eq⟩ := (inF0Units_iff_exists_mul_map (σ := σ)).mp hq_unit
    have ht1 : (1 : F) * σ 1 = 1 := by simp
    refine ⟨⟨diagUnitary hr0 ht1, diagUnitary_mem_unitaryTwoPointStab hr0 ht1⟩, Subtype.ext ?_⟩
    change diagUnitary hr0 ht1 • ptOmega0 ha₁0 ha₁ = ptOmega0 ha₂0 ha₂
    rw [diagUnitary_smul_ptOmega0, ptOmega0_eq_ptOmega0_iff, ← hr_eq, div_mul_cancel₀ a₂ ha₁0]

/-- Named theorem form of pretransitivity of `unitaryTwoPointStab F σ` on `omega0 F σ`. -/
theorem isPretransitive_unitaryTwoPointStab_omega0 :
    MulAction.IsPretransitive (unitaryTwoPointStab F σ) (omega0 F σ) := inferInstance

/-- For every `p ∈ omega0 F σ`, its `unitaryTwoPointStab F σ`-orbit in `IsotropicCone F σ` is
all of `omega0 F σ`. -/
theorem orbit_unitaryTwoPointStab_eq_omega0 {p : IsotropicCone F σ} (hp : p ∈ omega0 F σ) :
    MulAction.orbit (unitaryTwoPointStab F σ) p = omega0 F σ := by
  ext q; refine ⟨fun ⟨g, h⟩ ↦ h ▸ smul_mem_omega0 g.2 hp, fun hq ↦ ?_⟩
  obtain ⟨g, hg⟩ :=
    MulAction.exists_smul_eq (unitaryTwoPointStab F σ) (⟨p, hp⟩ : omega0 F σ) ⟨q, hq⟩
  exact ⟨g, congrArg Subtype.val hg⟩

/-- Specialization of `orbit_unitaryTwoPointStab_eq_omega0` to `ptOmega0 ha0 ha`. -/
@[simp] theorem orbit_ptOmega0 {a : F} (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    MulAction.orbit (unitaryTwoPointStab F σ) (ptOmega0 ha0 ha) = omega0 F σ :=
  orbit_unitaryTwoPointStab_eq_omega0 (ptOmega0_mem_omega0 ha0 ha)

/-- For every `p ∈ omega0 F σ`, its `unitaryTwoPointStab F σ`-orbit has cardinality `q - 1`. -/
theorem natCard_orbit_omega0 {p : IsotropicCone F σ} (hp : p ∈ omega0 F σ) :
    Nat.card (MulAction.orbit (unitaryTwoPointStab F σ) p) = qParam F σ - 1 := by
  rw [orbit_unitaryTwoPointStab_eq_omega0 hp, natCard_omega0 F σ]

/-- Specialization of `natCard_orbit_omega0` to `ptOmega0 ha0 ha`. -/
theorem natCard_orbit_ptOmega0 {a : F} (ha0 : a ≠ 0) (ha : a + σ a = 0) :
    Nat.card (MulAction.orbit (unitaryTwoPointStab F σ) (ptOmega0 ha0 ha)) = qParam F σ - 1 :=
  natCard_orbit_omega0 (ptOmega0_mem_omega0 ha0 ha)

variable (F σ) in
/-- `unitaryTwoPointStab F σ` has exactly `1` orbit on `omega0 F σ`. -/
theorem natCard_orbits_unitaryTwoPointStab_omega0 :
    Nat.card (MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omega0 F σ)) = 1 := by
  obtain ⟨p₀, hp₀⟩ := omega0_nonempty F σ
  let q₀ : omega0 F σ := ⟨p₀, hp₀⟩
  let _ : Unique (MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omega0 F σ)) :=
    ⟨⟨Quotient.mk'' q₀⟩, fun q ↦ Quotient.inductionOn' q fun p ↦
      Quotient.sound (MulAction.exists_smul_eq (unitaryTwoPointStab F σ) q₀ p)⟩
  exact Nat.card_unique

/-- Orbit characterization for parametric isotropic lines `[b u + v + c w]`:
`ptOmegaPrime hbc₁` lies in the `unitaryTwoPointStab F σ`-orbit of `ptOmegaPrime hbc₂` iff
`b₁` and `b₂` lie in the same multiplicative $F_0^\times$-coset (`sameF0Coset σ b₁ b₂`). -/
theorem ptOmegaPrime_mem_orbit_iff {b₁ c₁ b₂ c₂ : F}
    (hbc₁ : b₁ + σ b₁ + c₁ * σ c₁ = 0) (hbc₂ : b₂ + σ b₂ + c₂ * σ c₂ = 0) :
    ptOmegaPrime hbc₁ ∈ MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime hbc₂) ↔
      sameF0Coset σ b₁ b₂ := by
  constructor
  · rintro ⟨⟨g, hg⟩, heq⟩
    obtain ⟨r, t, hr0, ht, rfl⟩ := mem_unitaryTwoPointStab_iff.mp hg
    change diagUnitary hr0 ht • ptOmegaPrime hbc₂ = ptOmegaPrime hbc₁ at heq
    rw [diagUnitary_smul_ptOmegaPrime, ptOmegaPrime_eq_ptOmegaPrime_iff] at heq
    exact ⟨r * σ r, relNorm_mem_inF0Units hσ.involutive hr0, heq.1.symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, hr0, rfl⟩ := (inF0Units_iff_exists_mul_map (σ := σ)).mp hs
    have hσr0 : σ r ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hr0
    by_cases hc₂0 : c₂ = 0
    · have hb₂_tr : b₂ + σ b₂ = 0 := by simpa [hc₂0] using hbc₂
      have hc₁_norm : c₁ * σ c₁ = 0 := by
        have htr₁ : r * σ r * b₂ + σ (r * σ r * b₂) = 0 := by
          rw [map_mul, map_mul, hσ.involutive r]; linear_combination r * σ r * hb₂_tr
        linear_combination hbc₁ - htr₁
      have hc₁0 : c₁ = 0 := by
        simpa [mul_eq_zero, map_eq_zero_iff σ σ.injective] using hc₁_norm
      have ht1 : (1 : F) * σ 1 = 1 := by simp
      refine ⟨⟨diagUnitary hr0 ht1, diagUnitary_mem_unitaryTwoPointStab hr0 ht1⟩, ?_⟩
      change diagUnitary hr0 ht1 • ptOmegaPrime hbc₂ = ptOmegaPrime hbc₁
      rw [diagUnitary_smul_ptOmegaPrime, ptOmegaPrime_eq_ptOmegaPrime_iff]
      exact ⟨rfl, by simp [hc₁0, hc₂0]⟩
    · let t : F := c₁ / (σ r * c₂)
      have htc : t * σ r * c₂ = c₁ := by
        dsimp [t]; rw [mul_assoc, div_mul_cancel₀ c₁ (mul_ne_zero hσr0 hc₂0)]
      have ht : t * σ t = 1 := by
        have hc₁_eq : c₁ * σ c₁ = (t * σ t) * (r * σ r * (c₂ * σ c₂)) := by
          calc c₁ * σ c₁ = (t * σ r * c₂) * σ (t * σ r * c₂) := by rw [htc]
            _ = (t * σ t) * (r * σ r * (c₂ * σ c₂)) := by
                rw [map_mul, map_mul, hσ.involutive r]; ring
        have hnorm_rel : c₁ * σ c₁ = r * σ r * (c₂ * σ c₂) := by
          have h1 : c₁ * σ c₁ = -(r * σ r * b₂ + σ (r * σ r * b₂)) := by linear_combination hbc₁
          have h2 : c₂ * σ c₂ = -(b₂ + σ b₂) := by linear_combination hbc₂
          rw [h1, h2, map_mul, map_mul, hσ.involutive r]; ring
        have hprod_ne : r * σ r * (c₂ * σ c₂) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hr0 hσr0)
            (mul_ne_zero hc₂0 ((map_ne_zero_iff σ σ.injective).mpr hc₂0))
        exact mul_right_cancel₀ hprod_ne (by linear_combination -hc₁_eq + hnorm_rel)
      refine ⟨⟨diagUnitary hr0 ht, diagUnitary_mem_unitaryTwoPointStab hr0 ht⟩, ?_⟩
      change diagUnitary hr0 ht • ptOmegaPrime hbc₂ = ptOmegaPrime hbc₁
      rw [diagUnitary_smul_ptOmegaPrime, ptOmegaPrime_eq_ptOmegaPrime_iff]
      exact ⟨rfl, htc⟩

/-- Subtype orbit characterization on `omegaPrime F σ`. -/
theorem mem_orbit_omegaPrime_iff {b₁ c₁ b₂ c₂ : F}
    (hb₁ : b₁ + σ b₁ ≠ 0) (hbc₁ : b₁ + σ b₁ + c₁ * σ c₁ = 0)
    (hb₂ : b₂ + σ b₂ ≠ 0) (hbc₂ : b₂ + σ b₂ + c₂ * σ c₂ = 0) :
    (⟨ptOmegaPrime hbc₁, ptOmegaPrime_mem_omegaPrime hb₁ hbc₁⟩ : omegaPrime F σ) ∈
      MulAction.orbit (unitaryTwoPointStab F σ)
        (⟨ptOmegaPrime hbc₂, ptOmegaPrime_mem_omegaPrime hb₂ hbc₂⟩ : omegaPrime F σ) ↔
      sameF0Coset σ b₁ b₂ := by
  refine ⟨fun ⟨g, hg⟩ ↦ (ptOmegaPrime_mem_orbit_iff hbc₁ hbc₂).mp ⟨g, congrArg Subtype.val hg⟩,
    fun hcoset ↦ ?_⟩
  obtain ⟨g, hg⟩ := (ptOmegaPrime_mem_orbit_iff hbc₁ hbc₂).mpr hcoset
  exact ⟨g, Subtype.ext hg⟩

omit [Finite F] hσ in
private lemma mem_omegaPrime_of_mem_orbit {b c : F} (hb : b + σ b ≠ 0)
    (hbc : b + σ b + c * σ c = 0) {p : IsotropicCone F σ}
    (hp : p ∈ MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime hbc)) :
    p ∈ omegaPrime F σ := by
  obtain ⟨g, hg⟩ := hp; change (g : UnitaryGroup3 F σ) • ptOmegaPrime hbc = p at hg
  exact hg ▸ smul_mem_omegaPrime g.2 (ptOmegaPrime_mem_omegaPrime hb hbc)

/-- Every orbit of `unitaryTwoPointStab F σ` on `omegaPrime F σ` contains
`(q - 1)(q + 1) = q^2 - 1` isotropic lines. -/
theorem natCard_orbit_ptOmegaPrime {b c : F} (hb : b + σ b ≠ 0)
    (hbc : b + σ b + c * σ c = 0) :
    Nat.card (MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime hbc)) =
      qParam F σ ^ 2 - 1 := by
  have e : (Σ b' : {b' : F // sameF0Coset σ b' b}, {c' : F // b'.1 + σ b'.1 + c' * σ c' = 0}) ≃
      MulAction.orbit (unitaryTwoPointStab F σ) (ptOmegaPrime hbc) :=
    { toFun := fun ⟨⟨b', hb'⟩, ⟨c', hbc'⟩⟩ ↦
        ⟨ptOmegaPrime hbc', (ptOmegaPrime_mem_orbit_iff hbc' hbc).mpr hb'⟩
      invFun := fun ⟨p, hp⟩ ↦
        let q : omegaPrime F σ := ⟨p, mem_omegaPrime_of_mem_orbit hb hbc hp⟩
        ⟨⟨omegaPrimeParamB q,
          (ptOmegaPrime_mem_orbit_iff (omegaPrimeParam_rel q) hbc).mp
            ((ptOmegaPrime_omegaPrimeParam q).symm ▸ hp)⟩,
         ⟨omegaPrimeParamC q, omegaPrimeParam_rel q⟩⟩
      left_inv := fun ⟨⟨b', hb'⟩, ⟨c', hbc'⟩⟩ ↦ by
        let q : omegaPrime F σ := ⟨ptOmegaPrime hbc',
          ptOmegaPrime_mem_omegaPrime ((add_map_ne_zero_iff_of_sameF0Coset hb').mpr hb) hbc'⟩
        obtain ⟨hb_eq, hc_eq⟩ :=
          (ptOmegaPrime_eq_ptOmegaPrime_iff (omegaPrimeParam_rel q) hbc').mp
            (ptOmegaPrime_omegaPrimeParam q)
        ext <;> [exact hb_eq; exact hc_eq]
      right_inv := fun ⟨p, hp⟩ ↦
        Subtype.ext (ptOmegaPrime_omegaPrimeParam ⟨p, mem_omegaPrime_of_mem_orbit hb hbc hp⟩) }
  rw [← Nat.card_congr e,
    Nat.card_sigma_of_forall_card_eq (fun b' ↦
      natCard_norm_eq_neg_trace ((add_map_ne_zero_iff_of_sameF0Coset b'.2).mpr hb)),
    natCard_sameF0Coset_fiber (ne_zero_of_add_map_ne_zero hb)]
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  zify [hq.le, show 1 ≤ qParam F σ ^ 2 by nlinarith]; ring

/-- For any `p ∈ omegaPrime F σ`, its `unitaryTwoPointStab F σ`-orbit in `IsotropicCone F σ`
has cardinality `q^2 - 1`. -/
theorem natCard_orbit_of_mem_omegaPrime {p : IsotropicCone F σ} (hp : p ∈ omegaPrime F σ) :
    Nat.card (MulAction.orbit (unitaryTwoPointStab F σ) p) = qParam F σ ^ 2 - 1 := by
  obtain ⟨b, c, hb, hbc, rfl⟩ := hp; exact natCard_orbit_ptOmegaPrime hb hbc

/-- For any `p : omegaPrime F σ`, its `unitaryTwoPointStab F σ`-orbit inside `omegaPrime F σ`
has cardinality `q^2 - 1`. -/
theorem natCard_orbit_omegaPrime (p : omegaPrime F σ) :
    Nat.card (MulAction.orbit (unitaryTwoPointStab F σ) p) = qParam F σ ^ 2 - 1 := by
  have e : MulAction.orbit (unitaryTwoPointStab F σ) p ≃
      MulAction.orbit (unitaryTwoPointStab F σ) p.1 :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨q.1, by obtain ⟨g, rfl⟩ := hq; exact ⟨g, rfl⟩⟩
      invFun := fun ⟨q, hq⟩ ↦
        have hq_mem : q ∈ omegaPrime F σ := by
          obtain ⟨g, hg⟩ := hq; change (g : UnitaryGroup3 F σ) • p.1 = q at hg
          exact hg ▸ smul_mem_omegaPrime g.2 p.2
        ⟨⟨q, hq_mem⟩, by obtain ⟨g, hg⟩ := hq; exact ⟨g, Subtype.ext hg⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]; exact natCard_orbit_of_mem_omegaPrime p.2

variable (F σ) in
/-- Explicit bijection between `unitaryTwoPointStab F σ`-orbits on `omegaPrime F σ` and
$F_0^\times$-cosets in $\{b \in F : b + \sigma(b) \ne 0\}$. -/
noncomputable def omegaPrimeOrbitQuotientEquiv :
    MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omegaPrime F σ) ≃
      TraceNeZeroCosetQuotient F σ where
  toFun := Quotient.lift
    (fun p : omegaPrime F σ ↦
      Quotient.mk (traceNeZeroCosetSetoid F σ) ⟨omegaPrimeParamB p, omegaPrimeParamB_tr p⟩)
    (fun p₁ p₂ ⟨g, hg⟩ ↦ Quotient.sound <|
      (ptOmegaPrime_mem_orbit_iff (omegaPrimeParam_rel p₁) (omegaPrimeParam_rel p₂)).mp <| by
        rw [ptOmegaPrime_omegaPrimeParam p₁, ptOmegaPrime_omegaPrimeParam p₂]
        exact ⟨g, congrArg Subtype.val hg⟩)
  invFun := Quotient.lift
    (fun b : {b : F // b + σ b ≠ 0} ↦
      let hbc := (exists_add_map_add_mul_map_eq_zero F σ b.1).choose_spec
      Quotient.mk'' ⟨ptOmegaPrime hbc, ptOmegaPrime_mem_omegaPrime b.2 hbc⟩)
    (fun b₁ b₂ hb ↦ Quotient.sound ((mem_orbit_omegaPrime_iff b₁.2 _ b₂.2 _).mpr hb))
  left_inv q := by
    induction q using Quotient.inductionOn' with | h p =>
    apply Quotient.sound
    let hbc := (exists_add_map_add_mul_map_eq_zero F σ (omegaPrimeParamB p)).choose_spec
    have hp_eq : p = ⟨ptOmegaPrime (omegaPrimeParam_rel p),
        ptOmegaPrime_mem_omegaPrime (omegaPrimeParamB_tr p) (omegaPrimeParam_rel p)⟩ :=
      Subtype.ext (ptOmegaPrime_omegaPrimeParam p).symm
    conv_rhs => rw [hp_eq]
    exact (mem_orbit_omegaPrime_iff (omegaPrimeParamB_tr p) hbc
      (omegaPrimeParamB_tr p) (omegaPrimeParam_rel p)).mpr (sameF0Coset_refl σ _)
  right_inv q := by
    induction q using Quotient.inductionOn with | h b =>
    apply Quotient.sound
    let hbc := (exists_add_map_add_mul_map_eq_zero F σ b.1).choose_spec
    let p : omegaPrime F σ := ⟨ptOmegaPrime hbc, ptOmegaPrime_mem_omegaPrime b.2 hbc⟩
    obtain ⟨hb_eq, _⟩ := (ptOmegaPrime_eq_ptOmegaPrime_iff (omegaPrimeParam_rel p) hbc).mp
      (ptOmegaPrime_omegaPrimeParam p)
    change sameF0Coset σ (omegaPrimeParamB p) b.1
    rw [hb_eq]; exact sameF0Coset_refl σ b.1

variable (F σ) in
/-- The action of `unitaryTwoPointStab F σ` on `omegaPrime F σ` has exactly `q` orbits
(`|\Omega'| / (q^2 - 1) = q(q^2 - 1) / (q^2 - 1) = q`). -/
theorem natCard_orbits_unitaryTwoPointStab_omegaPrime :
    Nat.card (MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omegaPrime F σ)) =
      qParam F σ := by
  let s := MulAction.orbitRel (unitaryTwoPointStab F σ) (omegaPrime F σ)
  have hfib (q : MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omegaPrime F σ)) :
      Nat.card {p : omegaPrime F σ // Quotient.mk s p = q} = qParam F σ ^ 2 - 1 := by
    induction q using Quotient.inductionOn' with | h p₀ =>
    have e : {p : omegaPrime F σ // Quotient.mk s p = Quotient.mk'' p₀} ≃
        MulAction.orbit (unitaryTwoPointStab F σ) p₀ :=
      Equiv.subtypeEquivRight fun _ ↦ Quotient.eq''
    rw [Nat.card_congr e, natCard_orbit_omegaPrime p₀]
  have htot := Nat.card_congr (quotientSigmaFiberEquiv s)
  rw [Nat.card_sigma_of_forall_card_eq hfib, natCard_omegaPrime F σ,
    mul_comm (qParam F σ)] at htot
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  have hsq : 1 < qParam F σ ^ 2 := by nlinarith
  exact Nat.eq_of_mul_eq_mul_left (show 0 < qParam F σ ^ 2 - 1 by omega) htot

end FiniteInvolutionOrbits

/-- Direct `MulAction` shortcut for `unitaryTwoPointStab F σ` acting on
`SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ) {[u], [v]}`. -/
noncomputable instance instMulAction_unitaryTwoPointStab_ofFixingSubgroup
    (F : Type*) [Field F] (σ : F →+* F) :
    MulAction (unitaryTwoPointStab F σ)
      (SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ)
        ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ))) :=
  SubMulAction.mulAction _

/-- Equivariant decomposition of `SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ) {[u], [v]}`
into `omega0 F σ ⊕ omegaPrime F σ` on `unitaryTwoPointStab F σ`-orbit quotients. -/
noncomputable def ofFixingSubgroupOrbitQuotientEquiv
    (F : Type*) [Field F] (σ : F →+* F) :
    MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ)
        (SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ)
          ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ))) ≃
      MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omega0 F σ) ⊕
        MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ) (omegaPrime F σ) :=
  let _ := Classical.propDecidable
  let eSub : SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ)
        ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ)) ≃
      omega0 F σ ⊕ omegaPrime F σ :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_ofFixingSubgroup_ptU_ptV_iff).trans
      (Equiv.Set.union (disjoint_omega0_omegaPrime F σ))
  (TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl (unitaryTwoPointStab F σ)) eSub
    fun g w ↦ by
      let u := Equiv.Set.union (disjoint_omega0_omegaPrime F σ)
      change u ⟨(g : UnitaryGroup3 F σ) • w.1, mem_ofFixingSubgroup_ptU_ptV_iff.mp (g • w).2⟩ =
        g • u ⟨w.1, mem_ofFixingSubgroup_ptU_ptV_iff.mp w.2⟩
      rcases mem_ofFixingSubgroup_ptU_ptV_iff.mp w.2 with hw0 | hw'
      · have hgw0 : (g : UnitaryGroup3 F σ) • w.1 ∈ omega0 F σ := smul_mem_omega0 g.2 hw0
        rw [Equiv.Set.union_apply_left (disjoint_omega0_omegaPrime F σ) hgw0,
          Equiv.Set.union_apply_left (disjoint_omega0_omegaPrime F σ) hw0]
        rfl
      · have hgw' : (g : UnitaryGroup3 F σ) • w.1 ∈ omegaPrime F σ := smul_mem_omegaPrime g.2 hw'
        rw [Equiv.Set.union_apply_right (disjoint_omega0_omegaPrime F σ) hgw',
          Equiv.Set.union_apply_right (disjoint_omega0_omegaPrime F σ) hw']
        rfl).trans TauCeti.MulAction.orbitRelQuotientSumEquiv

/-- Total number of `unitaryTwoPointStab F σ`-orbits on
`SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ) {[u], [v]}` equals `q + 1`. -/
theorem natCard_orbits_ofFixingSubgroup_ptU_ptV
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    Nat.card (MulAction.orbitRel.Quotient (unitaryTwoPointStab F σ)
      (SubMulAction.ofFixingSubgroup (UnitaryGroup3 F σ)
        ({ptU F σ, ptV F σ} : Set (IsotropicCone F σ)))) = qParam F σ + 1 := by
  rw [Nat.card_congr (ofFixingSubgroupOrbitQuotientEquiv F σ), Nat.card_sum,
    natCard_orbits_unitaryTwoPointStab_omega0 F σ,
    natCard_orbits_unitaryTwoPointStab_omegaPrime F σ, add_comm]

end TwoPointStabilizerOrbits

end Papers.arxiv_2511_01604
