module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Dynamics.Transitive
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.DiscreteQuotient

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Core Definitions for Group Cellular Automata and Expansivity

Formalizes the foundational definitions and Section 3 preliminaries of
*Decidability and Characterization of Expansivity for Group Cellular Automata*
(`arXiv:2510.14568`, `main.tex` §3 and §5 Definition 4):

## Main definitions

- `shiftMap`: the left shift `σ(c)_i = c_{i+1}` on `ℤ → G` (via `SymbolicDynamics.FullShift.shift`).
- `tychonoffDist`: the standard bi-invariant Tychonoff distance on `ℤ → G`.
- `GCA G`: continuous, shift-commuting group endomorphisms of `ℤ → G` (prodiscrete topology).
- `LocalGCA G ρ`: finite-radius local group homomorphism rules `(Fin (2 * ρ + 1) → G) →* G`.
- `GCA.IsExpansive`, `GCA.IsPositivelyExpansive` (Definition 1, `def:expansivity`).
- `GCA.IsTopologicallyTransitive` (Definition 2, `def:transitivity`) and
  `GCA.IsTopologicallyMixing` (for Remark 2 and Theorem `espimplicatrans`).
- `GCA.restrict`, `GCA.quotient` (Definition 4, `tilde_barra_def`).
- `IsFullyInvariant`, `IsInvariantlySimple` (§3.2).

## Main results

- Curtis–Hedlund–Lyndon characterization for GCAs (`GCA.exists_localGCA`) and local-rule
  commuting-endomorphism decomposition (`LocalGCA.compHom`, `LocalGCA.localRule_eq_prod_compHom`).
- Bi-invariance and window characterization of `tychonoffDist` and dynamical properties.
- Characterization of `H^ℤ`-invariance via local rules (`LocalGCA.preservesSubgroup_iff_compHom`).
-/

public section

namespace Papers.arxiv_2510_14568

open Set

/-! ### Shift map and Tychonoff distance on `ℤ → G` -/

section ShiftAndDistance

variable {G : Type*}

/-- The left shift map `σ : (ℤ → G) → (ℤ → G)` defined by `σ(c)_i = c_{i+1}`
(`main.tex:399`), matching `SymbolicDynamics.FullShift.shift (1 : ℤ)`. -/
@[expose]
def shiftMap (c : ℤ → G) : ℤ → G :=
  SymbolicDynamics.FullShift.shift (1 : ℤ) c

@[simp]
theorem shiftMap_apply (c : ℤ → G) (i : ℤ) : shiftMap c i = c (i + 1) := by
  simp [shiftMap, SymbolicDynamics.FullShift.shift_apply, add_comm]

/-- Iterating `shiftMap` by `n : ℕ` shifts coordinates by `+n`. -/
@[simp]
theorem shiftMap_iterate (n : ℕ) (c : ℤ → G) (i : ℤ) :
    shiftMap^[n] c i = c (i + n) := by
  induction n generalizing c i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftMap_apply, ih]
    push_cast
    ring_nf

/-- Integer shift `σ^z(c)_i = c_{i + z}` as a permutation of `ℤ → G`. -/
@[expose]
def shiftZ (z : ℤ) : Equiv.Perm (ℤ → G) where
  toFun c i := c (i + z)
  invFun c i := c (i - z)
  left_inv c := by ext i; simp
  right_inv c := by ext i; simp

@[simp]
theorem shiftZ_apply (z : ℤ) (c : ℤ → G) (i : ℤ) : shiftZ z c i = c (i + z) := rfl

@[simp]
theorem shiftZ_zero : shiftZ (0 : ℤ) = Equiv.refl (ℤ → G) := by
  ext c i; simp

theorem shiftZ_one : (shiftZ (1 : ℤ) : (ℤ → G) → (ℤ → G)) = shiftMap := by
  ext c i; simp

theorem shiftZ_add (z₁ z₂ : ℤ) (c : ℤ → G) :
    shiftZ (z₁ + z₂) c = shiftZ z₁ (shiftZ z₂ c) := by
  ext i; simp [add_assoc, add_comm z₁ z₂]

@[simp]
theorem shiftZ_symm (z : ℤ) : (shiftZ z (G := G)).symm = shiftZ (-z) := by
  ext c i; simp [shiftZ, sub_eq_add_neg]

@[fun_prop]
theorem continuous_shiftMap [TopologicalSpace G] : Continuous (shiftMap (G := G)) := by
  have heq : (shiftMap (G := G)) = SymbolicDynamics.FullShift.shift (1 : ℤ) := rfl
  rw [heq]
  exact SymbolicDynamics.FullShift.continuous_shift (A := G) (1 : ℤ)

@[fun_prop]
theorem continuous_shiftZ [TopologicalSpace G] (z : ℤ) : Continuous (shiftZ z (G := G)) := by
  refine continuous_pi fun i ↦ ?_
  simpa [shiftZ] using continuous_apply (i + z)

/-- The Tychonoff distance on `ℤ → G` (`main.tex:387-394`):
`d(c, c') = 0` if `c = c'`, and `2^(-min { |j| : c j ≠ c' j })` otherwise. -/
noncomputable def tychonoffDist (c c' : ℤ → G) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, c (n : ℤ) ≠ c' (n : ℤ) ∨ c (-(n : ℤ)) ≠ c' (-(n : ℤ)) then
    (2 : ℝ) ^ (-(Nat.find h : ℤ))
  else
    0

theorem tychonoffDist_self (c : ℤ → G) : tychonoffDist c c = 0 := by
  classical
  unfold tychonoffDist
  simp

theorem tychonoffDist_nonneg (c c' : ℤ → G) : 0 ≤ tychonoffDist c c' := by
  classical
  unfold tychonoffDist
  split_ifs
  · exact zpow_nonneg (by norm_num) _
  · exact le_rfl

private theorem tychonoffDist_eq_of_iff {G₁ G₂ : Type*} {a b : ℤ → G₁} {c d : ℤ → G₂}
    (hiff : ∀ n : ℕ,
      (a (n : ℤ) ≠ b (n : ℤ) ∨ a (-(n : ℤ)) ≠ b (-(n : ℤ))) ↔
      (c (n : ℤ) ≠ d (n : ℤ) ∨ c (-(n : ℤ)) ≠ d (-(n : ℤ)))) :
    tychonoffDist a b = tychonoffDist c d := by
  classical
  unfold tychonoffDist
  have hex : (∃ n : ℕ, a (n : ℤ) ≠ b (n : ℤ) ∨ a (-(n : ℤ)) ≠ b (-(n : ℤ))) ↔
      (∃ n : ℕ, c (n : ℤ) ≠ d (n : ℤ) ∨ c (-(n : ℤ)) ≠ d (-(n : ℤ))) :=
    exists_congr hiff
  by_cases h₁ : ∃ n : ℕ, a (n : ℤ) ≠ b (n : ℤ) ∨ a (-(n : ℤ)) ≠ b (-(n : ℤ))
  · have h₂ := hex.mp h₁
    simp only [h₁, h₂, ↓reduceDIte]
    congr 2
    have hnat : Nat.find h₁ = Nat.find h₂ := by
      apply le_antisymm
      · exact Nat.find_le ((hiff (Nat.find h₂)).mpr (Nat.find_spec h₂))
      · exact Nat.find_le ((hiff (Nat.find h₁)).mp (Nat.find_spec h₁))
    exact congrArg Nat.cast hnat
  · have h₂ : ¬ ∃ n : ℕ, c (n : ℤ) ≠ d (n : ℤ) ∨ c (-(n : ℤ)) ≠ d (-(n : ℤ)) :=
      fun h ↦ h₁ (hex.mpr h)
    simp only [h₁, h₂, ↓reduceDIte]

theorem tychonoffDist_comm (c c' : ℤ → G) : tychonoffDist c c' = tychonoffDist c' c := by
  apply tychonoffDist_eq_of_iff
  intro n
  exact or_congr ne_comm ne_comm

theorem exists_diff_nat_iff_ne (c c' : ℤ → G) :
    (∃ n : ℕ, c (n : ℤ) ≠ c' (n : ℤ) ∨ c (-(n : ℤ)) ≠ c' (-(n : ℤ))) ↔ c ≠ c' := by
  constructor
  · rintro ⟨n, h | h⟩ heq
    · exact h (congrFun heq _)
    · exact h (congrFun heq _)
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext j
    rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
    · exact (h n).1
    · exact (h n).2

theorem tychonoffDist_pos_iff (c c' : ℤ → G) : 0 < tychonoffDist c c' ↔ c ≠ c' := by
  classical
  unfold tychonoffDist
  split_ifs with h
  · constructor
    · intro _; exact (exists_diff_nat_iff_ne c c').mp h
    · intro _; exact zpow_pos (by norm_num) _
  · simp [(exists_diff_nat_iff_ne c c').not.mp h]

theorem tychonoffDist_eq_zero_iff (c c' : ℤ → G) : tychonoffDist c c' = 0 ↔ c = c' := by
  constructor
  · intro h
    by_contra hne
    have hpos := (tychonoffDist_pos_iff c c').mpr hne
    linarith
  · rintro rfl
    exact tychonoffDist_self c

/-- `tychonoffDist c c' > 2^(-(M : ℤ) - 1)` iff `c` and `c'` differ on `[-M, M]`. -/
theorem tychonoffDist_gt_two_zpow_iff (c c' : ℤ → G) (M : ℕ) :
    (2 : ℝ) ^ (-(M : ℤ) - 1) < tychonoffDist c c' ↔
      ∃ j : ℤ, |j| ≤ M ∧ c j ≠ c' j := by
  classical
  unfold tychonoffDist
  split_ifs with h
  · constructor
    · intro hlt
      have hbase : (1 : ℝ) < 2 := by norm_num
      have hexp : -(M : ℤ) - 1 < -(Nat.find h : ℤ) :=
        (zpow_lt_zpow_iff_right₀ hbase).mp hlt
      have hle : Nat.find h ≤ M := by omega
      rcases Nat.find_spec h with hpos | hneg
      · refine ⟨(Nat.find h : ℤ), ?_, hpos⟩
        simp [hle]
      · refine ⟨-(Nat.find h : ℤ), ?_, hneg⟩
        simp [hle]
    · rintro ⟨j, hj, hne⟩
      have hfind : Nat.find h ≤ j.natAbs := by
        apply Nat.find_le
        rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
        · simpa using Or.inl hne
        · simpa using Or.inr hne
      have hleM : j.natAbs ≤ M := by
        have h1 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
        omega
      have hfindM : Nat.find h ≤ M := le_trans hfind hleM
      have hexp : -(M : ℤ) - 1 < -(Nat.find h : ℤ) := by omega
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hexp
  · constructor
    · intro hlt
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(M : ℤ) - 1) := zpow_pos (by norm_num) _
      linarith
    · rintro ⟨j, _, hne⟩
      exact absurd ((exists_diff_nat_iff_ne c c').mpr (fun heq ↦ hne (congrFun heq j))) h

theorem tychonoffDist_le_two_zpow_iff (c c' : ℤ → G) (M : ℕ) :
    tychonoffDist c c' ≤ (2 : ℝ) ^ (-(M : ℤ) - 1) ↔
      ∀ j : ℤ, |j| ≤ M → c j = c' j := by
  rw [← not_lt, tychonoffDist_gt_two_zpow_iff]
  push Not
  rfl

/-- Bi-invariance of `tychonoffDist` under left multiplication on `ℤ → G`. -/
theorem tychonoffDist_mul_left [Group G] (a c c' : ℤ → G) :
    tychonoffDist (a * c) (a * c') = tychonoffDist c c' := by
  apply tychonoffDist_eq_of_iff
  intro n
  simp [Pi.mul_apply]

/-- Bi-invariance of `tychonoffDist` under right multiplication on `ℤ → G`. -/
theorem tychonoffDist_mul_right [Group G] (a c c' : ℤ → G) :
    tychonoffDist (c * a) (c' * a) = tychonoffDist c c' := by
  apply tychonoffDist_eq_of_iff
  intro n
  simp [Pi.mul_apply]

theorem tychonoffDist_eq_div_one [Group G] (c c' : ℤ → G) :
    tychonoffDist c c' = tychonoffDist (c'⁻¹ * c) 1 := by
  simpa using (tychonoffDist_mul_left c'⁻¹ c c').symm

/-- Every positive `ε : ℝ` exceeds `2 ^ (-(M : ℤ) - 1)` for some `M : ℕ`. -/
theorem exists_two_zpow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, (2 : ℝ) ^ (-(M : ℤ) - 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  have h2pow : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
    have hlt : N < 2 ^ (N + 1) := lt_trans (Nat.lt_two_pow_self) (by
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self N))
    exact_mod_cast hlt
  have hinv : (2 : ℝ) ^ (-(N : ℤ) - 1) = ((2 : ℝ) ^ (N + 1))⁻¹ := by
    rw [show (-(N : ℤ) - 1) = -((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hinv]
  have h1 : 1 / ε < (2 : ℝ) ^ (N + 1) := lt_trans hN h2pow
  rw [one_div] at h1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
  calc ((2 : ℝ) ^ (N + 1))⁻¹ < (ε⁻¹)⁻¹ := (inv_lt_inv₀ hpos (inv_pos.mpr hε)).mpr h1
    _ = ε := inv_inv ε

end ShiftAndDistance

/-! ### Group Cellular Automata (`GCA`) and local rules (`LocalGCA`) -/

/-- A Group Cellular Automaton (GCA) on a group `G` (`main.tex:505`) is a continuous,
shift-commuting group endomorphism of `ℤ → G` equipped with the prodiscrete topology
(the product topology induced by the discrete topology on `G`). -/
@[ext]
structure GCA (G : Type*) [Group G] where
  /-- The underlying group endomorphism of `ℤ → G`. -/
  toMonoidHom : (ℤ → G) →* (ℤ → G)
  /-- Continuity with respect to the prodiscrete topology on `ℤ → G`. -/
  continuous_toFun :
    let : TopologicalSpace G := ⊥
    Continuous toMonoidHom
  /-- Shift-commutativity: `F (σ c) = σ (F c)`. -/
  comm_shift : ∀ c : ℤ → G, toMonoidHom (shiftMap c) = shiftMap (toMonoidHom c)

namespace GCA

/-- Identity GCA. -/
def id (G : Type*) [Group G] : GCA G where
  toMonoidHom := MonoidHom.id _
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    exact continuous_id
  comm_shift _ := rfl

/-- Integer shift `σ^z` as a GCA. -/
def shiftGCA (G : Type*) [Group G] (z : ℤ) : GCA G where
  toMonoidHom :=
    { toFun := shiftZ z
      map_one' := by ext i; rfl
      map_mul' := fun _ _ ↦ by ext i; rfl }
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    exact continuous_shiftZ z
  comm_shift c := by
    ext i
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, shiftZ_apply, shiftMap_apply]
    congr 1
    ring

variable {G : Type*} [Group G]

instance instFunLike : FunLike (GCA G) (ℤ → G) (ℤ → G) where
  coe F := F.toMonoidHom
  coe_injective F₁ F₂ h := by
    cases F₁; cases F₂
    congr 1
    exact DFunLike.coe_injective h

instance instMonoidHomClass : MonoidHomClass (GCA G) (ℤ → G) (ℤ → G) where
  map_mul F := F.toMonoidHom.map_mul
  map_one F := F.toMonoidHom.map_one

@[simp]
theorem coe_toMonoidHom (F : GCA G) : (F.toMonoidHom : (ℤ → G) → (ℤ → G)) = F := rfl

theorem map_shift (F : GCA G) (c : ℤ → G) : F (shiftMap c) = shiftMap (F c) :=
  F.comm_shift c

theorem map_shiftZ (F : GCA G) (z : ℤ) (c : ℤ → G) : F (shiftZ z c) = shiftZ z (F c) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · induction n generalizing c with
    | zero => simp
    | succ n ih =>
      have hstep : shiftZ ((n + 1 : ℕ) : ℤ) c = shiftMap (shiftZ (n : ℤ) c) := by
        ext i; simp only [shiftZ_apply, shiftMap_apply, Nat.cast_add, Nat.cast_one]; congr 1; omega
      rw [hstep, F.map_shift, ih]
      ext i
      simp only [shiftMap_apply, shiftZ_apply, Nat.cast_add, Nat.cast_one]
      exact congrArg (F c) (by omega)
  · induction n generalizing c with
    | zero => simp
    | succ n ih =>
      have hstep : shiftMap (shiftZ (-((n + 1 : ℕ) : ℤ)) c) = shiftZ (-(n : ℤ)) c := by
        ext i; simp only [shiftMap_apply, shiftZ_apply, Nat.cast_add, Nat.cast_one]
        exact congrArg c (by omega)
      have h1 : shiftMap (F (shiftZ (-((n + 1 : ℕ) : ℤ)) c)) =
          shiftMap (shiftZ (-((n + 1 : ℕ) : ℤ)) (F c)) := by
        rw [← F.map_shift, hstep, ih]
        ext i
        simp only [shiftMap_apply, shiftZ_apply, Nat.cast_add, Nat.cast_one]
        exact congrArg (F c) (by omega)
      ext i
      have hi := congrFun h1 (i - 1)
      simpa [shiftMap_apply] using hi

theorem continuous_apply_discrete (F : GCA G) [TopologicalSpace G] [DiscreteTopology G] :
    Continuous (F : (ℤ → G) → (ℤ → G)) := by
  have htop : (inferInstance : TopologicalSpace G) = ⊥ := DiscreteTopology.eq_bot
  subst htop
  exact F.continuous_toFun

@[simp]
theorem id_apply (c : ℤ → G) : GCA.id G c = c := by rfl

/-- Composition of GCAs. -/
def comp (F₁ F₂ : GCA G) : GCA G where
  toMonoidHom := F₁.toMonoidHom.comp F₂.toMonoidHom
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    exact F₁.continuous_toFun.comp F₂.continuous_toFun
  comm_shift c := by
    change F₁ (F₂ (shiftMap c)) = shiftMap (F₁ (F₂ c))
    rw [F₂.map_shift, F₁.map_shift]

@[simp]
theorem comp_apply (F₁ F₂ : GCA G) (c : ℤ → G) : (F₁.comp F₂) c = F₁ (F₂ c) := by rfl

@[simp]
theorem shiftGCA_apply (z : ℤ) (c : ℤ → G) (i : ℤ) : shiftGCA G z c i = c (i + z) := by rfl

/-- `n`-fold iterate of a GCA as a GCA. -/
def pow (F : GCA G) : ℕ → GCA G
  | 0 => GCA.id G
  | n + 1 => F.comp (F.pow n)

@[simp]
theorem pow_zero (F : GCA G) : F.pow 0 = GCA.id G := by rfl

@[simp]
theorem pow_succ (F : GCA G) (n : ℕ) : F.pow (n + 1) = F.comp (F.pow n) := by rfl

@[simp]
theorem pow_apply (F : GCA G) (n : ℕ) (c : ℤ → G) : F.pow n c = F^[n] c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.pow_succ, comp_apply, ih, Function.iterate_succ_apply']

theorem pow_add (F : GCA G) (m n : ℕ) : F.pow (m + n) = (F.pow m).comp (F.pow n) := by
  ext c i
  simp [F.pow_apply, Function.iterate_add_apply]

/-- Conjugating a GCA by a group isomorphism `e : G ≃* H`. -/
def mapEquiv {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) : GCA H where
  toMonoidHom :=
    { toFun := fun c i ↦ e (F (fun j ↦ e.symm (c j)) i)
      map_one' := by
        ext i
        have h1 : (fun j : ℤ ↦ e.symm (1 : H)) = (1 : ℤ → G) := by ext j; simp
        change e (F (fun j ↦ e.symm (1 : H)) i) = 1
        rw [h1, map_one]
        simp
      map_mul' := fun c₁ c₂ ↦ by
        ext i
        have hmul : (fun j : ℤ ↦ e.symm ((c₁ * c₂) j)) =
            (fun j ↦ e.symm (c₁ j)) * (fun j ↦ e.symm (c₂ j)) := by
          ext j; simp
        change e (F (fun j ↦ e.symm ((c₁ * c₂) j)) i) =
          e (F (fun j ↦ e.symm (c₁ j)) i) * e (F (fun j ↦ e.symm (c₂ j)) i)
        rw [hmul, map_mul]
        simp }
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    let : TopologicalSpace H := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have : DiscreteTopology H := ⟨rfl⟩
    have hpre : Continuous (fun (c : ℤ → H) (j : ℤ) ↦ e.symm (c j)) :=
      continuous_pi fun j ↦ continuous_of_discreteTopology.comp (continuous_apply j)
    refine continuous_pi fun i ↦ ?_
    exact continuous_of_discreteTopology.comp
      ((continuous_apply i).comp (F.continuous_toFun.comp hpre))
  comm_shift c := by
    ext i
    have hsh : (fun j : ℤ ↦ e.symm (c (j + 1))) = shiftMap (fun j ↦ e.symm (c j)) := by
      ext j; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, shiftMap_apply]
    rw [hsh, F.map_shift, shiftMap_apply]

@[simp]
theorem mapEquiv_apply {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) (c : ℤ → H) (i : ℤ) :
    F.mapEquiv e c i = e (F (fun j ↦ e.symm (c j)) i) := by rfl

end GCA

/-- A finite-radius local rule for a GCA on `G` (`main.tex:402-404, 506-510`):
a group homomorphism `f : (Fin (2 * ρ + 1) → G) →* G`, where index `k : Fin (2 * ρ + 1)`
corresponds to relative offset `(k : ℤ) - ρ ∈ [-ρ, ρ]`. -/
@[ext]
structure LocalGCA (G : Type*) [Group G] (ρ : ℕ) where
  /-- The local homomorphism `f : G^(2ρ+1) →* G`. -/
  localRule : (Fin (2 * ρ + 1) → G) →* G

namespace LocalGCA

/-- Window extraction at cell `i` with radius `ρ`. -/
@[expose]
def window {G : Type*} (ρ : ℕ) (c : ℤ → G) (i : ℤ) : Fin (2 * ρ + 1) → G :=
  fun k ↦ c (i + ((k : ℤ) - (ρ : ℤ)))

@[simp]
theorem window_apply {G : Type*} (ρ : ℕ) (c : ℤ → G) (i : ℤ) (k : Fin (2 * ρ + 1)) :
    window ρ c i k = c (i + ((k : ℤ) - (ρ : ℤ))) := rfl

variable {G : Type*} [Group G] {ρ : ℕ}

/-- The global GCA induced by a local rule `LocalGCA G ρ`. -/
def toGCA (L : LocalGCA G ρ) : GCA G where
  toMonoidHom :=
    { toFun := fun c i ↦ L.localRule (window ρ c i)
      map_one' := by
        ext i
        have h1 : window ρ (1 : ℤ → G) i = 1 := by ext k; rfl
        rw [h1, map_one]
        rfl
      map_mul' := fun c₁ c₂ ↦ by
        ext i
        have hm : window ρ (c₁ * c₂) i = window ρ c₁ i * window ρ c₂ i := by
          ext k; rfl
        rw [hm, map_mul]
        rfl }
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    refine continuous_pi fun i ↦ ?_
    have hw : Continuous (fun c : ℤ → G ↦ window ρ c i) :=
      continuous_pi fun k ↦ continuous_apply _
    exact continuous_of_discreteTopology.comp hw
  comm_shift c := by
    ext i
    have hw : window ρ (shiftMap c) i = window ρ c (i + 1) := by
      ext k
      simp only [window_apply, shiftMap_apply]
      congr 1
      omega
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, shiftMap_apply, hw]

@[simp]
theorem toGCA_apply (L : LocalGCA G ρ) (c : ℤ → G) (i : ℤ) :
    L.toGCA c i = L.localRule (window ρ c i) := by rfl

/-- Coordinate inclusion `ι_k : G →* (Fin (2 * ρ + 1) → G)` placing `g` at index `k` and `1`
elsewhere. -/
def coordIncl (k : Fin (2 * ρ + 1)) : G →* (Fin (2 * ρ + 1) → G) where
  toFun g j := if j = k then g else 1
  map_one' := by ext j; split_ifs <;> rfl
  map_mul' g₁ g₂ := by ext j; simp only [Pi.mul_apply]; split_ifs <;> simp

theorem coordIncl_apply (k : Fin (2 * ρ + 1)) (g : G) (j : Fin (2 * ρ + 1)) :
    coordIncl k g j = if j = k then g else 1 := by rfl

/-- The `k`-th component endomorphism `h_k ∈ End(G)` of `L` (`main.tex:508-510`), corresponding
to offset `(k : ℤ) - ρ`. -/
def compHom (L : LocalGCA G ρ) (k : Fin (2 * ρ + 1)) : G →* G :=
  L.localRule.comp (coordIncl k)

/-- Images of distinct component endomorphisms pairwise commute (`main.tex:509`). -/
theorem commute_compHom (L : LocalGCA G ρ) {k₁ k₂ : Fin (2 * ρ + 1)} (hne : k₁ ≠ k₂)
    (g₁ g₂ : G) : Commute (L.compHom k₁ g₁) (L.compHom k₂ g₂) := by
  have hcomm : Commute (coordIncl k₁ g₁) (coordIncl k₂ g₂) := by
    rw [Commute, SemiconjBy]
    ext j
    simp only [Pi.mul_apply, coordIncl_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp
  exact hcomm.map L.localRule

/-- Any local rule decomposes as the ordered product of its component endomorphisms
(`main.tex:508`, Salo–Törmä). -/
theorem localRule_eq_prod_compHom (L : LocalGCA G ρ) (w : Fin (2 * ρ + 1) → G) :
    L.localRule w = ((List.finRange (2 * ρ + 1)).map (fun k ↦ L.compHom k (w k))).prod := by
  have hw : w = ((List.finRange (2 * ρ + 1)).map (fun k ↦ coordIncl k (w k))).prod := by
    ext j
    have hmem : j ∈ List.finRange (2 * ρ + 1) := List.mem_finRange j
    have hnodup : (List.finRange (2 * ρ + 1)).Nodup := List.nodup_finRange _
    suffices ∀ (l : List (Fin (2 * ρ + 1))), l.Nodup →
        ((l.map (fun k ↦ coordIncl k (w k))).prod) j = if j ∈ l then w j else 1 by
      simpa [hmem] using (this (List.finRange (2 * ρ + 1)) hnodup).symm
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih hl.2, List.mem_cons,
        coordIncl_apply]
      by_cases hja : j = a
      · subst hja
        simp [hl.1]
      · simp [hja]
  conv_lhs => rw [hw]
  rw [map_list_prod, List.map_map]
  rfl

/-- Construct a `LocalGCA G ρ` from a family of `2 * ρ + 1` pairwise-commuting endomorphisms
(`main.tex:508-510`, converse direction of Salo–Törmä). -/
def ofCompHoms (h : Fin (2 * ρ + 1) → (G →* G))
    (hcomm : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ g₁ g₂, Commute (h k₁ g₁) (h k₂ g₂)) : LocalGCA G ρ where
  localRule :=
    { toFun := fun w ↦ ((List.finRange (2 * ρ + 1)).map (fun k ↦ h k (w k))).prod
      map_one' := by
        have : ∀ l : List (Fin (2 * ρ + 1)),
            (l.map (fun k ↦ h k (1 : G))).prod = 1 := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [List.map_cons, List.prod_cons, map_one, one_mul, ih]
        exact this _
      map_mul' := fun w₁ w₂ ↦ by
        suffices ∀ (l : List (Fin (2 * ρ + 1))), l.Nodup →
            (l.map (fun k ↦ h k (w₁ k * w₂ k))).prod =
            (l.map (fun k ↦ h k (w₁ k))).prod * (l.map (fun k ↦ h k (w₂ k))).prod from
          this _ (List.nodup_finRange _)
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.prod_cons]
          rw [map_mul, ih hl.2]
          have hca : Commute (h a (w₂ a)) (t.map (fun k ↦ h k (w₁ k))).prod := by
            refine Commute.list_prod_right _ _ fun x hx ↦ ?_
            rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
            exact hcomm a k (fun heq ↦ hl.1 (heq ▸ hk)) (w₂ a) (w₁ k)
          calc h a (w₁ a) * h a (w₂ a) *
                ((t.map (fun k ↦ h k (w₁ k))).prod * (t.map (fun k ↦ h k (w₂ k))).prod)
              = h a (w₁ a) * (h a (w₂ a) * (t.map (fun k ↦ h k (w₁ k))).prod) *
                (t.map (fun k ↦ h k (w₂ k))).prod := by group
            _ = h a (w₁ a) * ((t.map (fun k ↦ h k (w₁ k))).prod * h a (w₂ a)) *
                (t.map (fun k ↦ h k (w₂ k))).prod := by rw [hca.eq]
            _ = h a (w₁ a) * (t.map (fun k ↦ h k (w₁ k))).prod *
                (h a (w₂ a) * (t.map (fun k ↦ h k (w₂ k))).prod) := by group }

@[simp]
theorem ofCompHoms_compHom (h : Fin (2 * ρ + 1) → (G →* G))
    (hcomm : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ g₁ g₂, Commute (h k₁ g₁) (h k₂ g₂))
    (k : Fin (2 * ρ + 1)) :
    (ofCompHoms h hcomm).compHom k = h k := by
  ext g
  change ((List.finRange (2 * ρ + 1)).map (fun j ↦ h j (coordIncl k g j))).prod = h k g
  have hmem : k ∈ List.finRange (2 * ρ + 1) := List.mem_finRange k
  have hnodup : (List.finRange (2 * ρ + 1)).Nodup := List.nodup_finRange _
  suffices ∀ (l : List (Fin (2 * ρ + 1))), l.Nodup →
      (l.map (fun j ↦ h j (coordIncl k g j))).prod = if k ∈ l then h k g else 1 by
    simpa [hmem] using this _ hnodup
  intro l hl
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.mem_cons]
    rw [ih hl.2, coordIncl_apply]
    by_cases hka : k = a
    · subst hka
      simp [hl.1]
    · have hak : a ≠ k := Ne.symm hka
      simp [hak, hka]

end LocalGCA

/-! ### Curtis–Hedlund–Lyndon Theorem for GCAs -/

namespace GCA

variable {G : Type*} [Group G]

/-- Every GCA `F` on a group `G` admits a finite radius `ρ` such that `F c i` depends
only on `c` on `[i - ρ, i + ρ]` (`main.tex:402-404, 506`, Curtis–Hedlund–Lyndon). -/
theorem exists_radius (F : GCA G) :
    ∃ ρ : ℕ, ∀ c₁ c₂ : ℤ → G,
      (∀ j : ℤ, |j| ≤ ρ → c₁ j = c₂ j) → F c₁ 0 = F c₂ 0 := by
  classical
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hcont : Continuous (fun c : ℤ → G ↦ F c 0) :=
    (continuous_apply 0).comp F.continuous_toFun
  have hU_open : IsOpen { c : ℤ → G | F c 0 = 1 } :=
    isOpen_discrete {1} |>.preimage hcont
  have h1_mem : (1 : ℤ → G) ∈ { c : ℤ → G | F c 0 = 1 } := by
    simp
  rw [isOpen_pi_iff] at hU_open
  obtain ⟨I, u, hu, hsub⟩ := hU_open (1 : ℤ → G) h1_mem
  let ρ : ℕ := I.sup Int.natAbs
  refine ⟨ρ, fun c₁ c₂ hagree ↦ ?_⟩
  have hmem : c₂⁻¹ * c₁ ∈ Set.pi (↑I) u := by
    intro j hj
    have hjle : |j| ≤ ρ := by
      have hle : j.natAbs ≤ ρ := Finset.le_sup (f := Int.natAbs) hj
      have habs : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
      omega
    have heq : (c₂⁻¹ * c₁) j = (1 : ℤ → G) j := by
      simp [Pi.mul_apply, Pi.inv_apply, hagree j hjle]
    rw [heq]
    exact (hu j hj).2
  have hF1 : F (c₂⁻¹ * c₁) 0 = 1 := hsub hmem
  have hmul : (F c₂ 0)⁻¹ * F c₁ 0 = 1 := by
    simpa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using hF1
  exact (inv_mul_eq_one.mp hmul).symm

/-- Every GCA `F` on a group `G` is represented by a `LocalGCA G ρ`
(`main.tex:402-404, 506`, Curtis–Hedlund–Lyndon for GCAs). -/
theorem exists_localGCA (F : GCA G) :
    ∃ (ρ : ℕ) (L : LocalGCA G ρ), L.toGCA = F := by
  classical
  obtain ⟨ρ, hρ⟩ := F.exists_radius
  let pad : (Fin (2 * ρ + 1) → G) →* (ℤ → G) :=
    { toFun := fun w j ↦
        if h : -(ρ : ℤ) ≤ j ∧ j ≤ (ρ : ℤ) then
          w ⟨(j + ρ).toNat, by omega⟩
        else 1
      map_one' := by
        ext j
        split_ifs <;> rfl
      map_mul' := fun w₁ w₂ ↦ by
        ext j
        by_cases hbd : -(ρ : ℤ) ≤ j ∧ j ≤ (ρ : ℤ)
        · simp [hbd]
        · simp [hbd] }
  let L : LocalGCA G ρ :=
    { localRule := (Pi.evalMonoidHom (fun _ : ℤ ↦ G) 0).comp (F.toMonoidHom.comp pad) }
  refine ⟨ρ, L, ?_⟩
  ext c i
  change F (pad (LocalGCA.window ρ c i)) 0 = F c i
  have hsh : F c i = F (shiftZ i c) 0 := by
    rw [F.map_shiftZ]
    simp
  rw [hsh]
  apply hρ
  intro j hj
  have hcond : -(ρ : ℤ) ≤ j ∧ j ≤ (ρ : ℤ) := abs_le.mp hj
  simp only [pad, MonoidHom.coe_mk, OneHom.coe_mk, hcond, and_self, ↓reduceDIte,
    LocalGCA.window_apply, shiftZ_apply]
  congr 1
  omega

/-- Radius bound: if `c₁` and `c₂` agree on `[i - ρ, i + ρ]`, then `L.toGCA c₁ i = L.toGCA c₂ i`. -/
theorem localGCA_eq_of_agree {ρ : ℕ} (L : LocalGCA G ρ) {c₁ c₂ : ℤ → G} {i : ℤ}
    (h : ∀ j : ℤ, |j - i| ≤ ρ → c₁ j = c₂ j) : L.toGCA c₁ i = L.toGCA c₂ i := by
  simp only [LocalGCA.toGCA_apply]
  congr 1
  ext k
  apply h
  have hk : (k : ℤ) < 2 * ρ + 1 := by exact_mod_cast k.isLt
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast k.val.zero_le
  rw [abs_le]
  omega

end GCA

/-! ### Dynamical properties: Expansivity, Positive Expansivity, Transitivity, Mixing -/

namespace GCA

variable {G : Type*} [Group G]

/-- Definition 1 (`main.tex:414-419`, `def:expansivity`): an injective (reversible) GCA `F` is
*expansive* if there exists `ε > 0` such that every pair of distinct configurations separates
by more than `ε` under some integer iterate `F^n` (`n ∈ ℤ`). -/
def IsExpansive (F : GCA G) : Prop :=
  ∃ (hbij : Function.Bijective F) (ε : ℝ), 0 < ε ∧
    ∀ c c' : ℤ → G, c ≠ c' →
      ∃ n : ℤ, tychonoffDist ((Equiv.ofBijective F hbij ^ n) c)
        ((Equiv.ofBijective F hbij ^ n) c') > ε

/-- Definition 1 (`main.tex:421`, `def:expansivity`): a (possibly non-injective) GCA `F` is
*positively expansive* if there exists `ε > 0` such that every pair of distinct configurations
separates by more than `ε` under some non-negative iterate `F^[n]` (`n ∈ ℕ`). -/
def IsPositivelyExpansive (F : GCA G) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ c c' : ℤ → G, c ≠ c' →
      ∃ n : ℕ, tychonoffDist (F^[n] c) (F^[n] c') > ε

theorem IsExpansive.bijective {F : GCA G} (h : F.IsExpansive) : Function.Bijective F :=
  h.1

theorem IsExpansive.injective {F : GCA G} (h : F.IsExpansive) : Function.Injective F :=
  h.1.1

theorem isExpansive_iff (F : GCA G) :
    F.IsExpansive ↔
      ∃ (hbij : Function.Bijective F) (ε : ℝ), 0 < ε ∧
        ∀ c c' : ℤ → G, c ≠ c' →
          ∃ n : ℤ, tychonoffDist ((Equiv.ofBijective F hbij ^ n) c)
            ((Equiv.ofBijective F hbij ^ n) c') > ε := by rfl

private theorem equiv_zpow_mul (F : GCA G) (hbij : Function.Bijective F) :
    ∀ (k : ℤ) (a b : ℤ → G),
      (Equiv.ofBijective F hbij ^ k) (a * b) =
      (Equiv.ofBijective F hbij ^ k) a * (Equiv.ofBijective F hbij ^ k) b := by
  let e : (ℤ → G) ≃* (ℤ → G) := MulEquiv.ofBijective F.toMonoidHom hbij
  have h1 : ∀ x, (Equiv.ofBijective F hbij) x = e x := fun _ ↦ rfl
  have hinv : ∀ x, (Equiv.ofBijective F hbij)⁻¹ x = e.symm x := fun _ ↦ rfl
  intro k
  induction k with
  | zero => intro a b; simp
  | succ k ih =>
    intro a b
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [h1, map_mul]
    exact ih (e a) (e b)
  | pred k ih =>
    intro a b
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [hinv, map_mul]
    exact ih (e.symm a) (e.symm b)

private theorem equiv_zpow_one (F : GCA G) (hbij : Function.Bijective F)
    (k : ℤ) : (Equiv.ofBijective F hbij ^ k) (1 : ℤ → G) = 1 := by
  have hm := equiv_zpow_mul F hbij k 1 1
  rw [mul_one] at hm
  exact mul_left_cancel (a := (Equiv.ofBijective F hbij ^ k) 1) (by simpa using hm.symm)

private theorem equiv_zpow_inv (F : GCA G) (hbij : Function.Bijective F)
    (k : ℤ) (a : ℤ → G) :
    (Equiv.ofBijective F hbij ^ k) (a⁻¹) = ((Equiv.ofBijective F hbij ^ k) a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← equiv_zpow_mul, inv_mul_cancel, equiv_zpow_one]

/-- Window characterization of expansivity for a bijective GCA (equivalently, the Glöckner–Raja
neighborhood intersection condition `⋂ n : ℤ, F^n(U) = {1}`, `main.tex:1003`). -/
theorem isExpansive_iff_exists_window (F : GCA G) :
    F.IsExpansive ↔
      ∃ (hbij : Function.Bijective F) (M : ℕ),
        ∀ c : ℤ → G,
          (∀ n : ℤ, ∀ j : ℤ, |j| ≤ M → (Equiv.ofBijective F hbij ^ n) c j = 1) → c = 1 := by
  constructor
  · rintro ⟨hbij, ε, hε, hexp⟩
    obtain ⟨M, hM⟩ := exists_two_zpow_lt hε
    refine ⟨hbij, M, fun c hc ↦ ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := hexp c 1 hne
    rw [equiv_zpow_one F hbij n] at hn
    have hle : tychonoffDist ((Equiv.ofBijective F hbij ^ n) c) 1 ≤ (2 : ℝ) ^ (-(M : ℤ) - 1) :=
      (tychonoffDist_le_two_zpow_iff _ _ M).mpr fun j hj ↦ hc n j hj
    linarith
  · rintro ⟨hbij, M, hM⟩
    refine ⟨hbij, (2 : ℝ) ^ (-(M : ℤ) - 1), zpow_pos (by norm_num) _, fun c c' hne ↦ ?_⟩
    have hdne : c'⁻¹ * c ≠ 1 := by
      intro h1
      exact hne (inv_mul_eq_one.mp h1).symm
    by_contra hall
    push Not at hall
    apply hdne
    apply hM
    intro n j hj
    have hle := hall n
    rw [tychonoffDist_eq_div_one, ← equiv_zpow_inv, ← equiv_zpow_mul] at hle
    exact (tychonoffDist_le_two_zpow_iff _ _ M).mp hle j hj

/-- Window characterization of positive expansivity for any GCA `F`. -/
theorem isPositivelyExpansive_iff_exists_window (F : GCA G) :
    F.IsPositivelyExpansive ↔
      ∃ M : ℕ, ∀ c : ℤ → G,
        (∀ n : ℕ, ∀ j : ℤ, |j| ≤ M → F^[n] c j = 1) → c = 1 := by
  constructor
  · rintro ⟨ε, hε, hexp⟩
    obtain ⟨M, hM⟩ := exists_two_zpow_lt hε
    refine ⟨M, fun c hc ↦ ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := hexp c 1 hne
    have h1 : F^[n] (1 : ℤ → G) = 1 := by
      rw [← F.pow_apply]; exact map_one (F.pow n)
    rw [h1] at hn
    have hle : tychonoffDist (F^[n] c) 1 ≤ (2 : ℝ) ^ (-(M : ℤ) - 1) :=
      (tychonoffDist_le_two_zpow_iff _ _ M).mpr fun j hj ↦ hc n j hj
    linarith
  · rintro ⟨M, hM⟩
    refine ⟨(2 : ℝ) ^ (-(M : ℤ) - 1), zpow_pos (by norm_num) _, fun c c' hne ↦ ?_⟩
    have hdne : c'⁻¹ * c ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm
    by_contra hall
    push Not at hall
    apply hdne
    apply hM
    intro n j hj
    have hle := hall n
    rw [tychonoffDist_eq_div_one, ← F.pow_apply, ← F.pow_apply, ← map_inv, ← map_mul,
      F.pow_apply] at hle
    exact (tychonoffDist_le_two_zpow_iff _ _ M).mp hle j hj

/-- Definition 2 (`main.tex:424-426`, `def:transitivity`): a GCA `F` is *topologically transitive*
if for every pair of nonempty open subsets `U, V ⊆ G^ℤ` (in the prodiscrete topology) there exists
`n : ℕ` such that `(F^[n] '' U ∩ V).Nonempty`. -/
def IsTopologicallyTransitive (F : GCA G) : Prop :=
  let : TopologicalSpace G := ⊥
  ∀ U V : Set (ℤ → G), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, ((F^[n] '' U) ∩ V).Nonempty

/-- Topological mixing for a GCA `F` (Remark 2, `main.tex:1120-1122`): for every pair of nonempty
open subsets `U, V ⊆ G^ℤ`, there exists `N : ℕ` such that `(F^[n] '' U ∩ V).Nonempty` for all
`n ≥ N`. -/
def IsTopologicallyMixing (F : GCA G) : Prop :=
  let : TopologicalSpace G := ⊥
  ∀ U V : Set (ℤ → G), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ N : ℕ, ∀ n ≥ N, ((F^[n] '' U) ∩ V).Nonempty

theorem IsTopologicallyMixing.isTopologicallyTransitive {F : GCA G}
    (h : F.IsTopologicallyMixing) : F.IsTopologicallyTransitive := by
  intro U V hUo hUne hVo hVne
  obtain ⟨N, hN⟩ := h U V hUo hUne hVo hVne
  exact ⟨N, hN N le_rfl⟩

/-- `IsTopologicallyTransitive` coincides with Mathlib's `AddAction.IsTopologicallyTransitive`
for the natural-number iteration action `n +ᵥ c = F^[n] c`. -/
theorem isTopologicallyTransitive_iff_addAction (F : GCA G) :
    F.IsTopologicallyTransitive ↔
      let : TopologicalSpace G := ⊥
      let : AddAction ℕ (ℤ → G) :=
        { vadd := fun n c ↦ F^[n] c
          zero_vadd := fun _ ↦ rfl
          add_vadd := fun m n c ↦ Function.iterate_add_apply F m n c }
      AddAction.IsTopologicallyTransitive ℕ (ℤ → G) := by
  let : TopologicalSpace G := ⊥
  let : AddAction ℕ (ℤ → G) :=
    { vadd := fun n c ↦ F^[n] c
      zero_vadd := fun _ ↦ rfl
      add_vadd := fun m n c ↦ Function.iterate_add_apply F m n c }
  rw [AddAction.isTopologicallyTransitive_iff]
  rfl

/-- Cylinder characterization of topological transitivity on `ℤ → G`. -/
theorem isTopologicallyTransitive_iff_cylinders (F : GCA G) :
    F.IsTopologicallyTransitive ↔
      ∀ (R : ℕ) (u v : ℤ → G),
        ∃ (n : ℕ) (c : ℤ → G),
          (∀ j : ℤ, |j| ≤ R → c j = u j) ∧ (∀ j : ℤ, |j| ≤ R → F^[n] c j = v j) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  constructor
  · intro h R u v
    let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
    let U := SymbolicDynamics.FullShift.cylinder S u
    let V := SymbolicDynamics.FullShift.cylinder S v
    have hUo : IsOpen U := SymbolicDynamics.FullShift.isOpen_cylinder S u
    have hVo : IsOpen V := SymbolicDynamics.FullShift.isOpen_cylinder S v
    have hUne : U.Nonempty := ⟨u, fun _ _ ↦ rfl⟩
    have hVne : V.Nonempty := ⟨v, fun _ _ ↦ rfl⟩
    obtain ⟨n, y, ⟨c, hcU, rfl⟩, hyV⟩ := h U V hUo hUne hVo hVne
    refine ⟨n, c, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · exact hcU j (Finset.mem_Icc.mpr (abs_le.mp hj))
    · exact hyV j (Finset.mem_Icc.mpr (abs_le.mp hj))
  · intro h U V hUo ⟨u, hu⟩ hVo ⟨v, hv⟩
    rw [isOpen_pi_iff] at hUo hVo
    obtain ⟨I₁, s₁, hs₁, hsub₁⟩ := hUo u hu
    obtain ⟨I₂, s₂, hs₂, hsub₂⟩ := hVo v hv
    let R : ℕ := max (I₁.sup Int.natAbs) (I₂.sup Int.natAbs)
    obtain ⟨n, c, hcU, hcV⟩ := h R u v
    refine ⟨n, F^[n] c, ⟨c, hsub₁ fun j hj ↦ ?_, rfl⟩, hsub₂ fun j hj ↦ ?_⟩
    · have hjle : |j| ≤ R := by
        have h1 : j.natAbs ≤ R := le_trans (Finset.le_sup (f := Int.natAbs) hj) (le_max_left _ _)
        have habs : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
        omega
      rw [hcU j hjle]
      exact (hs₁ j hj).2
    · have hjle : |j| ≤ R := by
        have h2 : j.natAbs ≤ R := le_trans (Finset.le_sup (f := Int.natAbs) hj) (le_max_right _ _)
        have habs : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
        omega
      rw [hcV j hjle]
      exact (hs₂ j hj).2

/-- Cylinder characterization of topological mixing on `ℤ → G`. -/
theorem isTopologicallyMixing_iff_cylinders (F : GCA G) :
    F.IsTopologicallyMixing ↔
      ∀ (R : ℕ) (u v : ℤ → G),
        ∃ N : ℕ, ∀ n ≥ N, ∃ c : ℤ → G,
          (∀ j : ℤ, |j| ≤ R → c j = u j) ∧ (∀ j : ℤ, |j| ≤ R → F^[n] c j = v j) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  constructor
  · intro h R u v
    let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
    let U := SymbolicDynamics.FullShift.cylinder S u
    let V := SymbolicDynamics.FullShift.cylinder S v
    have hUo : IsOpen U := SymbolicDynamics.FullShift.isOpen_cylinder S u
    have hVo : IsOpen V := SymbolicDynamics.FullShift.isOpen_cylinder S v
    obtain ⟨N, hN⟩ := h U V hUo ⟨u, fun _ _ ↦ rfl⟩ hVo ⟨v, fun _ _ ↦ rfl⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨y, ⟨c, hcU, rfl⟩, hyV⟩ := hN n hn
    refine ⟨c, fun j hj ↦ hcU j (Finset.mem_Icc.mpr (abs_le.mp hj)),
      fun j hj ↦ hyV j (Finset.mem_Icc.mpr (abs_le.mp hj))⟩
  · intro h U V hUo ⟨u, hu⟩ hVo ⟨v, hv⟩
    rw [isOpen_pi_iff] at hUo hVo
    obtain ⟨I₁, s₁, hs₁, hsub₁⟩ := hUo u hu
    obtain ⟨I₂, s₂, hs₂, hsub₂⟩ := hVo v hv
    let R : ℕ := max (I₁.sup Int.natAbs) (I₂.sup Int.natAbs)
    obtain ⟨N, hN⟩ := h R u v
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨c, hcU, hcV⟩ := hN n hn
    refine ⟨F^[n] c, ⟨c, hsub₁ fun j hj ↦ ?_, rfl⟩, hsub₂ fun j hj ↦ ?_⟩
    · have hjle : |j| ≤ R := by
        have h1 : j.natAbs ≤ R := le_trans (Finset.le_sup (f := Int.natAbs) hj) (le_max_left _ _)
        have habs : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
        omega
      rw [hcU j hjle]
      exact (hs₁ j hj).2
    · have hjle : |j| ≤ R := by
        have h2 : j.natAbs ≤ R := le_trans (Finset.le_sup (f := Int.natAbs) hj) (le_max_right _ _)
        have habs : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
        omega
      rw [hcV j hjle]
      exact (hs₂ j hj).2

/-- Invariance of `IsExpansive` under group isomorphism conjugation. -/
theorem isExpansive_mapEquiv {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) :
    (F.mapEquiv e).IsExpansive ↔ F.IsExpansive := by
  rw [isExpansive_iff_exists_window, isExpansive_iff_exists_window]
  let Φ : (ℤ → G) ≃* (ℤ → H) :=
    { toFun := fun c i ↦ e (c i)
      invFun := fun c i ↦ e.symm (c i)
      left_inv := fun c ↦ by ext i; simp
      right_inv := fun c ↦ by ext i; simp
      map_mul' := fun _ _ ↦ by ext i; simp }
  have hconj : ∀ c, F.mapEquiv e c = Φ (F (Φ.symm c)) := fun c ↦ by
    ext i; exact mapEquiv_apply e F c i
  have hbij_iff : Function.Bijective (F.mapEquiv e) ↔ Function.Bijective F := by
    have hfun : (F.mapEquiv e : (ℤ → H) → (ℤ → H)) = Φ ∘ F ∘ Φ.symm := funext hconj
    rw [hfun]
    constructor
    · intro h
      have h1 : Function.Bijective (Φ.symm ∘ (Φ ∘ F ∘ Φ.symm) ∘ Φ) :=
        Φ.symm.bijective.comp (h.comp Φ.bijective)
      convert h1 using 1
      ext c i; simp [Φ]
    · intro h
      exact Φ.bijective.comp (h.comp Φ.symm.bijective)
  have hpow : ∀ (hbij : Function.Bijective F) (hbij' : Function.Bijective (F.mapEquiv e))
      (n : ℤ) (c : ℤ → H),
      (Equiv.ofBijective (F.mapEquiv e) hbij' ^ n) c =
        Φ ((Equiv.ofBijective F hbij ^ n) (Φ.symm c)) := by
    intro hbij hbij' n
    have hstep : Equiv.ofBijective (F.mapEquiv e) hbij' =
        Φ.toEquiv.symm.trans ((Equiv.ofBijective F hbij).trans Φ.toEquiv) := by
      ext c i; exact congrFun (hconj c) i
    have hstep_inv : (Equiv.ofBijective (F.mapEquiv e) hbij').symm =
        Φ.toEquiv.symm.trans ((Equiv.ofBijective F hbij).symm.trans Φ.toEquiv) := by
      rw [hstep]
      ext c i
      simp
    induction n with
    | zero => intro c; simp
    | succ k ih =>
      intro c
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have hc1 : (Equiv.ofBijective (F.mapEquiv e) hbij') c =
          Φ ((Equiv.ofBijective F hbij) (Φ.symm c)) := hconj c
      rw [hc1, ih]
      simp
    | pred k ih =>
      intro c
      rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, zpow_sub, zpow_one, Equiv.Perm.mul_apply]
      have hc1 : (Equiv.ofBijective (F.mapEquiv e) hbij')⁻¹ c =
          Φ ((Equiv.ofBijective F hbij)⁻¹ (Φ.symm c)) := by
        change (Equiv.ofBijective (F.mapEquiv e) hbij').symm c =
          Φ ((Equiv.ofBijective F hbij).symm (Φ.symm c))
        rw [hstep_inv]; rfl
      rw [hc1, ih]
      simp
  constructor
  · rintro ⟨hbij', M, hM⟩
    refine ⟨hbij_iff.mp hbij', M, fun c hc ↦ ?_⟩
    have hΦc : Φ c = 1 := hM (Φ c) fun n j hj ↦ by
      rw [hpow (hbij_iff.mp hbij') hbij' n (Φ c)]
      simp only [MulEquiv.symm_apply_apply]
      change e ((Equiv.ofBijective F (hbij_iff.mp hbij') ^ n) c j) = 1
      rw [hc n j hj, map_one]
    exact Φ.injective (by simpa using hΦc)
  · rintro ⟨hbij, M, hM⟩
    refine ⟨hbij_iff.mpr hbij, M, fun c hc ↦ ?_⟩
    have hΦc : Φ.symm c = 1 := hM (Φ.symm c) fun n j hj ↦ by
      have h1 := hc n j hj
      rw [hpow hbij (hbij_iff.mpr hbij) n c] at h1
      exact e.injective (by simpa [Φ] using h1)
    exact Φ.symm.injective (by simpa using hΦc)

private theorem mapEquiv_iterate_apply {H : Type*} [Group H] (e : G ≃* H) (F : GCA G)
    (n : ℕ) (c : ℤ → H) (j : ℤ) :
    (F.mapEquiv e)^[n] c j = e (F^[n] (fun i ↦ e.symm (c i)) j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapEquiv_apply]
    congr 1
    have : (fun i ↦ e.symm ((F.mapEquiv e)^[n] c i)) = F^[n] (fun i ↦ e.symm (c i)) := by
      ext i; rw [ih]; simp
    rw [this]

/-- Invariance of `IsPositivelyExpansive` under group isomorphism conjugation. -/
theorem isPositivelyExpansive_mapEquiv {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) :
    (F.mapEquiv e).IsPositivelyExpansive ↔ F.IsPositivelyExpansive := by
  rw [isPositivelyExpansive_iff_exists_window, isPositivelyExpansive_iff_exists_window]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ ?_⟩
    have h1 := hM (fun i ↦ e (c i)) fun n j hj ↦ by
      rw [mapEquiv_iterate_apply]
      have : (fun i ↦ e.symm (e (c i))) = c := by ext i; simp
      rw [this, hc n j hj, map_one]
    ext i
    exact e.injective (by simpa using congrFun h1 i)
  · rintro ⟨M, hM⟩
    refine ⟨M, fun c hc ↦ ?_⟩
    have h1 := hM (fun i ↦ e.symm (c i)) fun n j hj ↦ by
      have := hc n j hj
      rw [mapEquiv_iterate_apply] at this
      exact e.injective (by simpa using this)
    ext i
    have hi := congrFun h1 i
    exact e.symm.injective (by simpa using hi)

/-- Invariance of `IsTopologicallyTransitive` under group isomorphism conjugation. -/
theorem isTopologicallyTransitive_mapEquiv {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) :
    (F.mapEquiv e).IsTopologicallyTransitive ↔ F.IsTopologicallyTransitive := by
  rw [isTopologicallyTransitive_iff_cylinders, isTopologicallyTransitive_iff_cylinders]
  constructor
  · intro h R u v
    obtain ⟨n, c, hcu, hcv⟩ := h R (fun i ↦ e (u i)) (fun i ↦ e (v i))
    refine ⟨n, fun i ↦ e.symm (c i), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only; rw [hcu j hj]; simp
    · apply e.injective
      rw [← mapEquiv_iterate_apply, hcv j hj]
  · intro h R u v
    obtain ⟨n, c, hcu, hcv⟩ := h R (fun i ↦ e.symm (u i)) (fun i ↦ e.symm (v i))
    refine ⟨n, fun i ↦ e (c i), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only; rw [hcu j hj]; simp
    · rw [mapEquiv_iterate_apply]
      have : (fun i ↦ e.symm (e (c i))) = c := by ext i; simp
      rw [this, hcv j hj]; simp

/-- Invariance of `IsTopologicallyMixing` under group isomorphism conjugation. -/
theorem isTopologicallyMixing_mapEquiv {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) :
    (F.mapEquiv e).IsTopologicallyMixing ↔ F.IsTopologicallyMixing := by
  rw [isTopologicallyMixing_iff_cylinders, isTopologicallyMixing_iff_cylinders]
  constructor
  · intro h R u v
    obtain ⟨N, hN⟩ := h R (fun i ↦ e (u i)) (fun i ↦ e (v i))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨c, hcu, hcv⟩ := hN n hn
    refine ⟨fun i ↦ e.symm (c i), fun j hj ↦ by dsimp only; rw [hcu j hj]; simp, fun j hj ↦ ?_⟩
    exact e.injective (by rw [← mapEquiv_iterate_apply, hcv j hj])
  · intro h R u v
    obtain ⟨N, hN⟩ := h R (fun i ↦ e.symm (u i)) (fun i ↦ e.symm (v i))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨c, hcu, hcv⟩ := hN n hn
    refine ⟨fun i ↦ e (c i), fun j hj ↦ by dsimp only; rw [hcu j hj]; simp, fun j hj ↦ ?_⟩
    rw [mapEquiv_iterate_apply]
    have : (fun i ↦ e.symm (e (c i))) = c := by ext i; simp
    rw [this, hcv j hj]; simp

/-- Invariance of `Function.Injective` under group isomorphism conjugation. -/
theorem mapEquiv_injective_iff {H : Type*} [Group H] (e : G ≃* H) (F : GCA G) :
    Function.Injective (F.mapEquiv e) ↔ Function.Injective F := by
  constructor
  · intro hinj c₁ c₂ h
    have h1 : F.mapEquiv e (fun i ↦ e (c₁ i)) = F.mapEquiv e (fun i ↦ e (c₂ i)) := by
      ext i
      rw [mapEquiv_apply, mapEquiv_apply]
      have ha : (fun j ↦ e.symm (e (c₁ j))) = c₁ := by ext j; simp
      have hb : (fun j ↦ e.symm (e (c₂ j))) = c₂ := by ext j; simp
      rw [ha, hb, h]
    have h2 := hinj h1
    ext i
    exact e.injective (congrFun h2 i)
  · intro hinj c₁ c₂ h
    have h1 : F (fun j ↦ e.symm (c₁ j)) = F (fun j ↦ e.symm (c₂ j)) := by
      ext i
      exact e.injective (by simpa [mapEquiv_apply] using congrFun h i)
    have h2 := hinj h1
    ext i
    exact e.symm.injective (congrFun h2 i)

end GCA

/-! ### Fully invariant subgroups, invariantly simple groups, and `F̄_H` / `F̃_H` -/

section SubgroupsAndQuotients

variable {G : Type*} [Group G]

/-- A subgroup `H ≤ G` is *fully invariant* (`main.tex:488`) if `φ(H) ≤ H` for every
endomorphism `φ : G →* G`. -/
def IsFullyInvariant (H : Subgroup G) : Prop :=
  ∀ φ : G →* G, H.map φ ≤ H

theorem isFullyInvariant_iff {H : Subgroup G} :
    IsFullyInvariant H ↔ ∀ φ : G →* G, ∀ g ∈ H, φ g ∈ H := by
  constructor
  · intro h φ g hg
    exact h φ (Subgroup.mem_map_of_mem φ hg)
  · intro h φ y hy
    rcases Subgroup.mem_map.mp hy with ⟨g, hg, rfl⟩
    exact h φ g hg

/-- Every fully invariant subgroup is normal (`main.tex:492`). -/
theorem IsFullyInvariant.normal {H : Subgroup G} (h : IsFullyInvariant H) : H.Normal where
  conj_mem n hn g := by
    let φ : G →* G := (MulAut.conj g : G →* G)
    have hmem : φ n ∈ H.map φ := Subgroup.mem_map_of_mem φ hn
    exact h φ hmem

end SubgroupsAndQuotients

/-- A group `G` is *invariantly simple* (`main.tex:494-495`) if its only fully invariant
subgroups are `⊥` and `⊤`. -/
def IsInvariantlySimple (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, IsFullyInvariant H → H = ⊥ ∨ H = ⊤

section SubgroupsAndQuotients

variable {G : Type*} [Group G]

theorem isInvariantlySimple_iff :
    IsInvariantlySimple G ↔ ∀ H : Subgroup G, IsFullyInvariant H → H = ⊥ ∨ H = ⊤ := by rfl

/-- Predicate expressing `F(H^ℤ) ⊆ H^ℤ` (`main.tex:958`). -/
def GCA.PreservesSubgroup (F : GCA G) (H : Subgroup G) : Prop :=
  ∀ c : ℤ → G, (∀ i : ℤ, c i ∈ H) → ∀ i : ℤ, F c i ∈ H

theorem GCA.preservesSubgroup_iff {F : GCA G} {H : Subgroup G} :
    F.PreservesSubgroup H ↔ ∀ c : ℤ → G, (∀ i : ℤ, c i ∈ H) → ∀ i : ℤ, F c i ∈ H := by rfl

/-- Characterization of `F(H^ℤ) ⊆ H^ℤ` via the local rule and component endomorphisms
(`main.tex:978-984`). -/
theorem LocalGCA.preservesSubgroup_iff_localRule {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G) :
    L.toGCA.PreservesSubgroup H ↔
      ∀ w : Fin (2 * ρ + 1) → G, (∀ k, w k ∈ H) → L.localRule w ∈ H := by
  constructor
  · intro h w hw
    let c : ℤ → G := fun j ↦
      if hbd : -(ρ : ℤ) ≤ j ∧ j ≤ (ρ : ℤ) then w ⟨(j + ρ).toNat, by omega⟩ else 1
    have hcH : ∀ i, c i ∈ H := fun i ↦ by
      simp only [c]
      split_ifs
      · exact hw _
      · exact H.one_mem
    have h0 := h c hcH 0
    have hw_eq : LocalGCA.window ρ c 0 = w := by
      ext k
      have hk : (k : ℤ) < 2 * ρ + 1 := by exact_mod_cast k.isLt
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast k.val.zero_le
      have hbd : -(ρ : ℤ) ≤ (k : ℤ) - ρ ∧ (k : ℤ) - ρ ≤ (ρ : ℤ) := by omega
      simp only [LocalGCA.window_apply, zero_add, c, hbd, and_self, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
    simpa [LocalGCA.toGCA_apply, hw_eq] using h0
  · intro h c hc i
    exact h (LocalGCA.window ρ c i) fun k ↦ hc _

theorem LocalGCA.preservesSubgroup_iff_compHom {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G) :
    L.toGCA.PreservesSubgroup H ↔
      ∀ k : Fin (2 * ρ + 1), H.map (L.compHom k) ≤ H := by
  rw [L.preservesSubgroup_iff_localRule]
  constructor
  · intro h k x hx
    rcases hx with ⟨g, hg, rfl⟩
    apply h (coordIncl k g)
    intro j
    by_cases hjk : j = k
    · subst hjk; simpa [coordIncl_apply] using hg
    · simp [coordIncl_apply, hjk, H.one_mem]
  · intro h w hw
    rw [L.localRule_eq_prod_compHom]
    refine H.list_prod_mem fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact h k (Subgroup.mem_map_of_mem _ (hw k))

/-- Any GCA on a group `G` automatically preserves every fully invariant subgroup
`H ≤ G` (`main.tex:978-984, 1028-1029`). -/
theorem GCA.preservesSubgroup_of_isFullyInvariant (F : GCA G) {H : Subgroup G}
    (hH : IsFullyInvariant H) : F.PreservesSubgroup H := by
  obtain ⟨ρ, L, rfl⟩ := F.exists_localGCA
  rw [L.preservesSubgroup_iff_compHom]
  intro k
  exact hH (L.compHom k)

/-- Definition 4 (`main.tex:961, 966`, `Fbar`): restriction `F̄_H : H^ℤ → H^ℤ` of a GCA `F`
preserving `H^ℤ`. -/
def GCA.restrict (F : GCA G) (H : Subgroup G) (hinv : F.PreservesSubgroup H) : GCA H where
  toMonoidHom :=
    { toFun := fun c i ↦ ⟨F (fun j ↦ (c j : G)) i, hinv (fun j ↦ (c j : G)) (fun j ↦ (c j).2) i⟩
      map_one' := by
        ext i
        change F (1 : ℤ → G) i = 1
        rw [map_one]; rfl
      map_mul' := fun c₁ c₂ ↦ by
        ext i
        change F ((fun j ↦ (c₁ j : G)) * (fun j ↦ (c₂ j : G))) i =
          F (fun j ↦ (c₁ j : G)) i * F (fun j ↦ (c₂ j : G)) i
        rw [map_mul]; rfl }
  continuous_toFun := by
    let : TopologicalSpace G := ⊥
    let : TopologicalSpace H := ⊥
    have : DiscreteTopology H := ⟨rfl⟩
    have : DiscreteTopology G := ⟨rfl⟩
    have hval : Continuous (fun (c : ℤ → H) (j : ℤ) ↦ (c j : G)) :=
      continuous_pi fun j ↦ continuous_of_discreteTopology.comp (continuous_apply j)
    refine continuous_pi fun i ↦ ?_
    have hF : Continuous (fun c : ℤ → H ↦ F (fun j ↦ (c j : G)) i) :=
      (continuous_apply i).comp (F.continuous_toFun.comp hval)
    rw [continuous_def]
    intro s _
    let f : (ℤ → H) → H := fun c ↦
      ⟨F (fun j ↦ (c j : G)) i, hinv (fun j ↦ (c j : G)) (fun j ↦ (c j).2) i⟩
    have hpre : f ⁻¹' s = (fun c : ℤ → H ↦ F (fun j ↦ (c j : G)) i) ⁻¹' (Subtype.val '' s) := by
      ext c
      simp only [mem_preimage, mem_image]
      constructor
      · intro h; exact ⟨f c, h, rfl⟩
      · rintro ⟨a, ha, heq⟩
        have hsub : f c = a := Subtype.ext heq.symm
        rwa [hsub]
    change IsOpen (f ⁻¹' s)
    rw [hpre]
    exact hF.isOpen_preimage _ (isOpen_discrete _)
  comm_shift c := by
    ext i
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, shiftMap_apply]
    have hsh : (fun j ↦ (c (j + 1) : G)) = shiftMap (fun j ↦ (c j : G)) := by
      ext j; simp
    rw [hsh, F.map_shift, shiftMap_apply]

@[simp]
theorem GCA.restrict_apply_coe (F : GCA G) (H : Subgroup G) (hinv : F.PreservesSubgroup H)
    (c : ℤ → H) (i : ℤ) : ((F.restrict H hinv c i : H) : G) = F (fun j ↦ (c j : G)) i := by rfl

theorem GCA.restrict_iterate_coe (F : GCA G) (H : Subgroup G) (hinv : F.PreservesSubgroup H)
    (n : ℕ) (c : ℤ → H) (i : ℤ) :
    (((F.restrict H hinv)^[n] c i : H) : G) = F^[n] (fun j ↦ (c j : G)) i := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', restrict_apply_coe]
    have hfun : (fun j ↦ (((F.restrict H hinv)^[n] c j : H) : G)) =
        F^[n] (fun j ↦ (c j : G)) := by
      ext j; exact ih c j
    rw [hfun]

/-- Definition 4 (`main.tex:962, 967`, `Ftilde`): quotient GCA `F̃_H : (G/H)^ℤ → (G/H)^ℤ`
for a normal subgroup `H ◁ G` preserved by `F`. -/
noncomputable def GCA.quotient (F : GCA G) (H : Subgroup G) [H.Normal]
    (hinv : F.PreservesSubgroup H) : GCA (G ⧸ H) := by
  let lift : (ℤ → G ⧸ H) → (ℤ → G) := fun q i ↦ Quotient.out (q i)
  have hwd : ∀ c₁ c₂ : ℤ → G,
      (∀ i, (QuotientGroup.mk (c₁ i) : G ⧸ H) = QuotientGroup.mk (c₂ i)) →
      ∀ i, (QuotientGroup.mk (F c₁ i) : G ⧸ H) = QuotientGroup.mk (F c₂ i) := by
    intro c₁ c₂ h i
    have hdiff : ∀ j, (c₁⁻¹ * c₂) j ∈ H := fun j ↦
      QuotientGroup.eq.mp (h j)
    have hFdiff : F (c₁⁻¹ * c₂) i ∈ H := hinv (c₁⁻¹ * c₂) hdiff i
    apply QuotientGroup.eq.mpr
    simpa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using hFdiff
  refine
    { toMonoidHom :=
        { toFun := fun q i ↦ QuotientGroup.mk (F (lift q) i)
          map_one' := by
            ext i
            have h1 : ∀ j, (QuotientGroup.mk (lift 1 j) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
              intro j
              exact QuotientGroup.out_eq' (1 : G ⧸ H)
            simpa using hwd (lift 1) 1 h1 i
          map_mul' := fun q₁ q₂ ↦ by
            ext i
            have hm : ∀ j, (QuotientGroup.mk (lift (q₁ * q₂) j) : G ⧸ H) =
                QuotientGroup.mk ((lift q₁ * lift q₂) j) := by
              intro j
              change QuotientGroup.mk (Quotient.out (q₁ j * q₂ j)) =
                QuotientGroup.mk (Quotient.out (q₁ j) * Quotient.out (q₂ j))
              rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq',
                QuotientGroup.out_eq']
            simpa [map_mul, Pi.mul_apply] using hwd (lift (q₁ * q₂)) (lift q₁ * lift q₂) hm i }
      continuous_toFun := by
        let : TopologicalSpace G := ⊥
        let : TopologicalSpace (G ⧸ H) := ⊥
        have : DiscreteTopology G := ⟨rfl⟩
        have : DiscreteTopology (G ⧸ H) := ⟨rfl⟩
        have hlift : Continuous lift :=
          continuous_pi fun j ↦ continuous_of_discreteTopology.comp (continuous_apply j)
        refine continuous_pi fun i ↦ ?_
        exact continuous_of_discreteTopology.comp
          ((continuous_apply i).comp (F.continuous_toFun.comp hlift))
      comm_shift := fun q ↦ by
        ext i
        have hsh : ∀ j, (QuotientGroup.mk (lift (shiftMap q) j) : G ⧸ H) =
            QuotientGroup.mk (shiftMap (lift q) j) := fun _ ↦ rfl
        have h1 := hwd (lift (shiftMap q)) (shiftMap (lift q)) hsh i
        simpa [F.map_shift, shiftMap_apply] using h1 }

/-- Quotient equivariance `F̃_H([c]) = [F(c)]` (`main.tex:967`). -/
@[simp]
theorem GCA.quotient_mk (F : GCA G) (H : Subgroup G) [H.Normal]
    (hinv : F.PreservesSubgroup H) (c : ℤ → G) (i : ℤ) :
    F.quotient H hinv (fun j ↦ QuotientGroup.mk (c j)) i = QuotientGroup.mk (F c i) := by
  change QuotientGroup.mk (F (fun j ↦ Quotient.out (QuotientGroup.mk (s := H) (c j))) i) =
    QuotientGroup.mk (F c i)
  apply QuotientGroup.eq.mpr
  have hdiff : ∀ j, ((fun j ↦ Quotient.out (QuotientGroup.mk (s := H) (c j)))⁻¹ * c) j ∈ H := by
    intro j
    apply QuotientGroup.eq.mp
    exact QuotientGroup.out_eq' (QuotientGroup.mk (s := H) (c j))
  simpa [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply] using hinv _ hdiff i

theorem GCA.quotient_iterate_mk (F : GCA G) (H : Subgroup G) [H.Normal]
    (hinv : F.PreservesSubgroup H) (n : ℕ) (c : ℤ → G) (i : ℤ) :
    (F.quotient H hinv)^[n] (fun j ↦ QuotientGroup.mk (c j)) i =
      QuotientGroup.mk (F^[n] c i) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (F.quotient H hinv)^[n] (fun j ↦ QuotientGroup.mk (c j)) =
        (fun j ↦ QuotientGroup.mk (F^[n] c j)) := by
      ext j; exact ih c j
    rw [hfun, GCA.quotient_mk]

/-- Local rule of `F̄_H` (`main.tex:987`). -/
def LocalGCA.restrict {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G)
    (hinv : L.toGCA.PreservesSubgroup H) : LocalGCA H ρ where
  localRule :=
    { toFun := fun w ↦
        ⟨L.localRule (fun k ↦ (w k : G)),
          (L.preservesSubgroup_iff_localRule H).mp hinv (fun k ↦ (w k : G)) (fun k ↦ (w k).2)⟩
      map_one' := by
        ext; change L.localRule 1 = 1; exact map_one _
      map_mul' := fun w₁ w₂ ↦ by
        ext
        change L.localRule ((fun k ↦ (w₁ k : G)) * (fun k ↦ (w₂ k : G))) =
          L.localRule (fun k ↦ (w₁ k : G)) * L.localRule (fun k ↦ (w₂ k : G))
        exact map_mul _ _ _ }

theorem LocalGCA.restrict_toGCA {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G)
    (hinv : L.toGCA.PreservesSubgroup H) :
    (L.restrict H hinv).toGCA = L.toGCA.restrict H hinv := by
  ext c i
  rfl

/-- Local rule of `F̃_H` (`main.tex:988`). -/
noncomputable def LocalGCA.quotient {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G) [H.Normal]
    (hinv : L.toGCA.PreservesSubgroup H) : LocalGCA (G ⧸ H) ρ where
  localRule :=
    { toFun := fun w ↦ QuotientGroup.mk (L.localRule (fun k ↦ Quotient.out (w k)))
      map_one' := by
        have h1 : ∀ k : Fin (2 * ρ + 1), Quotient.out (1 : G ⧸ H) ∈ H := fun _ ↦ by
          have heq : (QuotientGroup.mk (1 : G) : G ⧸ H) =
              QuotientGroup.mk (Quotient.out (1 : G ⧸ H)) :=
            (QuotientGroup.out_eq' (1 : G ⧸ H)).symm
          simpa using QuotientGroup.eq.mp heq
        have hmem := (L.preservesSubgroup_iff_localRule H).mp hinv
          (fun _ : Fin (2 * ρ + 1) ↦ Quotient.out (1 : G ⧸ H)) h1
        exact (QuotientGroup.eq.mpr (by simpa using hmem)).symm
      map_mul' := fun w₁ w₂ ↦ by
        rw [← QuotientGroup.mk_mul, ← map_mul]
        apply QuotientGroup.eq.mpr
        have hdiff : ∀ k,
            ((fun k ↦ Quotient.out (w₁ k * w₂ k))⁻¹ *
              ((fun k ↦ Quotient.out (w₁ k)) * (fun k ↦ Quotient.out (w₂ k)))) k ∈ H := by
          intro k
          apply QuotientGroup.eq.mp
          simp only [Pi.mul_apply]
          rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq',
            QuotientGroup.out_eq']
        simpa [map_mul, map_inv] using
          (L.preservesSubgroup_iff_localRule H).mp hinv _ hdiff }

theorem LocalGCA.quotient_toGCA {ρ : ℕ} (L : LocalGCA G ρ) (H : Subgroup G) [H.Normal]
    (hinv : L.toGCA.PreservesSubgroup H) :
    (L.quotient H hinv).toGCA = L.toGCA.quotient H hinv := by
  ext q i
  change (L.quotient H hinv).toGCA q i = L.toGCA.quotient H hinv q i
  have hq : q = fun j ↦ QuotientGroup.mk (Quotient.out (q j)) := by
    ext j; exact (QuotientGroup.out_eq' (q j)).symm
  conv_rhs => rw [hq]
  rw [GCA.quotient_mk]
  rfl

end SubgroupsAndQuotients

end Papers.arxiv_2510_14568
