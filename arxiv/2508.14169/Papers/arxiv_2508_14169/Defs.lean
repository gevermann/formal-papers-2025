module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Group Definitions and Concrete Semidirect Models for `arXiv:2508.14169`

This module defines the commutator and conjugation conventions (`paperComm`, `paperConj`),
the $1$-indexed lower central series `lowerCentral`, the relative torsion subgroups `omegaRel`,
the finitely presented $2$-groups $G$ (`GroupG`) and $H$ (`GroupH`) with integer parameters
$n, m, \ell$, the auxiliary presented groups $C_{2^n}$ (`PresentedCyclicPow`), $C_4$
(`PresentedCyclic`), and $D_{16}$ (`PresentedD16`), and explicit faithful semidirect-product
models `ModelG` and `ModelH` of order $2^{n + m + \ell}$, all proved under standard Lean axioms.

## Main declarations

* `paperComm`, `paperConj`, `lowerCentral`, `omegaRel`: right-conjugation commutator
  $[g, h] = g^{-1} h^{-1} g h$, right conjugation $g^h = h^{-1} g h$, $1$-indexed lower central
  series $\gamma_k(G)$, and $\Omega_p(\Gamma : N) = \langle g \in \Gamma \mid g^p \in N \rangle$.
* `PresentedCyclicPow`, `PresentedCyclic`, `PresentedD16`, `presentedCyclicPowEquiv`,
  `presentedCyclicEquiv`, `presentedD16Equiv`: finite presentations of the cyclic group of order
  $2^n$ (specializing to $C_4$ at $n = 2$) and the dihedral group $D_{16}$ of order $16$, with
  explicit isomorphisms onto `Multiplicative (ZMod (2 ^ n))` and `DihedralGroup 8`.
* `GroupG`, `GroupH`, `genX`, `genY`, `genZ`, `genA`, `genB`, `genC`: presented $2$-groups $G$
  and $H$ with generators and exact paper relations.
* `ModelG`, `ModelH`, `modelGGroup`, `modelHGroup`: explicit concrete groups of cardinality
  $2^{n + m + \ell}$ (for $1 \le m, n$) realizing the relations of $G$ and $H$ as iterated
  semidirect products.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * Section 1 (`main:A`): presentations of `GroupG` and `GroupH`.
  * Section 2 (`lem:cyclic`, `lem:dihedral`, `lem:A2m+1`): `PresentedCyclicPow`,
    `PresentedCyclic`, `PresentedD16`.
  * Section 4 (`lem:normalGH`, `lem:diff`): `lowerCentral`, `omegaRel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14169

section Conventions

variable {G : Type*} [Group G]

/-- Paper commutator convention $[g, h] = g^{-1} h^{-1} g h$. -/
def paperComm (g h : G) : G := g⁻¹ * h⁻¹ * g * h

/-- Definitional unfolding of `paperComm`. -/
theorem paperComm_def (g h : G) : paperComm g h = g⁻¹ * h⁻¹ * g * h := rfl

/-- Paper right conjugation convention $g^h = h^{-1} g h$. -/
def paperConj (g h : G) : G := h⁻¹ * g * h

/-- Definitional unfolding of `paperConj`. -/
theorem paperConj_def (g h : G) : paperConj g h = h⁻¹ * g * h := rfl

@[simp, grind =]
theorem paperComm_self (g : G) : paperComm g g = 1 := by
  simp [paperComm_def]

@[simp, grind =]
theorem paperComm_one_left (h : G) : paperComm 1 h = 1 := by
  simp [paperComm_def]

@[simp, grind =]
theorem paperComm_one_right (g : G) : paperComm g 1 = 1 := by
  simp [paperComm_def]

@[simp, grind =]
theorem paperConj_one_right (g : G) : paperConj g 1 = g := by
  simp [paperConj_def]

@[simp, grind =]
theorem paperConj_one_left (h : G) : paperConj 1 h = 1 := by
  simp [paperConj_def]

@[simp, grind =]
theorem map_paperComm {H : Type*} [Group H] (f : G →* H) (g h : G) :
    f (paperComm g h) = paperComm (f g) (f h) := by
  simp [paperComm_def]

@[simp, grind =]
theorem map_paperConj {H : Type*} [Group H] (f : G →* H) (g h : G) :
    f (paperConj g h) = paperConj (f g) (f h) := by
  simp [paperConj_def]

theorem paperComm_inv (g h : G) : (paperComm g h)⁻¹ = paperComm h g := by
  simp [paperComm_def, mul_assoc]

theorem paperConj_eq_mul_paperComm (g h : G) : paperConj g h = g * paperComm g h := by
  simp [paperConj_def, paperComm_def, mul_assoc]

theorem paperComm_eq_commutatorElement_inv (g h : G) :
    paperComm g h = g⁻¹ * h⁻¹ * (g⁻¹)⁻¹ * (h⁻¹)⁻¹ := by
  simp [paperComm_def]

theorem paperComm_eq_one_iff_commute (g h : G) :
    paperComm g h = 1 ↔ Commute g h := by
  rw [paperComm_def]
  constructor
  · intro h1
    rw [Commute, SemiconjBy]
    calc g * h = (g * h) * (g⁻¹ * h⁻¹ * g * h)⁻¹ := by rw [h1, inv_one, mul_one]
      _ = h * g := by group
  · intro hc
    calc g⁻¹ * h⁻¹ * g * h = g⁻¹ * h⁻¹ * (g * h) := by simp only [mul_assoc]
      _ = g⁻¹ * h⁻¹ * (h * g) := by rw [hc.eq]
      _ = 1 := by group

theorem paperConj_mul (g₁ g₂ h : G) :
    paperConj (g₁ * g₂) h = paperConj g₁ h * paperConj g₂ h := by
  simp [paperConj_def, mul_assoc]

theorem paperConj_pow (g h : G) (k : ℕ) :
    paperConj (g ^ k) h = (paperConj g h) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, paperConj_mul, ih, pow_succ]

theorem paperConj_zpow (g h : G) (k : ℤ) :
    paperConj (g ^ k) h = (paperConj g h) ^ k := by
  cases k with
  | ofNat n => simp [paperConj_pow]
  | negSucc n =>
    simp only [zpow_negSucc, paperConj_def]
    have hpow := paperConj_pow g h (n + 1)
    rw [paperConj_def, paperConj_def] at hpow
    calc h⁻¹ * (g ^ (n + 1))⁻¹ * h = (h⁻¹ * g ^ (n + 1) * h)⁻¹ := by group
      _ = ((h⁻¹ * g * h) ^ (n + 1))⁻¹ := by rw [hpow]

theorem paperConj_paperConj (g h₁ h₂ : G) :
    paperConj (paperConj g h₁) h₂ = paperConj g (h₁ * h₂) := by
  simp [paperConj_def, mul_assoc]

/-- The $1$-indexed lower central series $\gamma_k(\Gamma)$: $\gamma_0(\Gamma) = \gamma_1(\Gamma) =
\Gamma$ and $\gamma_{k+1}(\Gamma) = [\gamma_k(\Gamma), \Gamma]$ for $k \ge 1$. -/
def lowerCentral (Γ : Type*) [Group Γ] : ℕ → Subgroup Γ
  | 0 => ⊤
  | k + 1 => (⊤ : Subgroup Γ).lowerCentralSeries k

/-- Definitional unfolding of `lowerCentral` at `k + 1`. -/
theorem lowerCentral_succ (Γ : Type*) [Group Γ] (k : ℕ) :
    lowerCentral Γ (k + 1) = (⊤ : Subgroup Γ).lowerCentralSeries k := rfl

@[simp, grind =]
theorem lowerCentral_zero (Γ : Type*) [Group Γ] : lowerCentral Γ 0 = ⊤ := rfl

@[simp, grind =]
theorem lowerCentral_one (Γ : Type*) [Group Γ] : lowerCentral Γ 1 = ⊤ := rfl

@[simp, grind =]
theorem lowerCentral_two (Γ : Type*) [Group Γ] :
    lowerCentral Γ 2 = _root_.commutator Γ := rfl

theorem lowerCentral_succ_succ (Γ : Type*) [Group Γ] (k : ℕ) :
    lowerCentral Γ (k + 2) = ⁅lowerCentral Γ (k + 1), ⊤⁆ := rfl

/-- Every term of `lowerCentral` is a normal subgroup. -/
instance lowerCentral_normal (Γ : Type*) [Group Γ] (k : ℕ) :
    (lowerCentral Γ k).Normal := by
  cases k with
  | zero => simp [lowerCentral_zero]
  | succ k => rw [lowerCentral_succ]; infer_instance

/-- The relative $p$-torsion subgroup $\Omega_p(\Gamma : N) = \langle g \in \Gamma \mid g^p \in N
\rangle$, equal to the preimage of $\Omega_1(\Gamma / N)$ when $N \trianglelefteq \Gamma$. -/
def omegaRel (p : ℕ) (Γ : Type*) [Group Γ] (N : Subgroup Γ) : Subgroup Γ :=
  Subgroup.closure {g : Γ | g ^ p ∈ N}

/-- Definitional unfolding of `omegaRel`. -/
theorem omegaRel_def (p : ℕ) (Γ : Type*) [Group Γ] (N : Subgroup Γ) :
    omegaRel p Γ N = Subgroup.closure {g : Γ | g ^ p ∈ N} := rfl

theorem mem_omegaRel_of_pow_mem {p : ℕ} {Γ : Type*} [Group Γ] {N : Subgroup Γ} {g : Γ}
    (hg : g ^ p ∈ N) : g ∈ omegaRel p Γ N :=
  Subgroup.subset_closure hg

theorem mem_omegaRel_two_of_sq_mem {Γ : Type*} [Group Γ] {N : Subgroup Γ} {g : Γ}
    (hg : g ^ 2 ∈ N) : g ∈ omegaRel 2 Γ N :=
  mem_omegaRel_of_pow_mem hg

@[simp, grind =]
theorem omegaRel_le_iff {p : ℕ} {Γ : Type*} [Group Γ] {N K : Subgroup Γ} :
    omegaRel p Γ N ≤ K ↔ ∀ g : Γ, g ^ p ∈ N → g ∈ K :=
  Subgroup.closure_le _

theorem le_omegaRel {p : ℕ} {Γ : Type*} [Group Γ] (N : Subgroup Γ) : N ≤ omegaRel p Γ N :=
  fun _ hg ↦ mem_omegaRel_of_pow_mem (N.pow_mem hg p)

theorem omegaRel_eq_comap_ohm (p : ℕ) (Γ : Type*) [Group Γ] (N : Subgroup Γ) [N.Normal] :
    omegaRel p Γ N = ((⊤ : Subgroup (Γ ⧸ N)).ohm p 1).comap (QuotientGroup.mk' N) := by
  refine le_antisymm ?_ ?_
  · rw [omegaRel_le_iff]
    intro g hg
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply]
    refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top _) ?_
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hg
  · intro g hg
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply] at hg
    have hle :
        ((⊤ : Subgroup (Γ ⧸ N)).ohm p 1) ≤ (omegaRel p Γ N).map (QuotientGroup.mk' N) := by
      rw [Subgroup.ohm_le_iff]
      intro q _ hqp
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      refine Subgroup.mem_map_of_mem _ (mem_omegaRel_of_pow_mem ?_)
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      simpa [pow_one] using hqp
    have hmem : (QuotientGroup.mk' N) g ∈ (omegaRel p Γ N).map (QuotientGroup.mk' N) := hle hg
    rcases Subgroup.mem_map.mp hmem with ⟨y, hy, hyq⟩
    have hker : g * y⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change (QuotientGroup.mk' N) g * ((QuotientGroup.mk' N) y)⁻¹ = 1
      rw [hyq, mul_inv_cancel]
    have hgy : g = (g * y⁻¹) * y := by group
    rw [hgy]
    exact Subgroup.mul_mem _ (le_omegaRel N hker) hy

/-- `omegaRel p Γ N` is normal in `Γ` whenever `N` is normal in `Γ`. -/
instance omegaRel_normal (p : ℕ) (Γ : Type*) [Group Γ] (N : Subgroup Γ) [N.Normal] :
    (omegaRel p Γ N).Normal := by
  rw [omegaRel_eq_comap_ohm]
  infer_instance

end Conventions

section AuxiliaryPresentations

/-- Relation set for the presented cyclic group of order $2^n$, $\langle u \mid u^{2^n} = 1
\rangle$. -/
def cyclicPowRels (n : ℕ) : Set (FreeGroup Unit) :=
  {FreeGroup.of () ^ (2 ^ n)}

/-- Presented cyclic group $C_{2^n} = \langle u \mid u^{2^n} = 1 \rangle$. -/
abbrev PresentedCyclicPow (n : ℕ) : Type := PresentedGroup (cyclicPowRels n)

/-- Canonical generator $u$ of `PresentedCyclicPow n`. -/
def cyclicPowU (n : ℕ) : PresentedCyclicPow n := PresentedGroup.of ()

@[simp, grind =]
theorem cyclicPowU_pow (n : ℕ) : cyclicPowU n ^ (2 ^ n) = 1 := by
  rw [cyclicPowU, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem rfl

/-- Verification that `cyclicPowRels n` holds in `Multiplicative (ZMod (2 ^ n))`. -/
theorem cyclicPowRels_check (n : ℕ) (r : FreeGroup Unit) (hr : r ∈ cyclicPowRels n) :
    FreeGroup.lift (fun () ↦ Multiplicative.ofAdd (1 : ZMod (2 ^ n))) r = 1 := by
  rcases hr with rfl
  rw [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
    ZMod.natCast_self, ofAdd_zero]

/-- Homomorphism `PresentedCyclicPow n →* Multiplicative (ZMod (2 ^ n))`. -/
def cyclicPowToZMod (n : ℕ) : PresentedCyclicPow n →* Multiplicative (ZMod (2 ^ n)) :=
  PresentedGroup.toGroup (cyclicPowRels_check n)

private lemma cyclicPowToZMod_u (n : ℕ) :
    cyclicPowToZMod n (cyclicPowU n) = Multiplicative.ofAdd (1 : ZMod (2 ^ n)) :=
  PresentedGroup.toGroup.of (cyclicPowRels_check n)

/-- Isomorphism `PresentedCyclicPow n ≃* Multiplicative (ZMod (2 ^ n))`. -/
def presentedCyclicPowEquiv (n : ℕ) : PresentedCyclicPow n ≃* Multiplicative (ZMod (2 ^ n)) where
  toFun := cyclicPowToZMod n
  invFun x := cyclicPowU n ^ x.toAdd.val
  left_inv g := by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    have hpow_mod : ∀ k : ℕ, cyclicPowU n ^ (k % 2 ^ n) = cyclicPowU n ^ k := by
      intro k
      conv_rhs =>
        rw [← Nat.mod_add_div k (2 ^ n), pow_add, pow_mul, cyclicPowU_pow, one_pow, mul_one]
    induction g using PresentedGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | one => simp
      | of u =>
        cases u
        have h1 : (1 : ZMod (2 ^ n)) = ((1 : ℕ) : ZMod (2 ^ n)) := (Nat.cast_one).symm
        have heq : cyclicPowToZMod n (PresentedGroup.mk (cyclicPowRels n) (FreeGroup.of ())) =
            Multiplicative.ofAdd (1 : ZMod (2 ^ n)) := cyclicPowToZMod_u n
        simp only [heq, toAdd_ofAdd, h1, ZMod.val_natCast, hpow_mod, pow_one]
        rfl
      | inv_of u =>
        cases u
        have hneg : (-1 : ZMod (2 ^ n)) = ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n)) := by
          rw [eq_comm, ← add_eq_zero_iff_eq_neg]
          have hadd : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n)) + 1 =
              ((2 ^ n - 1 + 1 : ℕ) : ZMod (2 ^ n)) := by push_cast; rfl
          rw [hadd, Nat.sub_add_cancel (Nat.one_le_two_pow (n := n)), ZMod.natCast_self]
        have heq : cyclicPowToZMod n (PresentedGroup.mk (cyclicPowRels n) (FreeGroup.of ())⁻¹) =
            Multiplicative.ofAdd (-1 : ZMod (2 ^ n)) := by
          rw [map_inv, map_inv]
          change (cyclicPowToZMod n (cyclicPowU n))⁻¹ = _
          rw [cyclicPowToZMod_u]
          rfl
        simp only [heq, toAdd_ofAdd, hneg, ZMod.val_natCast, hpow_mod]
        change cyclicPowU n ^ (2 ^ n - 1) = (cyclicPowU n)⁻¹
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow (n := n)), cyclicPowU_pow]
      | mul w₁ w₂ ih₁ ih₂ =>
        change cyclicPowU n ^ (cyclicPowToZMod n (PresentedGroup.mk (cyclicPowRels n) w₁ *
            PresentedGroup.mk (cyclicPowRels n) w₂)).toAdd.val =
          PresentedGroup.mk (cyclicPowRels n) w₁ * PresentedGroup.mk (cyclicPowRels n) w₂
        rw [map_mul, toAdd_mul, ZMod.val_add, hpow_mod, pow_add]
        exact congrArg₂ (· * ·) ih₁ ih₂
  right_inv x := by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    change cyclicPowToZMod n (cyclicPowU n ^ x.toAdd.val) = x
    rw [map_pow, cyclicPowToZMod_u, ← ofAdd_nsmul, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  map_mul' := (cyclicPowToZMod n).map_mul

@[simp, grind =]
theorem presentedCyclicPowEquiv_cyclicPowU (n : ℕ) :
    presentedCyclicPowEquiv n (cyclicPowU n) = Multiplicative.ofAdd (1 : ZMod (2 ^ n)) :=
  cyclicPowToZMod_u n

/-- Relation set for the presented cyclic group of order $4$, $\langle u \mid u^4 = 1 \rangle$. -/
abbrev cyclic4Rels : Set (FreeGroup Unit) := cyclicPowRels 2

/-- Presented cyclic group $K = \langle u \mid u^4 = 1 \rangle$. -/
abbrev PresentedCyclic : Type := PresentedCyclicPow 2

/-- Generator $u$ of `PresentedCyclic`. -/
def cyclicU : PresentedCyclic := cyclicPowU 2

@[simp, grind =]
theorem cyclicU_pow_four : cyclicU ^ 4 = 1 := cyclicPowU_pow 2

/-- Homomorphism `PresentedCyclic →* Multiplicative (ZMod 4)`. -/
def cyclicToZMod : PresentedCyclic →* Multiplicative (ZMod 4) := cyclicPowToZMod 2

/-- Isomorphism `PresentedCyclic ≃* Multiplicative (ZMod 4)`. -/
def presentedCyclicEquiv : PresentedCyclic ≃* Multiplicative (ZMod 4) := presentedCyclicPowEquiv 2

@[simp, grind =]
theorem presentedCyclicEquiv_cyclicU :
    presentedCyclicEquiv cyclicU = Multiplicative.ofAdd (1 : ZMod 4) :=
  presentedCyclicPowEquiv_cyclicPowU 2

/-- Generators for `PresentedD16`: `u` (index `0`), `v` (index `1`), `w` (index `2`). -/
def d16Rels : Set (FreeGroup (Fin 3)) :=
  { FreeGroup.of 0 ^ 2,
    FreeGroup.of 1 ^ 2,
    FreeGroup.of 2 ^ 4,
    (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 *
      (FreeGroup.of 2 ^ 2)⁻¹,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 1 *
      (FreeGroup.of 2 ^ 2)⁻¹ }

/-- Presented group $K = \langle u, v, w \mid u^2 = 1, v^2 = 1, w^4 = 1, [v, u] = w,
[w, u] = w^2, [w, v] = w^2 \rangle \cong D_{16}$. -/
abbrev PresentedD16 : Type := PresentedGroup d16Rels

/-- Generator $u$ of `PresentedD16`. -/
def d16U : PresentedD16 := PresentedGroup.of 0

/-- Generator $v$ of `PresentedD16`. -/
def d16V : PresentedD16 := PresentedGroup.of 1

/-- Generator $w$ of `PresentedD16`. -/
def d16W : PresentedD16 := PresentedGroup.of 2

private lemma d16_rel_eq_one {r : FreeGroup (Fin 3)} (hr : r ∈ d16Rels) :
    PresentedGroup.mk d16Rels r = 1 :=
  PresentedGroup.one_of_mem hr

@[simp, grind =]
theorem d16U_sq : d16U ^ 2 = 1 := by
  rw [d16U, PresentedGroup.of, ← map_pow]
  exact d16_rel_eq_one (Set.mem_insert _ _)

@[simp, grind =]
theorem d16V_sq : d16V ^ 2 = 1 := by
  rw [d16V, PresentedGroup.of, ← map_pow]
  exact d16_rel_eq_one (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

@[simp, grind =]
theorem d16W_pow_four : d16W ^ 4 = 1 := by
  rw [d16W, PresentedGroup.of, ← map_pow]
  exact d16_rel_eq_one (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

@[simp, grind =]
theorem d16_comm_vu : paperComm d16V d16U = d16W := by
  have hmem : (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 2)⁻¹ ∈ d16Rels :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))
  have h1 := d16_rel_eq_one hmem
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

@[simp, grind =]
theorem d16_comm_wu : paperComm d16W d16U = d16W ^ 2 := by
  have hmem : (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 *
      (FreeGroup.of 2 ^ 2)⁻¹ ∈ d16Rels :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h1 := d16_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact mul_inv_eq_one.mp h1

@[simp, grind =]
theorem d16_comm_wv : paperComm d16W d16V = d16W ^ 2 := by
  have hmem : (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 1 *
      (FreeGroup.of 2 ^ 2)⁻¹ ∈ d16Rels :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  have h1 := d16_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact mul_inv_eq_one.mp h1

/-- Generator assignment `Fin 3 → DihedralGroup 8`. -/
def d16GenToDihedral : Fin 3 → DihedralGroup 8
  | 0 => DihedralGroup.sr 0
  | 1 => DihedralGroup.sr 1
  | 2 => DihedralGroup.r 6

/-- Verification that `d16GenToDihedral` respects `d16Rels`. -/
theorem d16GenToDihedral_rels (r : FreeGroup (Fin 3)) (hr : r ∈ d16Rels) :
    FreeGroup.lift d16GenToDihedral r = 1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.isValue, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
      d16GenToDihedral] <;>
    decide

/-- Homomorphism `PresentedD16 →* DihedralGroup 8`. -/
def d16ToDihedral : PresentedD16 →* DihedralGroup 8 :=
  PresentedGroup.toGroup (f := d16GenToDihedral) d16GenToDihedral_rels

private lemma d16ToDihedral_u : d16ToDihedral d16U = DihedralGroup.sr 0 :=
  PresentedGroup.toGroup.of d16GenToDihedral_rels

private lemma d16ToDihedral_v : d16ToDihedral d16V = DihedralGroup.sr 1 :=
  PresentedGroup.toGroup.of d16GenToDihedral_rels

private lemma d16ToDihedral_w : d16ToDihedral d16W = DihedralGroup.r 6 :=
  PresentedGroup.toGroup.of d16GenToDihedral_rels

private lemma d16U_inv_eq : d16U⁻¹ = d16U :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using d16U_sq)

private lemma d16V_inv_eq : d16V⁻¹ = d16V :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using d16V_sq)

private lemma d16_u_mul_v_eq : d16U * d16V = d16V * d16U * d16W⁻¹ := by
  have h : d16V⁻¹ * d16U⁻¹ * d16V * d16U = d16W := d16_comm_vu
  rw [d16U_inv_eq, d16V_inv_eq] at h
  have h1 : d16V * d16U * d16W⁻¹ = d16U * d16V := by
    calc d16V * d16U * d16W⁻¹
        = d16V * d16U * (d16V * d16U * d16V * d16U)⁻¹ := by rw [← h]
      _ = d16V * d16U * (d16U⁻¹ * d16V⁻¹ * d16U⁻¹ * d16V⁻¹) := by group
      _ = d16V * d16U * (d16U * d16V * d16U * d16V) := by
          rw [d16U_inv_eq, d16V_inv_eq]
      _ = d16V * (d16U ^ 2) * d16V * d16U * d16V := by simp only [sq, mul_assoc]
      _ = (d16V ^ 2) * d16U * d16V := by rw [d16U_sq, mul_one, sq, mul_assoc]
      _ = d16U * d16V := by rw [d16V_sq, one_mul]
  exact h1.symm

private lemma d16_uv_sq : (d16U * d16V) ^ 2 = d16W⁻¹ := by
  rw [sq, mul_assoc d16U d16V (d16U * d16V), d16_u_mul_v_eq]
  calc d16U * (d16V * (d16V * d16U * d16W⁻¹))
      = (d16U * (d16V ^ 2 * d16U)) * d16W⁻¹ := by simp only [sq, mul_assoc]
    _ = d16U ^ 2 * d16W⁻¹ := by rw [d16V_sq, one_mul, sq]
    _ = d16W⁻¹ := by rw [d16U_sq, one_mul]

private lemma d16_u_mul_v_pow8 : (d16U * d16V) ^ 8 = 1 := by
  have h4 : (d16U * d16V) ^ 4 = d16W ^ 2 := by
    calc (d16U * d16V) ^ 4 = ((d16U * d16V) ^ 2) ^ 2 := by group
      _ = (d16W⁻¹) ^ 2 := by rw [d16_uv_sq]
      _ = (d16W ^ 2)⁻¹ := by rw [inv_pow]
      _ = d16W ^ 2 := by
        rw [inv_eq_iff_mul_eq_one]
        calc d16W ^ 2 * d16W ^ 2 = d16W ^ 4 := by group
          _ = 1 := d16W_pow_four
  calc (d16U * d16V) ^ 8 = ((d16U * d16V) ^ 4) ^ 2 := by group
    _ = (d16W ^ 2) ^ 2 := by rw [h4]
    _ = d16W ^ 4 := by group
    _ = 1 := d16W_pow_four

private lemma d16_conj_uv_u : d16U * (d16U * d16V) * d16U⁻¹ = (d16U * d16V)⁻¹ := by
  rw [d16U_inv_eq]
  have h : (d16U * (d16U * d16V) * d16U) * (d16U * d16V) = 1 := by
    calc (d16U * (d16U * d16V) * d16U) * (d16U * d16V)
        = (d16U ^ 2) * d16V * (d16U ^ 2) * d16V := by simp only [sq, mul_assoc]
      _ = d16V ^ 2 := by rw [d16U_sq, one_mul, mul_one, sq]
      _ = 1 := d16V_sq
  exact eq_inv_of_mul_eq_one_left h

/-- Homomorphism `DihedralGroup 8 →* PresentedD16`. -/
def dihedral8ToD16 : DihedralGroup 8 →* PresentedD16 where
  toFun
    | .r i => (d16U * d16V) ^ i.val
    | .sr i => d16U * (d16U * d16V) ^ i.val
  map_one' := by change (d16U * d16V) ^ (0 : ZMod 8).val = 1; simp
  map_mul' x y := by
    have hpow8 : ∀ (g : PresentedD16), g ^ 8 = 1 → ∀ a b : ZMod 8,
        g ^ (a + b).val = g ^ a.val * g ^ b.val := by
      intro g hg8 a b
      rw [ZMod.val_add]
      have hmod : (a.val + b.val) % 8 + 8 * ((a.val + b.val) / 8) = a.val + b.val := by omega
      conv_rhs => rw [← pow_add, ← hmod, pow_add, pow_mul, hg8, one_pow, mul_one]
    have hpow_neg : ∀ (g : PresentedD16), g ^ 8 = 1 → ∀ a : ZMod 8,
        g ^ (-a).val = (g ^ a.val)⁻¹ := by
      intro g hg8 a
      apply eq_inv_of_mul_eq_one_left
      rw [← hpow8 g hg8 (-a) a, neg_add_cancel, ZMod.val_zero, pow_zero]
    have hconj_pow : ∀ k : ℕ, (d16U * d16V) ^ k * d16U = d16U * ((d16U * d16V) ^ k)⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (d16U * d16V) ^ (k + 1) * d16U =
            (d16U * d16V) * ((d16U * d16V) ^ k * d16U) := by
          rw [pow_succ', mul_assoc]
        have hc2 : (d16U * d16V) * d16U = d16U * (d16U * d16V)⁻¹ := by
          rw [← d16_conj_uv_u, d16U_inv_eq]
          calc (d16U * d16V) * d16U = 1 * ((d16U * d16V) * d16U) := (one_mul _).symm
            _ = d16U ^ 2 * ((d16U * d16V) * d16U) := by rw [d16U_sq]
            _ = d16U * (d16U * (d16U * d16V) * d16U) := by simp only [sq, mul_assoc]
        rw [hstep, ih]
        calc (d16U * d16V) * (d16U * ((d16U * d16V) ^ k)⁻¹)
            = ((d16U * d16V) * d16U) * ((d16U * d16V) ^ k)⁻¹ := by simp only [mul_assoc]
          _ = (d16U * (d16U * d16V)⁻¹) * ((d16U * d16V) ^ k)⁻¹ := by rw [hc2]
          _ = d16U * ((d16U * d16V)⁻¹ * ((d16U * d16V) ^ k)⁻¹) := by simp only [mul_assoc]
          _ = d16U * (((d16U * d16V) ^ k * (d16U * d16V))⁻¹) := by
              rw [← mul_inv_rev]
          _ = d16U * ((d16U * d16V) ^ (k + 1))⁻¹ := by rw [← pow_succ]
    rcases x with i | i <;> rcases y with j | j
    · simp only [DihedralGroup.r_mul_r]
      exact hpow8 _ d16_u_mul_v_pow8 i j
    · simp only [DihedralGroup.r_mul_sr]
      have hr : (d16U * d16V) ^ (j - i).val =
          ((d16U * d16V) ^ i.val)⁻¹ * (d16U * d16V) ^ j.val := by
        rw [sub_eq_neg_add, hpow8 _ d16_u_mul_v_pow8 (-i) j, hpow_neg _ d16_u_mul_v_pow8 i]
      calc d16U * (d16U * d16V) ^ (j - i).val
          = d16U * ((d16U * d16V) ^ i.val)⁻¹ * (d16U * d16V) ^ j.val := by
              rw [hr, mul_assoc]
        _ = ((d16U * d16V) ^ i.val * d16U) * (d16U * d16V) ^ j.val := by
              rw [hconj_pow i.val]
        _ = (d16U * d16V) ^ i.val * (d16U * (d16U * d16V) ^ j.val) := by
              rw [mul_assoc]
    · simp only [DihedralGroup.sr_mul_r, mul_assoc]
      rw [hpow8 _ d16_u_mul_v_pow8 i j]
    · simp only [DihedralGroup.sr_mul_sr]
      have hr : (d16U * d16V) ^ (j - i).val =
          ((d16U * d16V) ^ i.val)⁻¹ * (d16U * d16V) ^ j.val := by
        rw [sub_eq_neg_add, hpow8 _ d16_u_mul_v_pow8 (-i) j, hpow_neg _ d16_u_mul_v_pow8 i]
      symm
      calc (d16U * (d16U * d16V) ^ i.val) * (d16U * (d16U * d16V) ^ j.val)
          = d16U * ((d16U * d16V) ^ i.val * d16U) * (d16U * d16V) ^ j.val := by group
        _ = d16U ^ 2 * ((d16U * d16V) ^ i.val)⁻¹ * (d16U * d16V) ^ j.val := by
              rw [hconj_pow i.val, ← mul_assoc d16U d16U, ← sq]
        _ = ((d16U * d16V) ^ i.val)⁻¹ * (d16U * d16V) ^ j.val := by rw [d16U_sq, one_mul]
        _ = (d16U * d16V) ^ (j - i).val := hr.symm

/-- Isomorphism `PresentedD16 ≃* DihedralGroup 8`. -/
def presentedD16Equiv : PresentedD16 ≃* DihedralGroup 8 where
  toFun := d16ToDihedral
  invFun := dihedral8ToD16
  left_inv g := by
    have h1 : (dihedral8ToD16.comp d16ToDihedral) = MonoidHom.id PresentedD16 := by
      apply PresentedGroup.ext
      intro j
      fin_cases j
      · change dihedral8ToD16 (d16ToDihedral d16U) = d16U
        rw [d16ToDihedral_u]
        change d16U * (d16U * d16V) ^ (0 : ZMod 8).val = d16U
        simp
      · change dihedral8ToD16 (d16ToDihedral d16V) = d16V
        rw [d16ToDihedral_v]
        change d16U * (d16U * d16V) ^ (1 : ZMod 8).val = d16V
        have hv1 : (1 : ZMod 8).val = 1 := by decide
        rw [hv1, pow_one]
        calc d16U * (d16U * d16V) = d16U ^ 2 * d16V := by rw [← mul_assoc, ← sq]
          _ = d16V := by rw [d16U_sq, one_mul]
      · change dihedral8ToD16 (d16ToDihedral d16W) = d16W
        rw [d16ToDihedral_w]
        change (d16U * d16V) ^ (6 : ZMod 8).val = d16W
        have hv6 : (6 : ZMod 8).val = 6 := by decide
        rw [hv6]
        have h6 : (d16U * d16V) ^ 6 = ((d16U * d16V) ^ 2) ^ 3 := by group
        rw [h6, d16_uv_sq, inv_pow]
        apply inv_eq_of_mul_eq_one_right
        calc d16W * d16W ^ 3 = d16W ^ 4 := by group
          _ = 1 := d16W_pow_four
    exact DFunLike.congr_fun h1 g
  right_inv x := by
    have h2 : (d16ToDihedral.comp dihedral8ToD16) = MonoidHom.id (DihedralGroup 8) := by
      ext y
      rcases y with i | i
      · change d16ToDihedral ((d16U * d16V) ^ i.val) = DihedralGroup.r i
        rw [map_pow, map_mul, d16ToDihedral_u, d16ToDihedral_v]
        simp [DihedralGroup.sr_mul_sr]
      · change d16ToDihedral (d16U * (d16U * d16V) ^ i.val) = DihedralGroup.sr i
        rw [map_mul, map_pow, map_mul, d16ToDihedral_u, d16ToDihedral_v]
        simp [DihedralGroup.sr_mul_sr]
    exact DFunLike.congr_fun h2 x
  map_mul' := d16ToDihedral.map_mul

@[simp, grind =]
theorem presentedD16Equiv_u : presentedD16Equiv d16U = DihedralGroup.sr 0 :=
  d16ToDihedral_u

@[simp, grind =]
theorem presentedD16Equiv_v : presentedD16Equiv d16V = DihedralGroup.sr 1 :=
  d16ToDihedral_v

@[simp, grind =]
theorem presentedD16Equiv_w : presentedD16Equiv d16W = DihedralGroup.r 6 :=
  d16ToDihedral_w

theorem natCard_presentedD16 : Nat.card PresentedD16 = 16 := by
  rw [Nat.card_congr presentedD16Equiv.toEquiv, DihedralGroup.nat_card]

/-- `PresentedD16` is a finite group of order $16$. -/
instance finite_presentedD16 : Finite PresentedD16 :=
  (Equiv.finite_iff presentedD16Equiv.toEquiv).mpr inferInstance

theorem natCard_presentedCyclicPow (n : ℕ) : Nat.card (PresentedCyclicPow n) = 2 ^ n := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  rw [Nat.card_congr (presentedCyclicPowEquiv n).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- `PresentedCyclicPow n` is a finite group of order $2^n$. -/
instance finite_presentedCyclicPow (n : ℕ) : Finite (PresentedCyclicPow n) := by
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  exact (Equiv.finite_iff (presentedCyclicPowEquiv n).toEquiv).mpr inferInstance

theorem natCard_presentedCyclic : Nat.card PresentedCyclic = 4 :=
  natCard_presentedCyclicPow 2

end AuxiliaryPresentations

section Presentations

/-- Generators `0, 1, 2` correspond to `x, y, z` for $G$ and `a, b, c` for $H$.
The relation set for $G(n, m, \ell)$ is:
$x^{2^n} = 1$, $y^{2^m} = 1$, $z^{2^\ell} = 1$, $[y, x] = z$, $[z, x] = z^{-2}$,
$[z, y] = z^{-2}$. -/
def groupGRels (n m ℓ : ℕ) : Set (FreeGroup (Fin 3)) :=
  { FreeGroup.of 0 ^ (2 ^ n),
    FreeGroup.of 1 ^ (2 ^ m),
    FreeGroup.of 2 ^ (2 ^ ℓ),
    (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 2 ^ 2,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 2 ^ 2 }

/-- The relation set for $H(n, m, \ell)$ is:
$a^{2^n} = 1$, $b^{2^m} = a^{2^m}$, $c^{2^\ell} = 1$, $[b, a] = c$, $[c, a] = c^{-2}$,
$[c, b] = c^{-2}$. -/
def groupHRels (n m ℓ : ℕ) : Set (FreeGroup (Fin 3)) :=
  { FreeGroup.of 0 ^ (2 ^ n),
    FreeGroup.of 1 ^ (2 ^ m) * (FreeGroup.of 0 ^ (2 ^ m))⁻¹,
    FreeGroup.of 2 ^ (2 ^ ℓ),
    (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 * FreeGroup.of 2 ^ 2,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 2 ^ 2 }

/-- Presented group $G(n, m, \ell)$. -/
abbrev GroupG (n m ℓ : ℕ) : Type := PresentedGroup (groupGRels n m ℓ)

/-- Presented group $H(n, m, \ell)$. -/
abbrev GroupH (n m ℓ : ℕ) : Type := PresentedGroup (groupHRels n m ℓ)

/-- Canonical generator $x$ of `GroupG n m ℓ`. -/
def genX (n m ℓ : ℕ) : GroupG n m ℓ := PresentedGroup.of 0

/-- Canonical generator $y$ of `GroupG n m ℓ`. -/
def genY (n m ℓ : ℕ) : GroupG n m ℓ := PresentedGroup.of 1

/-- Canonical generator $z$ of `GroupG n m ℓ`. -/
def genZ (n m ℓ : ℕ) : GroupG n m ℓ := PresentedGroup.of 2

/-- Canonical generator $a$ of `GroupH n m ℓ`. -/
def genA (n m ℓ : ℕ) : GroupH n m ℓ := PresentedGroup.of 0

/-- Canonical generator $b$ of `GroupH n m ℓ`. -/
def genB (n m ℓ : ℕ) : GroupH n m ℓ := PresentedGroup.of 1

/-- Canonical generator $c$ of `GroupH n m ℓ`. -/
def genC (n m ℓ : ℕ) : GroupH n m ℓ := PresentedGroup.of 2

private lemma groupG_rel_eq_one {n m ℓ : ℕ} {r : FreeGroup (Fin 3)}
    (hr : r ∈ groupGRels n m ℓ) : PresentedGroup.mk (groupGRels n m ℓ) r = 1 :=
  PresentedGroup.one_of_mem hr

private lemma groupH_rel_eq_one {n m ℓ : ℕ} {r : FreeGroup (Fin 3)}
    (hr : r ∈ groupHRels n m ℓ) : PresentedGroup.mk (groupHRels n m ℓ) r = 1 :=
  PresentedGroup.one_of_mem hr

@[simp, grind =]
theorem genX_pow (n m ℓ : ℕ) : genX n m ℓ ^ (2 ^ n) = 1 := by
  rw [genX, PresentedGroup.of, ← map_pow]
  exact groupG_rel_eq_one (Set.mem_insert _ _)

@[simp, grind =]
theorem genY_pow (n m ℓ : ℕ) : genY n m ℓ ^ (2 ^ m) = 1 := by
  rw [genY, PresentedGroup.of, ← map_pow]
  exact groupG_rel_eq_one (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

@[simp, grind =]
theorem genZ_pow (n m ℓ : ℕ) : genZ n m ℓ ^ (2 ^ ℓ) = 1 := by
  rw [genZ, PresentedGroup.of, ← map_pow]
  exact groupG_rel_eq_one (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

@[simp, grind =]
theorem paperComm_genY_genX (n m ℓ : ℕ) : paperComm (genY n m ℓ) (genX n m ℓ) = genZ n m ℓ := by
  have hmem : (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 2)⁻¹ ∈ groupGRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))
  have h1 := groupG_rel_eq_one hmem
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

@[simp, grind =]
theorem paperComm_genZ_genX (n m ℓ : ℕ) :
    paperComm (genZ n m ℓ) (genX n m ℓ) = (genZ n m ℓ ^ 2)⁻¹ := by
  have hmem : (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 *
      FreeGroup.of 2 ^ 2 ∈ groupGRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h1 := groupG_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact eq_inv_of_mul_eq_one_left h1

@[simp, grind =]
theorem paperComm_genZ_genY (n m ℓ : ℕ) :
    paperComm (genZ n m ℓ) (genY n m ℓ) = (genZ n m ℓ ^ 2)⁻¹ := by
  have hmem : (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 1 *
      FreeGroup.of 2 ^ 2 ∈ groupGRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  have h1 := groupG_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact eq_inv_of_mul_eq_one_left h1

@[simp, grind =]
theorem genA_pow (n m ℓ : ℕ) : genA n m ℓ ^ (2 ^ n) = 1 := by
  rw [genA, PresentedGroup.of, ← map_pow]
  exact groupH_rel_eq_one (Set.mem_insert _ _)

@[simp, grind =]
theorem genB_pow (n m ℓ : ℕ) : genB n m ℓ ^ (2 ^ m) = genA n m ℓ ^ (2 ^ m) := by
  have hmem : FreeGroup.of 1 ^ (2 ^ m) * (FreeGroup.of 0 ^ (2 ^ m))⁻¹ ∈ groupHRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have h1 := groupH_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact mul_inv_eq_one.mp h1

@[simp, grind =]
theorem genC_pow (n m ℓ : ℕ) : genC n m ℓ ^ (2 ^ ℓ) = 1 := by
  rw [genC, PresentedGroup.of, ← map_pow]
  exact groupH_rel_eq_one (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

@[simp, grind =]
theorem paperComm_genB_genA (n m ℓ : ℕ) : paperComm (genB n m ℓ) (genA n m ℓ) = genC n m ℓ := by
  have hmem : (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 2)⁻¹ ∈ groupHRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))
  have h1 := groupH_rel_eq_one hmem
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

@[simp, grind =]
theorem paperComm_genC_genA (n m ℓ : ℕ) :
    paperComm (genC n m ℓ) (genA n m ℓ) = (genC n m ℓ ^ 2)⁻¹ := by
  have hmem : (FreeGroup.of 2)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2 * FreeGroup.of 0 *
      FreeGroup.of 2 ^ 2 ∈ groupHRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have h1 := groupH_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact eq_inv_of_mul_eq_one_left h1

@[simp, grind =]
theorem paperComm_genC_genB (n m ℓ : ℕ) :
    paperComm (genC n m ℓ) (genB n m ℓ) = (genC n m ℓ ^ 2)⁻¹ := by
  have hmem : (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 * FreeGroup.of 1 *
      FreeGroup.of 2 ^ 2 ∈ groupHRels n m ℓ :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  have h1 := groupH_rel_eq_one hmem
  simp only [map_mul, map_inv, map_pow] at h1
  exact eq_inv_of_mul_eq_one_left h1

theorem closure_groupG_eq_top (n m ℓ : ℕ) :
    Subgroup.closure ({genX n m ℓ, genY n m ℓ, genZ n m ℓ} : Set (GroupG n m ℓ)) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of (groupGRels n m ℓ)]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [genX, genY, genZ]

theorem closure_groupH_eq_top (n m ℓ : ℕ) :
    Subgroup.closure ({genA n m ℓ, genB n m ℓ, genC n m ℓ} : Set (GroupH n m ℓ)) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of (groupHRels n m ℓ)]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [genA, genB, genC]

end Presentations

section ConjugationAndPowerFormulas

variable {Γ : Type*} [Group Γ]

theorem paperConj_eq_inv_of_paperComm_eq_inv_sq {z g : Γ} (hc : paperComm z g = (z ^ 2)⁻¹) :
    paperConj z g = z⁻¹ := by
  rw [paperConj_eq_mul_paperComm, hc, sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

theorem paperConj_inv_eq_inv_of_paperConj_eq_inv {z g : Γ} (hconj : paperConj z g = z⁻¹) :
    paperConj z g⁻¹ = z⁻¹ := by
  have h : g⁻¹ * z * g = z⁻¹ := hconj
  calc paperConj z g⁻¹ = (g⁻¹)⁻¹ * z * g⁻¹ := rfl
    _ = g * z * g⁻¹ := by rw [inv_inv]
    _ = g * (z⁻¹)⁻¹ * g⁻¹ := by rw [inv_inv]
    _ = g * (g⁻¹ * z * g)⁻¹ * g⁻¹ := by rw [h]
    _ = z⁻¹ := by group

theorem paperConj_sq_eq_self_of_paperConj_eq_inv {z g : Γ} (hconj : paperConj z g = z⁻¹) :
    paperConj z (g ^ 2) = z := by
  calc paperConj z (g ^ 2) = paperConj z (g * g) := by rw [sq]
    _ = paperConj (paperConj z g) g := (paperConj_paperConj z g g).symm
    _ = paperConj z⁻¹ g := by rw [hconj]
    _ = g⁻¹ * z⁻¹ * g := rfl
    _ = (g⁻¹ * z * g)⁻¹ := by group
    _ = (paperConj z g)⁻¹ := rfl
    _ = (z⁻¹)⁻¹ := by rw [hconj]
    _ = z := inv_inv z

theorem commute_sq_of_paperConj_eq_inv {z g : Γ} (hconj : paperConj z g = z⁻¹) :
    Commute z (g ^ 2) := by
  have h := paperConj_sq_eq_self_of_paperConj_eq_inv hconj
  rw [paperConj_def] at h
  rw [Commute, SemiconjBy]
  calc z * g ^ 2 = (g ^ 2) * ((g ^ 2)⁻¹ * z * g ^ 2) := by group
    _ = g ^ 2 * z := by rw [h]

end ConjugationAndPowerFormulas

section ConcreteModels

/-! ### Concrete semidirect-product models `ModelG` and `ModelH` of order $2^{n + m + \ell}$ -/

/-- Exact sign function $(-1)^t$ on $\mathbb{Z} / 2^k \mathbb{Z}$ as a ring sign `1` or `-1` in
`ZMod (2 ^ ℓ)`. -/
def paritySign (ℓ : ℕ) (t : ℕ) : ZMod (2 ^ ℓ) :=
  if Even t then 1 else -1

private lemma paritySign_add {ℓ : ℕ} (s t : ℕ) :
    paritySign ℓ (s + t) = paritySign ℓ s * paritySign ℓ t := by
  simp only [paritySign, Nat.even_add]
  by_cases hs : Even s <;> by_cases ht : Even t <;> simp [hs, ht]

private lemma paritySign_sq {ℓ : ℕ} (t : ℕ) :
    paritySign ℓ t * paritySign ℓ t = 1 := by
  simp only [paritySign]
  split_ifs <;> simp

/-- Sign function depending only on the parity of `i : ZMod (2 ^ k)` when $1 \le k$. -/
def zmodParitySign (k ℓ : ℕ) (i : ZMod (2 ^ k)) : ZMod (2 ^ ℓ) :=
  paritySign ℓ i.val

/-- Definitional unfolding of `zmodParitySign` in terms of `Even i.val`. -/
theorem zmodParitySign_def (k ℓ : ℕ) (i : ZMod (2 ^ k)) :
    zmodParitySign k ℓ i = if Even i.val then 1 else -1 := rfl

@[simp, grind =]
theorem zmodParitySign_zero (k ℓ : ℕ) :
    zmodParitySign k ℓ 0 = 1 := by
  simp [zmodParitySign_def]

theorem zmodParitySign_one {k ℓ : ℕ} (hk : 1 ≤ k) :
    zmodParitySign k ℓ 1 = -1 := by
  have h1 : (1 : ℕ) < 2 ^ k := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have : Fact (1 < 2 ^ k) := ⟨h1⟩
  simp [zmodParitySign_def, ZMod.val_one]

private lemma zmodParitySign_add {k ℓ : ℕ} (hk : 1 ≤ k) (i j : ZMod (2 ^ k)) :
    zmodParitySign k ℓ (i + j) = zmodParitySign k ℓ i * zmodParitySign k ℓ j := by
  have hne : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have : NeZero (2 ^ k) := ⟨hne⟩
  simp only [zmodParitySign]
  rw [ZMod.val_add]
  obtain ⟨q, hq⟩ : ∃ q, (i.val + j.val) % (2 ^ k) + 2 ^ k * q = i.val + j.val :=
    ⟨(i.val + j.val) / 2 ^ k, Nat.mod_add_div (i.val + j.val) (2 ^ k)⟩
  have heq : paritySign ℓ ((i.val + j.val) % (2 ^ k) + 2 ^ k * q) =
      paritySign ℓ (i.val + j.val) := by rw [hq]
  have heven2 : Even (2 ^ k * q) := (Even.pow_of_ne_zero (by decide) (by omega)).mul_right q
  rw [paritySign_add, show paritySign ℓ (2 ^ k * q) = 1 from by simp [paritySign, heven2],
    mul_one, paritySign_add] at heq
  exact heq

private lemma zmodParitySign_sq {k ℓ : ℕ} (i : ZMod (2 ^ k)) :
    zmodParitySign k ℓ i * zmodParitySign k ℓ i = 1 :=
  paritySign_sq i.val

/-- Geometric-sum cocycle `0` if `i.val` is even and `1` if `i.val` is odd. -/
def parityBit (k ℓ : ℕ) (i : ZMod (2 ^ k)) : ZMod (2 ^ ℓ) :=
  if Even i.val then 0 else 1

/-- Definitional unfolding of `parityBit`. -/
theorem parityBit_def (k ℓ : ℕ) (i : ZMod (2 ^ k)) :
    parityBit k ℓ i = if Even i.val then 0 else 1 := rfl

@[simp, grind =]
theorem parityBit_zero (k ℓ : ℕ) : parityBit k ℓ 0 = 0 := by
  simp [parityBit_def]

theorem parityBit_one {k ℓ : ℕ} (hk : 1 ≤ k) : parityBit k ℓ 1 = 1 := by
  have h1 : (1 : ℕ) < 2 ^ k := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have : Fact (1 < 2 ^ k) := ⟨h1⟩
  simp [parityBit_def, ZMod.val_one]

private lemma paritySign_mul_parityBit_add {k ℓ : ℕ} (hk : 1 ≤ k) (i j : ZMod (2 ^ k)) :
    parityBit k ℓ i + zmodParitySign k ℓ i * parityBit k ℓ j = parityBit k ℓ (i + j) := by
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hne : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have : NeZero (2 ^ k) := ⟨hne⟩
  simp only [parityBit, zmodParitySign, paritySign]
  rw [ZMod.val_add]
  have heven : Even ((i.val + j.val) % 2 ^ k) ↔ (Even i.val ↔ Even j.val) := by
    rw [Nat.even_iff, Nat.mod_mod_of_dvd _ h2dvd, ← Nat.even_iff, Nat.even_add]
  by_cases hi : Even i.val <;> by_cases hj : Even j.val
  · have hij : Even ((i.val + j.val) % 2 ^ k) := heven.mpr (by simp [hi, hj])
    simp [hi, hj, hij]
  · have hij : ¬ Even ((i.val + j.val) % 2 ^ k) := by rw [heven]; simp [hi, hj]
    simp [hi, hj, hij]
  · have hij : ¬ Even ((i.val + j.val) % 2 ^ k) := by rw [heven]; simp [hi, hj]
    simp [hi, hj, hij]
  · have hij : Even ((i.val + j.val) % 2 ^ k) := heven.mpr (by simp [hi, hj])
    simp [hi, hj, hij]

/-- Concrete model of $G(n, m, \ell)$ on `ZMod (2 ^ n) × ZMod (2 ^ m) × ZMod (2 ^ ℓ)`,
realizing `(i, j, k)` as $x^i y^j z^k$ when $1 \le n, m$. -/
@[ext]
structure ModelG (n m ℓ : ℕ) where
  /-- Exponent of $x$ modulo $2^n$. -/
  xExp : ZMod (2 ^ n)
  /-- Exponent of $y$ modulo $2^m$. -/
  yExp : ZMod (2 ^ m)
  /-- Exponent of $z$ modulo $2^\ell$. -/
  zExp : ZMod (2 ^ ℓ)
  deriving DecidableEq

/-- Concrete model of $H(n, m, \ell)$ on `ZMod (2 ^ n) × ZMod (2 ^ m) × ZMod (2 ^ ℓ)`,
realizing `(i, j, k)` as $a^i b^j c^k$ when $1 \le m \le n$ with carry $b^{2^m} = a^{2^m}$. -/
@[ext]
structure ModelH (n m ℓ : ℕ) where
  /-- Exponent of $a$ modulo $2^n$. -/
  aExp : ZMod (2 ^ n)
  /-- Exponent of $b$ modulo $2^m$. -/
  bExp : ZMod (2 ^ m)
  /-- Exponent of $c$ modulo $2^\ell$. -/
  cExp : ZMod (2 ^ ℓ)
  deriving DecidableEq

private lemma zmodParitySign_eq_one_sub_two_mul_parityBit (k ℓ : ℕ) (i : ZMod (2 ^ k)) :
    zmodParitySign k ℓ i = 1 - 2 * parityBit k ℓ i := by
  simp only [zmodParitySign, paritySign, parityBit]
  split_ifs <;> ring

private lemma parityBit_mul_two_add_eq {k ℓ : ℕ} (hk : 1 ≤ k) (i j : ZMod (2 ^ k)) :
    parityBit k ℓ (i + j) =
      parityBit k ℓ i + parityBit k ℓ j - 2 * parityBit k ℓ i * parityBit k ℓ j := by
  rw [← paritySign_mul_parityBit_add hk i j, zmodParitySign_eq_one_sub_two_mul_parityBit]
  ring

private lemma parityBit_sq {k ℓ : ℕ} (i : ZMod (2 ^ k)) :
    parityBit k ℓ i * parityBit k ℓ i = parityBit k ℓ i := by
  simp only [parityBit]
  split_ifs <;> ring

/-- Concrete model multiplication on `ModelG n m ℓ`. -/
def modelGMul {n m ℓ : ℕ} (u v : ModelG n m ℓ) : ModelG n m ℓ :=
  ⟨u.xExp + v.xExp, u.yExp + v.yExp,
    zmodParitySign m ℓ v.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ v.xExp) +
      zmodParitySign n ℓ v.xExp * zmodParitySign m ℓ v.yExp * u.zExp + v.zExp⟩

@[simp, grind =]
theorem modelGMul_xExp {n m ℓ : ℕ} (u v : ModelG n m ℓ) :
    (modelGMul u v).xExp = u.xExp + v.xExp := rfl

@[simp, grind =]
theorem modelGMul_yExp {n m ℓ : ℕ} (u v : ModelG n m ℓ) :
    (modelGMul u v).yExp = u.yExp + v.yExp := rfl

@[simp, grind =]
theorem modelGMul_zExp {n m ℓ : ℕ} (u v : ModelG n m ℓ) :
    (modelGMul u v).zExp =
      zmodParitySign m ℓ v.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ v.xExp) +
        zmodParitySign n ℓ v.xExp * zmodParitySign m ℓ v.yExp * u.zExp + v.zExp := rfl

/-- Concrete model inverse on `ModelG n m ℓ`. -/
def modelGInv {n m ℓ : ℕ} (u : ModelG n m ℓ) : ModelG n m ℓ :=
  ⟨-u.xExp, -u.yExp,
    -(zmodParitySign m ℓ u.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) +
      zmodParitySign n ℓ u.xExp * zmodParitySign m ℓ u.yExp * u.zExp)⟩

/-- Associativity of `modelGMul` when $1 \le n, m$. -/
theorem modelG_mul_assoc {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u v w : ModelG n m ℓ) :
    modelGMul (modelGMul u v) w = modelGMul u (modelGMul v w) := by
  ext <;> simp only [modelGMul]
  · ring
  · ring
  · rw [zmodParitySign_add hn, zmodParitySign_add hm, parityBit_mul_two_add_eq hm,
      parityBit_mul_two_add_eq hn]
    simp only [zmodParitySign_eq_one_sub_two_mul_parityBit]
    ring

/-- Left identity of `modelGMul`. -/
theorem modelG_one_mul {n m ℓ : ℕ} (u : ModelG n m ℓ) :
    modelGMul ⟨0, 0, 0⟩ u = u := by
  ext <;> simp [modelGMul, parityBit_zero]

/-- Right identity of `modelGMul`. -/
theorem modelG_mul_one {n m ℓ : ℕ} (u : ModelG n m ℓ) :
    modelGMul u ⟨0, 0, 0⟩ = u := by
  ext <;> simp [modelGMul, parityBit_zero, zmodParitySign_zero]

private lemma even_val_neg {k : ℕ} (_hk : 1 ≤ k) (i : ZMod (2 ^ k)) :
    Even (-i).val ↔ Even i.val := by
  have hne : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have : NeZero (2 ^ k) := ⟨hne⟩
  by_cases hi : i = 0
  · subst hi; simp
  · have : NeZero i := ⟨hi⟩
    rw [ZMod.val_neg_of_ne_zero i]
    have h2 : Even (2 ^ k) := Even.pow_of_ne_zero (by decide) (by omega)
    have hle : i.val ≤ 2 ^ k := i.val_le
    rw [Nat.even_sub hle]
    simp [h2]

private lemma parityBit_neg {k ℓ : ℕ} (hk : 1 ≤ k) (i : ZMod (2 ^ k)) :
    parityBit k ℓ (-i) = parityBit k ℓ i := by
  simp only [parityBit, even_val_neg hk i]

/-- Left inverse law of `modelGInv` and `modelGMul`. -/
theorem modelG_inv_mul_cancel {n m ℓ : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : ModelG n m ℓ) :
    modelGMul (modelGInv u) u = ⟨0, 0, 0⟩ := by
  ext <;> simp only [modelGMul, modelGInv, neg_add_cancel]
  rw [parityBit_neg hm u.yExp]
  have hsx := zmodParitySign_sq (k := n) (ℓ := ℓ) u.xExp
  have hsy := zmodParitySign_sq (k := m) (ℓ := ℓ) u.yExp
  calc zmodParitySign m ℓ u.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) +
        zmodParitySign n ℓ u.xExp * zmodParitySign m ℓ u.yExp *
          -(zmodParitySign m ℓ u.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) +
            zmodParitySign n ℓ u.xExp * zmodParitySign m ℓ u.yExp * u.zExp) + u.zExp
      = zmodParitySign m ℓ u.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) *
          (1 - zmodParitySign n ℓ u.xExp * zmodParitySign m ℓ u.yExp) +
        (1 - (zmodParitySign n ℓ u.xExp * zmodParitySign n ℓ u.xExp) *
          (zmodParitySign m ℓ u.yExp * zmodParitySign m ℓ u.yExp)) * u.zExp := by ring
    _ = zmodParitySign m ℓ u.yExp * (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) *
          (1 - zmodParitySign n ℓ u.xExp * zmodParitySign m ℓ u.yExp) := by
          rw [hsx, hsy]; ring
    _ = 0 := by
          rw [zmodParitySign_eq_one_sub_two_mul_parityBit,
            zmodParitySign_eq_one_sub_two_mul_parityBit]
          have hpx : parityBit n ℓ u.xExp * parityBit n ℓ u.xExp = parityBit n ℓ u.xExp :=
            parityBit_sq u.xExp
          have hpy : parityBit m ℓ u.yExp * parityBit m ℓ u.yExp = parityBit m ℓ u.yExp :=
            parityBit_sq u.yExp
          calc (1 - 2 * parityBit m ℓ u.yExp) * (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) *
                (1 - (1 - 2 * parityBit n ℓ u.xExp) * (1 - 2 * parityBit m ℓ u.yExp))
              = (parityBit m ℓ u.yExp * parityBit n ℓ u.xExp -
                  2 * (parityBit m ℓ u.yExp * parityBit m ℓ u.yExp) * parityBit n ℓ u.xExp) *
                (2 * parityBit n ℓ u.xExp + 2 * parityBit m ℓ u.yExp -
                  4 * parityBit n ℓ u.xExp * parityBit m ℓ u.yExp) := by ring
            _ = (-parityBit m ℓ u.yExp * parityBit n ℓ u.xExp) *
                (2 * parityBit n ℓ u.xExp + 2 * parityBit m ℓ u.yExp -
                  4 * parityBit n ℓ u.xExp * parityBit m ℓ u.yExp) := by rw [hpy]; ring
            _ = -2 * parityBit m ℓ u.yExp * (parityBit n ℓ u.xExp * parityBit n ℓ u.xExp) -
                2 * (parityBit m ℓ u.yExp * parityBit m ℓ u.yExp) * parityBit n ℓ u.xExp +
                4 * (parityBit m ℓ u.yExp * parityBit m ℓ u.yExp) *
                  (parityBit n ℓ u.xExp * parityBit n ℓ u.xExp) := by ring
            _ = 0 := by rw [hpx, hpy]; ring

/-- Concrete group instance on `ModelG n m ℓ` when $1 \le n$ and $1 \le m$. -/
@[instance_reducible]
def modelGGroup {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : Group (ModelG n m ℓ) where
  mul := modelGMul
  one := ⟨0, 0, 0⟩
  inv := modelGInv
  mul_assoc := modelG_mul_assoc hn hm
  one_mul := modelG_one_mul
  mul_one := modelG_mul_one
  inv_mul_cancel := modelG_inv_mul_cancel hn hm

/-- Carry term for $b^j b^{j'} = a^{2^m \cdot \lfloor (j + j') / 2^m \rfloor}
b^{(j + j') \bmod 2^m}$ in `ModelH`. -/
def modelHCarry (n m : ℕ) (j j' : ZMod (2 ^ m)) : ZMod (2 ^ n) :=
  if 2 ^ m ≤ j.val + j'.val then (2 ^ m : ZMod (2 ^ n)) else 0

/-- Definitional unfolding of `modelHCarry`. -/
theorem modelHCarry_def (n m : ℕ) (j j' : ZMod (2 ^ m)) :
    modelHCarry n m j j' =
      if 2 ^ m ≤ j.val + j'.val then (2 ^ m : ZMod (2 ^ n)) else 0 := rfl

@[simp, grind =]
theorem modelHCarry_zero_left (n m : ℕ) (j : ZMod (2 ^ m)) :
    modelHCarry n m 0 j = 0 := by
  have hne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have : NeZero (2 ^ m) := ⟨hne⟩
  simp [modelHCarry_def, Nat.not_le_of_lt (ZMod.val_lt j)]

@[simp, grind =]
theorem modelHCarry_zero_right (n m : ℕ) (j : ZMod (2 ^ m)) :
    modelHCarry n m j 0 = 0 := by
  have hne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have : NeZero (2 ^ m) := ⟨hne⟩
  simp [modelHCarry_def, Nat.not_le_of_lt (ZMod.val_lt j)]

private lemma modelHCarry_assoc (n m : ℕ) (j₁ j₂ j₃ : ZMod (2 ^ m)) :
    modelHCarry n m j₁ j₂ + modelHCarry n m (j₁ + j₂) j₃ =
      modelHCarry n m j₂ j₃ + modelHCarry n m j₁ (j₂ + j₃) := by
  have hne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have : NeZero (2 ^ m) := ⟨hne⟩
  have hj₁ := ZMod.val_lt j₁
  have hj₂ := ZMod.val_lt j₂
  have hj₃ := ZMod.val_lt j₃
  let a := j₁.val
  let b := j₂.val
  let c := j₃.val
  let M := 2 ^ m
  have ha : a < M := hj₁
  have hb : b < M := hj₂
  have hc : c < M := hj₃
  have hL : (if M ≤ a + b then (1 : ℕ) else 0) +
      (if M ≤ (a + b) % M + c then 1 else 0) =
      (if M ≤ b + c then 1 else 0) +
      (if M ≤ a + (b + c) % M then 1 else 0) := by
    by_cases h12 : M ≤ a + b <;> by_cases h23 : M ≤ b + c
    · have hm12 : (a + b) % M = a + b - M := by
        rw [Nat.mod_eq_sub_mod h12, Nat.mod_eq_of_lt]; omega
      have hm23 : (b + c) % M = b + c - M := by
        rw [Nat.mod_eq_sub_mod h23, Nat.mod_eq_of_lt]; omega
      rw [hm12, hm23]
      split_ifs <;> omega
    · have hm12 : (a + b) % M = a + b - M := by
        rw [Nat.mod_eq_sub_mod h12, Nat.mod_eq_of_lt]; omega
      have hm23 : (b + c) % M = b + c := Nat.mod_eq_of_lt (by omega)
      rw [hm12, hm23]
      split_ifs <;> omega
    · have hm12 : (a + b) % M = a + b := Nat.mod_eq_of_lt (by omega)
      have hm23 : (b + c) % M = b + c - M := by
        rw [Nat.mod_eq_sub_mod h23, Nat.mod_eq_of_lt]; omega
      rw [hm12, hm23]
      split_ifs <;> omega
    · have hm12 : (a + b) % M = a + b := Nat.mod_eq_of_lt (by omega)
      have hm23 : (b + c) % M = b + c := Nat.mod_eq_of_lt (by omega)
      rw [hm12, hm23]
      split_ifs <;> omega
  have hcast : ∀ p q : Prop, ∀ [Decidable p] [Decidable q],
      ((if p then (2 ^ m : ZMod (2 ^ n)) else 0) +
        if q then (2 ^ m : ZMod (2 ^ n)) else 0) =
        (((if p then 1 else 0) + if q then 1 else 0 : ℕ) : ZMod (2 ^ n)) *
          (2 ^ m : ZMod (2 ^ n)) := by
    intro p q _ _
    split_ifs <;> simp [two_mul]
  simp only [modelHCarry, ZMod.val_add]
  rw [hcast, hcast]
  change ((((if M ≤ a + b then (1 : ℕ) else 0) +
      (if M ≤ (a + b) % M + c then 1 else 0) : ℕ) : ZMod (2 ^ n)) * (2 ^ m : ZMod (2 ^ n))) =
    ((((if M ≤ b + c then (1 : ℕ) else 0) +
      (if M ≤ a + (b + c) % M then 1 else 0) : ℕ) : ZMod (2 ^ n)) * (2 ^ m : ZMod (2 ^ n)))
  rw [hL]

private lemma even_val_two_pow_zmod (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Even (((2 ^ m : ℕ) : ZMod (2 ^ n)).val) := by
  have hne : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
  have : NeZero (2 ^ n) := ⟨hne⟩
  rw [ZMod.val_natCast, Nat.even_iff]
  have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ h2n, ← Nat.even_iff]
  exact Even.pow_of_ne_zero (by decide) (by omega)

/-- Every carry value in `ModelH` has even representative modulo $2^n$ when $1 \le n, m$. -/
theorem even_val_modelHCarry {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (j j' : ZMod (2 ^ m)) :
    Even (modelHCarry n m j j').val := by
  simp only [modelHCarry_def]
  split_ifs
  · rw [show (2 ^ m : ZMod (2 ^ n)) = ((2 ^ m : ℕ) : ZMod (2 ^ n)) by push_cast; rfl]
    exact even_val_two_pow_zmod n m hn hm
  · simp

private lemma parityBit_add_modelHCarry (n m ℓ : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ZMod (2 ^ n)) (j j' : ZMod (2 ^ m)) :
    parityBit n ℓ (i + modelHCarry n m j j') = parityBit n ℓ i := by
  simp only [modelHCarry]
  split_ifs
  · rw [parityBit_mul_two_add_eq hn]
    have hp0 : parityBit n ℓ ((2 ^ m : ℕ) : ZMod (2 ^ n)) = 0 := by
      rw [parityBit]
      split_ifs with he
      · rfl
      · exact False.elim (he (even_val_two_pow_zmod n m hn hm))
    rw [show (2 ^ m : ZMod (2 ^ n)) = ((2 ^ m : ℕ) : ZMod (2 ^ n)) by push_cast; rfl, hp0]
    ring
  · rw [add_zero]

private lemma zmodParitySign_add_modelHCarry (n m ℓ : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ZMod (2 ^ n)) (j j' : ZMod (2 ^ m)) :
    zmodParitySign n ℓ (i + modelHCarry n m j j') = zmodParitySign n ℓ i := by
  rw [zmodParitySign_eq_one_sub_two_mul_parityBit, zmodParitySign_eq_one_sub_two_mul_parityBit,
    parityBit_add_modelHCarry n m ℓ hn hm]

/-- Concrete model multiplication on `ModelH n m ℓ`. -/
def modelHMul {n m ℓ : ℕ} (u v : ModelH n m ℓ) : ModelH n m ℓ :=
  ⟨u.aExp + v.aExp + modelHCarry n m u.bExp v.bExp, u.bExp + v.bExp,
    zmodParitySign m ℓ v.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp) +
      zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp + v.cExp⟩

@[simp, grind =]
theorem modelHMul_aExp {n m ℓ : ℕ} (u v : ModelH n m ℓ) :
    (modelHMul u v).aExp = u.aExp + v.aExp + modelHCarry n m u.bExp v.bExp := rfl

@[simp, grind =]
theorem modelHMul_bExp {n m ℓ : ℕ} (u v : ModelH n m ℓ) :
    (modelHMul u v).bExp = u.bExp + v.bExp := rfl

@[simp, grind =]
theorem modelHMul_cExp {n m ℓ : ℕ} (u v : ModelH n m ℓ) :
    (modelHMul u v).cExp =
      zmodParitySign m ℓ v.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp) +
        zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp + v.cExp := rfl

/-- Concrete model inverse on `ModelH n m ℓ`. -/
def modelHInv {n m ℓ : ℕ} (u : ModelH n m ℓ) : ModelH n m ℓ :=
  ⟨-u.aExp - modelHCarry n m (-u.bExp) u.bExp, -u.bExp,
    -(zmodParitySign m ℓ u.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) +
      zmodParitySign n ℓ u.aExp * zmodParitySign m ℓ u.bExp * u.cExp)⟩

/-- Associativity of `modelHMul` when $1 \le n, m$. -/
theorem modelH_mul_assoc {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u v w : ModelH n m ℓ) :
    modelHMul (modelHMul u v) w = modelHMul u (modelHMul v w) := by
  ext <;> simp only [modelHMul]
  · calc u.aExp + v.aExp + modelHCarry n m u.bExp v.bExp + w.aExp +
          modelHCarry n m (u.bExp + v.bExp) w.bExp
        = u.aExp + (v.aExp + w.aExp) +
            (modelHCarry n m u.bExp v.bExp + modelHCarry n m (u.bExp + v.bExp) w.bExp) := by ring
      _ = u.aExp + (v.aExp + w.aExp) +
            (modelHCarry n m v.bExp w.bExp + modelHCarry n m u.bExp (v.bExp + w.bExp)) := by
            rw [modelHCarry_assoc]
      _ = u.aExp + (v.aExp + w.aExp + modelHCarry n m v.bExp w.bExp) +
            modelHCarry n m u.bExp (v.bExp + w.bExp) := by ring
  · ring
  · rw [zmodParitySign_add_modelHCarry n m ℓ hn hm, parityBit_add_modelHCarry n m ℓ hn hm,
      zmodParitySign_add hn, zmodParitySign_add hm, parityBit_mul_two_add_eq hm,
      parityBit_mul_two_add_eq hn]
    simp only [zmodParitySign_eq_one_sub_two_mul_parityBit]
    ring

/-- Left identity of `modelHMul`. -/
theorem modelH_one_mul {n m ℓ : ℕ} (u : ModelH n m ℓ) :
    modelHMul ⟨0, 0, 0⟩ u = u := by
  ext <;> simp [modelHMul, parityBit_zero, modelHCarry_zero_left]

/-- Right identity of `modelHMul`. -/
theorem modelH_mul_one {n m ℓ : ℕ} (u : ModelH n m ℓ) :
    modelHMul u ⟨0, 0, 0⟩ = u := by
  ext <;> simp [modelHMul, parityBit_zero, zmodParitySign_zero, modelHCarry_zero_right]

/-- Left inverse law of `modelHInv` and `modelHMul`. -/
theorem modelH_inv_mul_cancel {n m ℓ : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : ModelH n m ℓ) :
    modelHMul (modelHInv u) u = ⟨0, 0, 0⟩ := by
  ext <;> simp only [modelHMul, modelHInv, neg_add_cancel]
  · ring
  · rw [parityBit_neg hm u.bExp]
    have hsx := zmodParitySign_sq (k := n) (ℓ := ℓ) u.aExp
    have hsy := zmodParitySign_sq (k := m) (ℓ := ℓ) u.bExp
    calc zmodParitySign m ℓ u.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) +
          zmodParitySign n ℓ u.aExp * zmodParitySign m ℓ u.bExp *
            -(zmodParitySign m ℓ u.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) +
              zmodParitySign n ℓ u.aExp * zmodParitySign m ℓ u.bExp * u.cExp) + u.cExp
        = zmodParitySign m ℓ u.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) *
            (1 - zmodParitySign n ℓ u.aExp * zmodParitySign m ℓ u.bExp) +
          (1 - (zmodParitySign n ℓ u.aExp * zmodParitySign n ℓ u.aExp) *
            (zmodParitySign m ℓ u.bExp * zmodParitySign m ℓ u.bExp)) * u.cExp := by ring
      _ = zmodParitySign m ℓ u.bExp * (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) *
            (1 - zmodParitySign n ℓ u.aExp * zmodParitySign m ℓ u.bExp) := by
            rw [hsx, hsy]; ring
      _ = 0 := by
            rw [zmodParitySign_eq_one_sub_two_mul_parityBit,
              zmodParitySign_eq_one_sub_two_mul_parityBit]
            have hpx : parityBit n ℓ u.aExp * parityBit n ℓ u.aExp = parityBit n ℓ u.aExp :=
              parityBit_sq u.aExp
            have hpy : parityBit m ℓ u.bExp * parityBit m ℓ u.bExp = parityBit m ℓ u.bExp :=
              parityBit_sq u.bExp
            calc (1 - 2 * parityBit m ℓ u.bExp) *
                    (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) *
                    (1 - (1 - 2 * parityBit n ℓ u.aExp) * (1 - 2 * parityBit m ℓ u.bExp))
                = (parityBit m ℓ u.bExp * parityBit n ℓ u.aExp -
                    2 * (parityBit m ℓ u.bExp * parityBit m ℓ u.bExp) *
                      parityBit n ℓ u.aExp) *
                  (2 * parityBit n ℓ u.aExp + 2 * parityBit m ℓ u.bExp -
                    4 * parityBit n ℓ u.aExp * parityBit m ℓ u.bExp) := by ring
              _ = (-parityBit m ℓ u.bExp * parityBit n ℓ u.aExp) *
                  (2 * parityBit n ℓ u.aExp + 2 * parityBit m ℓ u.bExp -
                    4 * parityBit n ℓ u.aExp * parityBit m ℓ u.bExp) := by rw [hpy]; ring
              _ = -2 * parityBit m ℓ u.bExp * (parityBit n ℓ u.aExp * parityBit n ℓ u.aExp) -
                  2 * (parityBit m ℓ u.bExp * parityBit m ℓ u.bExp) * parityBit n ℓ u.aExp +
                  4 * (parityBit m ℓ u.bExp * parityBit m ℓ u.bExp) *
                    (parityBit n ℓ u.aExp * parityBit n ℓ u.aExp) := by ring
              _ = 0 := by rw [hpx, hpy]; ring

/-- Concrete group instance on `ModelH n m ℓ` when $1 \le n$ and $1 \le m$. -/
@[instance_reducible]
def modelHGroup {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : Group (ModelH n m ℓ) where
  mul := modelHMul
  one := ⟨0, 0, 0⟩
  inv := modelHInv
  mul_assoc := modelH_mul_assoc hn hm
  one_mul := modelH_one_mul
  mul_one := modelH_mul_one
  inv_mul_cancel := modelH_inv_mul_cancel hn hm

end ConcreteModels

end Papers.arxiv_2508_14169

