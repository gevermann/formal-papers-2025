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

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Papers.arxiv_2508_14169.DihedralIdeals
public import Papers.arxiv_2508_14169.GroupStructure
public import Papers.arxiv_2508_14169.Jennings
public import Papers.arxiv_2508_14169.KummerAndCyclic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Relative Augmentation Filtrations, Commutator Approximations, and Non-Vanishing Witnesses

This module develops the filtration approximations and quotient-reduction obstructions in the
group algebras $S[G]$ and $S[H]$ over a commutative ring $S$ of characteristic $4$ equipped with
a maximal ideal $\mathfrak{n}$ satisfying $2 \in \mathfrak{n}$ and $2 \notin \mathfrak{n}^2$,
all proved under standard Lean axioms.

## Main declarations

* **Augmentation generators**: `algX`, `algY`, `algZ` in `MonoidAlgebra S (GroupG n m ℓ)` and
  `algA`, `algB`, `algC` in `MonoidAlgebra S (GroupH n m ℓ)`.
* **Centrality modulo $Z(SH)$**: `genX_genY_genA_genB_sq_mem_center`,
  `algY_sq_add_two_mul_mem_center`, `algA_sq_sub_two_mul_mem_center`,
  `algB_sq_sub_two_mul_mem_center`, `algA_pow_four_mem_center`, `algB_pow_four_mem_center`.
* **First step quotient $\Theta/\Theta^2$**: `charP_quotient_two_of_isMaximal_of_two_mem`,
  `thetaClass`, `thetaModThetaSqEquiv`, `thetaModThetaSqEquivG`,
  `existsUnique_quotient_coords_of_mem_augIdeal`, `algY_notMem_relAugIdeal_sq`.
* **Commutator and power approximations**: `lie_algB_algA_sub_algC_mem_pow_three`,
  `algA_algB_linear_sq_sub_mem_pow_three`, `sq_sub_mem_pow_three_of_sub_mem_sq`,
  `stepQuot_sq_of_quotient_coords`, `lie_algC_algA_sub_two_mul_algC_mem_pow_four`,
  `lie_algC_algB_sub_two_mul_algC_mem_pow_four`, `algA_algB_linear_pow_four_sub_mem_pow_five`,
  `pow_four_sub_mem_pow_five_of_sub_mem_sq`, `stepQuot_pow_four_of_quotient_coords`,
  `algA_algB_linear_pow_two_pow_succ_sub_mem`, `pow_two_pow_succ_sub_mem_of_sub_mem_sq`,
  `stepQuot_pow_two_pow_succ_of_quotient_coords`.
* **Cyclic and dihedral non-vanishing obstructions**: `groupHToCyclicPow`,
  `groupHToCyclicPow_surjective`, `algA_pow_two_pow_succ_notMem_relAugIdeal_pow`,
  `groupHToPresentedD16`, `groupHToPresentedD16_surjective`,
  `two_mul_algC_notMem_relAugIdeal_pow_four`.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * `\label{lem:x2y2}` (lines 791–793): `genX_genY_genA_genB_sq_mem_center`.
  * `\label{lem:ThetaModTheta2}` (lines 795–800): `thetaModThetaSqEquiv`,
    `thetaModThetaSqEquivG`, `existsUnique_quotient_coords_of_mem_augIdeal`,
    `algY_notMem_relAugIdeal_sq`.
  * `\label{lem:commBA}` (lines 804–810): `lie_algB_algA_sub_algC_mem_pow_three`.
  * `\label{lem:square}` (lines 812–822): `algA_algB_linear_sq_sub_mem_pow_three`,
    `sq_sub_mem_pow_three_of_sub_mem_sq`, `stepQuot_sq_of_quotient_coords`.
  * `\label{lem:commCACB}` (lines 824–841): `lie_algC_algA_sub_two_mul_algC_mem_pow_four`,
    `lie_algC_algB_sub_two_mul_algC_mem_pow_four`.
  * `\label{lem:modZSH}` (lines 843–849): `algA_sq_sub_two_mul_mem_center`,
    `algB_sq_sub_two_mul_mem_center`.
  * `\label{lem:fourth}` (lines 851–885): `algA_algB_linear_pow_four_sub_mem_pow_five`,
    `pow_four_sub_mem_pow_five_of_sub_mem_sq`, `stepQuot_pow_four_of_quotient_coords`.
  * `\label{lem:power}` (lines 887–928): `algA_algB_linear_pow_two_pow_succ_sub_mem`,
    `pow_two_pow_succ_sub_mem_of_sub_mem_sq`, `stepQuot_pow_two_pow_succ_of_quotient_coords`.
  * `\label{lem:A2m+1}` (lines 930–949): `groupHToCyclicPow`,
    `algA_pow_two_pow_succ_notMem_relAugIdeal_pow`.
  * `\label{lem:2C}` (lines 951–976): `groupHToPresentedD16`,
    `two_mul_algC_notMem_relAugIdeal_pow_four`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2508_14169

/-! ### 1. Augmentation Generators and Filtration Arithmetic -/

section GeneratorsAndFiltration

/-- Augmentation generator $X = x - 1 \in S[G]$. -/
noncomputable def algX (S : Type*) [CommRing S] (n m ℓ : ℕ) : MonoidAlgebra S (GroupG n m ℓ) :=
  MonoidAlgebra.single (genX n m ℓ) 1 - 1

theorem algX_def (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algX S n m ℓ = MonoidAlgebra.single (genX n m ℓ) 1 - 1 := by rfl

/-- Augmentation generator $Y = y - 1 \in S[G]$. -/
noncomputable def algY (S : Type*) [CommRing S] (n m ℓ : ℕ) : MonoidAlgebra S (GroupG n m ℓ) :=
  MonoidAlgebra.single (genY n m ℓ) 1 - 1

theorem algY_def (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algY S n m ℓ = MonoidAlgebra.single (genY n m ℓ) 1 - 1 := by rfl

/-- Augmentation generator $Z = z - 1 \in S[G]$. -/
noncomputable def algZ (S : Type*) [CommRing S] (n m ℓ : ℕ) : MonoidAlgebra S (GroupG n m ℓ) :=
  MonoidAlgebra.single (genZ n m ℓ) 1 - 1

theorem algZ_def (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algZ S n m ℓ = MonoidAlgebra.single (genZ n m ℓ) 1 - 1 := by rfl

/-- Augmentation generator $A = a - 1 \in S[H]$. -/
noncomputable def algA (S : Type*) [CommRing S] (n m ℓ : ℕ) : MonoidAlgebra S (GroupH n m ℓ) :=
  MonoidAlgebra.single (genA n m ℓ) 1 - 1

theorem algA_def (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algA S n m ℓ = MonoidAlgebra.single (genA n m ℓ) 1 - 1 := by rfl

/-- Augmentation generator $B = b - 1 \in S[H]$. -/
noncomputable def algB (S : Type*) [CommRing S] (n m ℓ : ℕ) : MonoidAlgebra S (GroupH n m ℓ) :=
  MonoidAlgebra.single (genB n m ℓ) 1 - 1

theorem algB_def (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algB S n m ℓ = MonoidAlgebra.single (genB n m ℓ) 1 - 1 := by rfl

/-- Augmentation generator $C = c - 1 \in S[H]$. -/
noncomputable def algC (S : Type*) [CommRing S] (n m ℓ : ℕ) : MonoidAlgebra S (GroupH n m ℓ) :=
  MonoidAlgebra.single (genC n m ℓ) 1 - 1

theorem algC_def (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algC S n m ℓ = MonoidAlgebra.single (genC n m ℓ) 1 - 1 := by rfl

theorem algX_mem_augIdeal (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algX S n m ℓ ∈ augIdeal S (GroupG n m ℓ) := single_sub_one_mem_augIdeal (genX n m ℓ)
theorem algY_mem_augIdeal (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algY S n m ℓ ∈ augIdeal S (GroupG n m ℓ) := single_sub_one_mem_augIdeal (genY n m ℓ)
theorem algZ_mem_augIdeal (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algZ S n m ℓ ∈ augIdeal S (GroupG n m ℓ) := single_sub_one_mem_augIdeal (genZ n m ℓ)
theorem algA_mem_augIdeal (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algA S n m ℓ ∈ augIdeal S (GroupH n m ℓ) := single_sub_one_mem_augIdeal (genA n m ℓ)
theorem algB_mem_augIdeal (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algB S n m ℓ ∈ augIdeal S (GroupH n m ℓ) := single_sub_one_mem_augIdeal (genB n m ℓ)
theorem algC_mem_augIdeal (S : Type*) [CommRing S] (n m ℓ : ℕ) :
    algC S n m ℓ ∈ augIdeal S (GroupH n m ℓ) := single_sub_one_mem_augIdeal (genC n m ℓ)

theorem algX_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algX S n m ℓ ∈ relAugIdeal (GroupG n m ℓ) 𝔫 :=
  augIdeal_le_relAugIdeal _ 𝔫 (algX_mem_augIdeal S n m ℓ)
theorem algY_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algY S n m ℓ ∈ relAugIdeal (GroupG n m ℓ) 𝔫 :=
  augIdeal_le_relAugIdeal _ 𝔫 (algY_mem_augIdeal S n m ℓ)
theorem algZ_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algZ S n m ℓ ∈ relAugIdeal (GroupG n m ℓ) 𝔫 :=
  augIdeal_le_relAugIdeal _ 𝔫 (algZ_mem_augIdeal S n m ℓ)
theorem algA_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algA S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 :=
  augIdeal_le_relAugIdeal _ 𝔫 (algA_mem_augIdeal S n m ℓ)
theorem algB_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algB S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 :=
  augIdeal_le_relAugIdeal _ 𝔫 (algB_mem_augIdeal S n m ℓ)
theorem algC_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algC S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 :=
  augIdeal_le_relAugIdeal _ 𝔫 (algC_mem_augIdeal S n m ℓ)

/-- `algC S n m ℓ` belongs to $\Delta(SH : \mathfrak{n})^2$ since $c = [b, a] \in \gamma_2(H)$. -/
theorem algC_mem_relAugIdeal_sq {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    algC S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 := by
  have hc : genC n m ℓ ∈ lowerCentral (GroupH n m ℓ) 2 := by
    rw [lowerCentral_two, commutator_groupH_eq_zpowers]; exact Subgroup.mem_zpowers _
  exact single_sub_one_mem_relAugIdeal_pow_of_mem_lowerCentral 𝔫 (by decide : 1 ≤ 2) hc

/-- Membership in $\Delta(SG : \mathfrak{n})$ viewed as the first filtration power. -/
theorem mem_relAugIdeal_pow_one {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S)
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫) : x ∈ relAugIdeal G 𝔫 ^ 1 := by
  rwa [Submodule.pow_one (relAugIdeal G 𝔫)]

private lemma relAugIdeal_mul_mem_right {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫) (y : MonoidAlgebra S G) :
    x * y ∈ relAugIdeal G 𝔫 := by
  rw [mem_relAugIdeal_iff, map_mul]; exact 𝔫.mul_mem_right _ (mem_relAugIdeal_iff.mp hx)

private lemma relAugIdeal_pow_mul_mem_right {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    (y : MonoidAlgebra S G) : ∀ {a : ℕ} {x : MonoidAlgebra S G},
    x ∈ relAugIdeal G 𝔫 ^ a → x * y ∈ relAugIdeal G 𝔫 ^ a
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | a + 1, _, hx => Submodule.mul_induction_on hx
      (fun u hu v hv ↦ by
        rw [mul_assoc, Submodule.pow_succ]
        exact Submodule.mul_mem_mul hu (relAugIdeal_mul_mem_right hv y))
      (fun _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)

/-- Submultiplicativity of relative augmentation powers: if $x \in \Theta^a$ and $y \in \Theta^b$,
then $x y \in \Theta^{a + b}$. -/
theorem mul_mem_relAugIdeal_pow_add {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    {x y : MonoidAlgebra S G} {a : ℕ} (hx : x ∈ relAugIdeal G 𝔫 ^ a) :
    ∀ {b : ℕ}, y ∈ relAugIdeal G 𝔫 ^ b → x * y ∈ relAugIdeal G 𝔫 ^ (a + b)
  | 0, _ => by rw [Nat.add_zero]; exact relAugIdeal_pow_mul_mem_right y hx
  | b + 1, hy => Submodule.mul_induction_on hy
      (fun u hu v hv ↦ by
        rw [← mul_assoc, Nat.add_succ, Submodule.pow_succ]
        exact Submodule.mul_mem_mul (mul_mem_relAugIdeal_pow_add hx hu) hv)
      (fun _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)

/-- Powers of an element in $\Theta^a$ belong to $\Theta^{a k}$. -/
theorem pow_mem_relAugIdeal_pow_mul {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S} {a : ℕ}
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ a) :
    ∀ k : ℕ, x ^ k ∈ relAugIdeal G 𝔫 ^ (a * k)
  | 0 => by rw [mul_zero, pow_zero, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1 => by
    rw [Nat.mul_succ, pow_succ]
    exact mul_mem_relAugIdeal_pow_add (pow_mem_relAugIdeal_pow_mul hx k) hx

/-- Powers of an element in $\Theta$ belong to $\Theta^k$. -/
theorem pow_mem_relAugIdeal_pow {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫) (k : ℕ) :
    x ^ k ∈ relAugIdeal G 𝔫 ^ k := by
  simpa using pow_mem_relAugIdeal_pow_mul (mem_relAugIdeal_pow_one 𝔫 hx) k

/-- $S$-scalar closure of $\Delta(SG : \mathfrak{n})^k$. -/
theorem smul_mem_relAugIdeal_pow {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S} {k : ℕ}
    (s : S) {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    s • x ∈ relAugIdeal G 𝔫 ^ k := by
  rw [Algebra.smul_def]; exact (relAugIdeal G 𝔫 ^ k).mul_mem_left _ hx

private lemma ideal_pow_antitone_approx {A : Type*} [Semiring A] (I : Ideal A) :
    Antitone fun k : ℕ ↦ I ^ k :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ m => rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.smul_le_right

/-- Lie bracket filtration property: if $x \in \Theta^a$ and $y \in \Theta^b$, then
$[x, y] \in \Theta^{a + b}$. -/
theorem lie_mem_relAugIdeal_pow_add {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    {x y : MonoidAlgebra S G} {a b : ℕ} (hx : x ∈ relAugIdeal G 𝔫 ^ a)
    (hy : y ∈ relAugIdeal G 𝔫 ^ b) : ⁅x, y⁆ ∈ relAugIdeal G 𝔫 ^ (a + b) := by
  rw [Ring.lie_def]
  exact sub_mem (mul_mem_relAugIdeal_pow_add hx hy)
    (Nat.add_comm b a ▸ mul_mem_relAugIdeal_pow_add hy hx)

/-- Multiplying by a scalar in $\mathfrak{n}$ shifts $\Theta^k$ into $\Theta^{k + 1}$. -/
theorem smul_mem_relAugIdeal_pow_succ {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    {s : S} (hs : s ∈ 𝔫) {k : ℕ} {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    s • x ∈ relAugIdeal G 𝔫 ^ (k + 1) := by
  rw [Algebra.smul_def, Nat.add_comm]
  exact mul_mem_relAugIdeal_pow_add
    (mem_relAugIdeal_pow_one 𝔫 (algebraMap_mem_relAugIdeal hs)) hx

/-- When $2 \in \mathfrak{n}$, multiplying by $2$ shifts $\Theta^k$ into $\Theta^{k + 1}$. -/
theorem two_mul_mem_relAugIdeal_pow_succ {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    (h2 : (2 : S) ∈ 𝔫) {k : ℕ} {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    2 * x ∈ relAugIdeal G 𝔫 ^ (k + 1) := by
  have h2smul : (2 : MonoidAlgebra S G) * x = (2 : S) • x := by rw [Algebra.smul_def, map_ofNat]
  rw [h2smul]; exact smul_mem_relAugIdeal_pow_succ h2 hx

private lemma sq_sub_sq_mem_relAugIdeal_pow {S G : Type*} [CommRing S] [Group G] {𝔫 : Ideal S}
    {u v : MonoidAlgebra S G} {k r : ℕ} (hu : u ∈ relAugIdeal G 𝔫 ^ k)
    (hv : v ∈ relAugIdeal G 𝔫 ^ k) (huv : u - v ∈ relAugIdeal G 𝔫 ^ r) :
    u ^ 2 - v ^ 2 ∈ relAugIdeal G 𝔫 ^ (k + r) := by
  have hid : u ^ 2 - v ^ 2 = u * (u - v) + (u - v) * v := by noncomm_ring
  rw [hid]
  exact add_mem (mul_mem_relAugIdeal_pow_add hu huv)
    (Nat.add_comm r k ▸ mul_mem_relAugIdeal_pow_add huv hv)

private lemma pow_two_pow_sub_mem_relAugIdeal_pow {S G : Type*} [CommRing S] [Group G]
    {𝔫 : Ideal S} {u v : MonoidAlgebra S G} (hu : u ∈ relAugIdeal G 𝔫 ^ 4)
    (hv : v ∈ relAugIdeal G 𝔫 ^ 4) (huv : u - v ∈ relAugIdeal G 𝔫 ^ 5) :
    ∀ k : ℕ, u ^ (2 ^ k) - v ^ (2 ^ k) ∈ relAugIdeal G 𝔫 ^ (4 * 2 ^ k + 1)
  | 0 => by simpa using huv
  | k + 1 => by
    have hstep := sq_sub_sq_mem_relAugIdeal_pow (pow_mem_relAugIdeal_pow_mul hu (2 ^ k))
      (pow_mem_relAugIdeal_pow_mul hv (2 ^ k)) (pow_two_pow_sub_mem_relAugIdeal_pow hu hv huv k)
    have hexp : 4 * 2 ^ k + (4 * 2 ^ k + 1) = 4 * 2 ^ (k + 1) + 1 := by ring
    have hpow : ∀ w : MonoidAlgebra S G, (w ^ (2 ^ k)) ^ 2 = w ^ (2 ^ (k + 1)) := fun w ↦ by
      rw [← pow_mul, ← pow_succ]
    rwa [hpow, hpow, hexp] at hstep

/-- Class of an element $x \in \Delta(SG : \mathfrak{n})^k$ in the step quotient
$\Delta(SG : \mathfrak{n})^k / \Delta(SG : \mathfrak{n})^{k + 1}$. -/
noncomputable def thetaClass {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S) (k : ℕ)
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    idealStepQuot (S := S) (relAugIdeal G 𝔫) k :=
  mkIdealStepQuot (S := S) (relAugIdeal G 𝔫) k
    ⟨x, (Submodule.restrictScalars_mem S (relAugIdeal G 𝔫 ^ k) x).mpr hx⟩

theorem thetaClass_def {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S) (k : ℕ)
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    thetaClass 𝔫 k hx =
      mkIdealStepQuot (S := S) (relAugIdeal G 𝔫) k
        ⟨x, (Submodule.restrictScalars_mem S (relAugIdeal G 𝔫 ^ k) x).mpr hx⟩ := by rfl

@[simp, grind =]
theorem thetaClass_eq_zero_iff {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S) (k : ℕ)
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    thetaClass 𝔫 k hx = 0 ↔ x ∈ relAugIdeal G 𝔫 ^ (k + 1) := by
  rw [thetaClass_def, mkIdealStepQuot_eq_zero_iff]

theorem thetaClass_eq_iff {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S) (k : ℕ)
    {x y : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) (hy : y ∈ relAugIdeal G 𝔫 ^ k) :
    thetaClass 𝔫 k hx = thetaClass 𝔫 k hy ↔ x - y ∈ relAugIdeal G 𝔫 ^ (k + 1) := by
  rw [← sub_eq_zero, thetaClass_def, thetaClass_def, ← map_sub, mkIdealStepQuot_eq_zero_iff]; rfl

theorem thetaClass_add {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S) (k : ℕ)
    {x y : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) (hy : y ∈ relAugIdeal G 𝔫 ^ k) :
    thetaClass 𝔫 k (add_mem hx hy) = thetaClass 𝔫 k hx + thetaClass 𝔫 k hy := by
  rw [thetaClass_def, thetaClass_def, thetaClass_def, ← map_add]; rfl

theorem thetaClass_smul {S G : Type*} [CommRing S] [Group G] (𝔫 : Ideal S) (k : ℕ) (s : S)
    {x : MonoidAlgebra S G} (hx : x ∈ relAugIdeal G 𝔫 ^ k) :
    thetaClass 𝔫 k (smul_mem_relAugIdeal_pow s hx) =
      Ideal.Quotient.mk 𝔫 s • thetaClass 𝔫 k hx := by
  rw [quotient_mk_smul_relAugIdeal_stepQuot, thetaClass_def, thetaClass_def,
    ← LinearMap.map_smul]; rfl

end GeneratorsAndFiltration

/-! ### 2. Centrality of Squares and Congruences modulo $Z(SH)$ -/

section CentralityAndModCenter

private lemma algebra_four_eq_zero (S A : Type*) [CommRing S] [CharP S 4] [Ring A] [Algebra S A] :
    (4 : A) = 0 := by
  have h4 : (4 : S) = 0 := CharP.cast_eq_zero S 4
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap S A) h4

/-- Combined centrality statement: $x^2, y^2 \in Z(G)$ and $a^2, b^2 \in Z(H)$. -/
theorem genX_genY_genA_genB_sq_mem_center (n m ℓ : ℕ) :
    genX n m ℓ ^ 2 ∈ Subgroup.center (GroupG n m ℓ) ∧
      genY n m ℓ ^ 2 ∈ Subgroup.center (GroupG n m ℓ) ∧
      genA n m ℓ ^ 2 ∈ Subgroup.center (GroupH n m ℓ) ∧
      genB n m ℓ ^ 2 ∈ Subgroup.center (GroupH n m ℓ) :=
  ⟨x_sq_mem_center n m ℓ, y_sq_mem_center n m ℓ, a_sq_mem_center n m ℓ, b_sq_mem_center n m ℓ⟩

/-- If $g \in Z(G)$, then `single g 1 - 1` lies in the center $Z(S[G])$. -/
theorem single_sub_one_mem_center_of_mem_center {S G : Type*} [CommRing S] [Group G] {g : G}
    (hg : g ∈ Subgroup.center G) :
    MonoidAlgebra.single g (1 : S) - 1 ∈ Subalgebra.center S (MonoidAlgebra S G) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single h s =>
    rw [mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, one_mul, Subgroup.mem_center_iff.mp hg h]

private lemma single_sub_one_sq_sub_two_mul_mem_center {S G : Type*} [CommRing S] [CharP S 4]
    [Group G] {g : G} (hg : g ^ 2 ∈ Subgroup.center G) :
    (MonoidAlgebra.single g (1 : S) - 1) ^ 2 - 2 * (MonoidAlgebra.single g (1 : S) - 1) ∈
      Subalgebra.center S (MonoidAlgebra S G) := by
  have hpow :=
    single_sub_one_pow_two_pow_of_four_eq_zero (CharP.cast_eq_zero S 4) g (n := 1) le_rfl
  simp only [pow_one, Nat.sub_self, pow_zero] at hpow
  rw [← sub_eq_iff_eq_add] at hpow; rw [hpow]
  exact single_sub_one_mem_center_of_mem_center hg

/-- In characteristic $4$, $Y^2 + 2 Y = y^2 - 1$ is central in $S[G]$. -/
theorem algY_sq_add_two_mul_mem_center (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algY S n m ℓ ^ 2 + 2 * algY S n m ℓ ∈
      Subalgebra.center S (MonoidAlgebra S (GroupG n m ℓ)) := by
  have h2neg := two_mul_eq_neg_two_mul_algebra_of_four_eq_zero (CharP.cast_eq_zero S 4)
    (algY S n m ℓ)
  rw [h2neg, ← sub_eq_add_neg, algY_def]
  exact single_sub_one_sq_sub_two_mul_mem_center (y_sq_mem_center n m ℓ)

/-- In characteristic $4$, $A^2 - 2 A = a^2 - 1 \in Z(S[H])$. -/
theorem algA_sq_sub_two_mul_mem_center (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algA S n m ℓ ^ 2 - 2 * algA S n m ℓ ∈
      Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) := by
  rw [algA_def]; exact single_sub_one_sq_sub_two_mul_mem_center (a_sq_mem_center n m ℓ)

/-- In characteristic $4$, $B^2 - 2 B = b^2 - 1 \in Z(S[H])$. -/
theorem algB_sq_sub_two_mul_mem_center (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algB S n m ℓ ^ 2 - 2 * algB S n m ℓ ∈
      Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) := by
  rw [algB_def]; exact single_sub_one_sq_sub_two_mul_mem_center (b_sq_mem_center n m ℓ)

/-- Combined congruence $A^2 \equiv 2 A \pmod{Z(SH)}$ and $B^2 \equiv 2 B \pmod{Z(SH)}$. -/
theorem algA_sq_and_algB_sq_sub_two_mul_mem_center (S : Type*) [CommRing S] [CharP S 4]
    (n m ℓ : ℕ) :
    algA S n m ℓ ^ 2 - 2 * algA S n m ℓ ∈
        Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) ∧
      algB S n m ℓ ^ 2 - 2 * algB S n m ℓ ∈
        Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) :=
  ⟨algA_sq_sub_two_mul_mem_center S n m ℓ, algB_sq_sub_two_mul_mem_center S n m ℓ⟩

private lemma pow_four_mem_center_of_sq_sub_two_mul_mem_center {S A : Type*} [CommRing S]
    [CharP S 4] [Ring A] [Algebra S A] {x : A} (hx : x ^ 2 - 2 * x ∈ Subalgebra.center S A) :
    x ^ 4 ∈ Subalgebra.center S A := by
  have h4A : (4 : A) = 0 := algebra_four_eq_zero S A
  let z := x ^ 2 - 2 * x
  have hz_comm : Commute z (2 * x) := (Subalgebra.mem_center_iff.mp hx (2 * x)).symm
  have hx4 : x ^ 4 = z ^ 2 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by noncomm_ring
      _ = (z + 2 * x) ^ 2 := by rw [(sub_add_cancel (x ^ 2) (2 * x)).symm]
      _ = z ^ 2 + (2 * x) ^ 2 + 2 * (z * (2 * x)) := by
          simpa using add_pow_two_pow_of_four_eq_zero_ring h4A hz_comm (n := 1) le_rfl
      _ = z ^ 2 + (4 : A) * x ^ 2 + (4 : A) * (z * x) := by noncomm_ring
      _ = z ^ 2 := by rw [h4A, zero_mul, zero_mul, add_zero, add_zero]
  rw [hx4]; exact Subalgebra.pow_mem _ hx 2

/-- In characteristic $4$, $A^4$ is central in $S[H]$. -/
theorem algA_pow_four_mem_center (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algA S n m ℓ ^ 4 ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) :=
  pow_four_mem_center_of_sq_sub_two_mul_mem_center (algA_sq_sub_two_mul_mem_center S n m ℓ)

/-- In characteristic $4$, $B^4$ is central in $S[H]$. -/
theorem algB_pow_four_mem_center (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algB S n m ℓ ^ 4 ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)) :=
  pow_four_mem_center_of_sq_sub_two_mul_mem_center (algB_sq_sub_two_mul_mem_center S n m ℓ)

end CentralityAndModCenter

/-! ### 3. Decomposition of $\Theta / \Theta^2$ over the Residue Field $F = S / \mathfrak{n}$ -/

section ThetaModThetaSq

/-- If $\mathfrak{n}$ is a maximal ideal of $S$ containing $2$, then the residue field
$F = S / \mathfrak{n}$ has characteristic $2$. -/
theorem charP_quotient_two_of_isMaximal_of_two_mem {S : Type*} [CommRing S] (𝔫 : Ideal S)
    [𝔫.IsMaximal] (h2_mem : (2 : S) ∈ 𝔫) : CharP (S ⧸ 𝔫) 2 := by
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have h2z : (2 : S ⧸ 𝔫) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2_mem
  refine ⟨fun k ↦ ?_⟩
  have hcast : (k : S ⧸ 𝔫) = ((k % 2 : ℕ) : S ⧸ 𝔫) := by
    conv_lhs => rw [(Nat.mod_add_div k 2).symm]
    push_cast; rw [h2z, zero_mul, add_zero]
  rw [hcast, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private def finTwoArrowEquivProd (R : Type*) [Semiring R] : (Fin 2 → R) ≃ₗ[R] R × R where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- $(S/\mathfrak{n})$-basis $(A + \Delta^2, B + \Delta^2)$ of
$\Delta(FH)/\Delta(FH)^2$ when $1 \le n, m$. -/
noncomputable def augSquareQuotBasisH {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Module.Basis (Fin 2) (S ⧸ 𝔫) (augSquareQuot (S ⧸ 𝔫) (GroupH n m ℓ)) :=
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (S ⧸ 𝔫) 2 := charP_quotient_two_of_isMaximal_of_two_mem 𝔫 h2_mem
  augSquareQuotBasis (F := S ⧸ 𝔫) (isPGroup_two_groupH hn hm)
    (injective_pair_groupH hn hm) (minimal_generating_pair_groupH hn hm)

/-- $(S/\mathfrak{n})$-basis $(X + \Delta^2, Y + \Delta^2)$ of
$\Delta(FG)/\Delta(FG)^2$ when $1 \le n, m$. -/
noncomputable def augSquareQuotBasisG {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Module.Basis (Fin 2) (S ⧸ 𝔫) (augSquareQuot (S ⧸ 𝔫) (GroupG n m ℓ)) :=
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (S ⧸ 𝔫) 2 := charP_quotient_two_of_isMaximal_of_two_mem 𝔫 h2_mem
  augSquareQuotBasis (F := S ⧸ 𝔫) (isPGroup_two_groupG hn hm)
    (injective_pair_groupG hn hm) (minimal_generating_pair_groupG hn hm)

/-- $(S/\mathfrak{n})$-linear isomorphism
$\Theta / \Theta^2 \simeq_{\mathrm{lin}} \mathfrak{n}/\mathfrak{n}^2 \times F \times F$ sending
$[A] \mapsto (0, 1, 0)$ and $[B] \mapsto (0, 0, 1)$, realizing
$\Theta / \Theta^2 \cong \mathfrak{n}/\mathfrak{n}^2 \oplus F A \oplus F B$. -/
noncomputable def thetaModThetaSqEquiv {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    idealStepQuot (S := S) (relAugIdeal (GroupH n m ℓ) 𝔫) 1 ≃ₗ[S ⧸ 𝔫]
      idealStepQuot (S := S) 𝔫 1 × (S ⧸ 𝔫) × (S ⧸ 𝔫) :=
  (relAugIdeal_stepQuot_one_linearEquiv (GroupH n m ℓ) 𝔫).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl (S ⧸ 𝔫) _)
      ((augSquareQuotBasisH 𝔫 h2_mem hn hm).equivFun.trans (finTwoArrowEquivProd (S ⧸ 𝔫))))

/-- $(S/\mathfrak{n})$-linear isomorphism
$\Delta(SG : \mathfrak{n}) / \Delta(SG : \mathfrak{n})^2 \simeq_{\mathrm{lin}}
\mathfrak{n}/\mathfrak{n}^2 \times F \times F$ sending $[X] \mapsto (0, 1, 0)$ and
$[Y] \mapsto (0, 0, 1)$. -/
noncomputable def thetaModThetaSqEquivG {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    idealStepQuot (S := S) (relAugIdeal (GroupG n m ℓ) 𝔫) 1 ≃ₗ[S ⧸ 𝔫]
      idealStepQuot (S := S) 𝔫 1 × (S ⧸ 𝔫) × (S ⧸ 𝔫) :=
  (relAugIdeal_stepQuot_one_linearEquiv (GroupG n m ℓ) 𝔫).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl (S ⧸ 𝔫) _)
      ((augSquareQuotBasisG 𝔫 h2_mem hn hm).equivFun.trans (finTwoArrowEquivProd (S ⧸ 𝔫))))

private lemma thetaModThetaSq_eval_single_sub_one {S G : Type*} [CommRing S] [Group G]
    (𝔫 : Ideal S) (b : Module.Basis (Fin 2) (S ⧸ 𝔫) (augSquareQuot (S ⧸ 𝔫) G))
    (g : G) (i : Fin 2) (hbi : b i = augSquareClass (F := S ⧸ 𝔫) g) :
    ((relAugIdeal_stepQuot_one_linearEquiv G 𝔫).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl (S ⧸ 𝔫) _)
        (b.equivFun.trans (finTwoArrowEquivProd (S ⧸ 𝔫)))))
      (thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫
        (augIdeal_le_relAugIdeal G 𝔫 (single_sub_one_mem_augIdeal g)))) =
      (0, if i = 0 then 1 else 0, if i = 1 then 1 else 0) := by
  have hpi : mkAugSquareQuot (S ⧸ 𝔫) G
      ⟨piHat G 𝔫 (MonoidAlgebra.single g (1 : S) - 1),
        (image_augIdeal_piHat G 𝔫).subset ⟨_, single_sub_one_mem_augIdeal g, rfl⟩⟩ = b i := by
    rw [hbi, augSquareClass_def]; congr 1; apply Subtype.ext
    change piHat G 𝔫 (MonoidAlgebra.single g (1 : S) - 1) = MonoidAlgebra.single g (1 : S ⧸ 𝔫) - 1
    rw [map_sub, piHat_single, map_one, map_one]
  rw [LinearEquiv.trans_apply, thetaClass_def,
    relAugIdeal_stepQuot_one_linearEquiv_of_mem_augIdeal G 𝔫 (single_sub_one_mem_augIdeal g), hpi]
  fin_cases i
  · change (0, b.equivFun (b 0) 0, b.equivFun (b 0) 1) = (0, 1, 0); simp
  · change (0, b.equivFun (b 1) 0, b.equivFun (b 1) 1) = (0, 0, 1); simp

@[simp]
theorem thetaModThetaSqEquiv_algA {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    thetaModThetaSqEquiv 𝔫 h2_mem hn hm
        (thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ))) =
      (0, 1, 0) := by
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (S ⧸ 𝔫) 2 := charP_quotient_two_of_isMaximal_of_two_mem 𝔫 h2_mem
  simpa [thetaModThetaSqEquiv, algA_def] using thetaModThetaSq_eval_single_sub_one 𝔫
    (augSquareQuotBasisH 𝔫 h2_mem hn hm) (genA n m ℓ) 0 (by simp [augSquareQuotBasisH])

@[simp]
theorem thetaModThetaSqEquiv_algB {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    thetaModThetaSqEquiv 𝔫 h2_mem hn hm
        (thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ))) =
      (0, 0, 1) := by
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (S ⧸ 𝔫) 2 := charP_quotient_two_of_isMaximal_of_two_mem 𝔫 h2_mem
  simpa [thetaModThetaSqEquiv, algB_def] using thetaModThetaSq_eval_single_sub_one 𝔫
    (augSquareQuotBasisH 𝔫 h2_mem hn hm) (genB n m ℓ) 1 (by simp [augSquareQuotBasisH])

@[simp]
theorem thetaModThetaSqEquivG_algY {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    thetaModThetaSqEquivG 𝔫 h2_mem hn hm
        (thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algY_mem_relAugIdeal 𝔫 n m ℓ))) =
      (0, 0, 1) := by
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : CharP (S ⧸ 𝔫) 2 := charP_quotient_two_of_isMaximal_of_two_mem 𝔫 h2_mem
  simpa [thetaModThetaSqEquivG, algY_def] using thetaModThetaSq_eval_single_sub_one 𝔫
    (augSquareQuotBasisG 𝔫 h2_mem hn hm) (genY n m ℓ) 1 (by simp [augSquareQuotBasisG])

/-- For $1 \le n, m$, the generator $Y = y - 1$ does not belong to
$\Delta(SG : \mathfrak{n})^2$. -/
theorem algY_notMem_relAugIdeal_sq {S : Type*} [CommRing S] (𝔫 : Ideal S) [𝔫.IsMaximal]
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    algY S n m ℓ ∉ relAugIdeal (GroupG n m ℓ) 𝔫 ^ 2 := by
  let _ : Field (S ⧸ 𝔫) := Ideal.Quotient.field 𝔫
  intro hmem
  have himg := congrArg (thetaModThetaSqEquivG 𝔫 h2_mem hn hm)
    ((thetaClass_eq_zero_iff 𝔫 1
      (mem_relAugIdeal_pow_one 𝔫 (algY_mem_relAugIdeal 𝔫 n m ℓ))).mpr hmem)
  rw [map_zero, thetaModThetaSqEquivG_algY] at himg
  exact one_ne_zero (congrArg (fun p ↦ p.2.2) himg)

/-- Every element $X \in \Delta(SH)$ has a unique coordinate pair $(\alpha, \beta) \in F^2$ such
that $[X] = \alpha [A] + \beta [B]$ in $\Theta / \Theta^2$. -/
theorem existsUnique_quotient_coords_of_mem_augIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S)
    [𝔫.IsMaximal] (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {X : MonoidAlgebra S (GroupH n m ℓ)} (hX : X ∈ augIdeal S (GroupH n m ℓ)) :
    ∃! p : (S ⧸ 𝔫) × (S ⧸ 𝔫),
      thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (augIdeal_le_relAugIdeal _ 𝔫 hX)) =
        p.1 • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)) +
          p.2 • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)) := by
  let e := thetaModThetaSqEquiv (ℓ := ℓ) 𝔫 h2_mem hn hm
  let cX := thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (augIdeal_le_relAugIdeal _ 𝔫 hX))
  let cA := thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ))
  let cB := thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ))
  have heX_fst : (e cX).1 = 0 := by
    have h1 := relAugIdeal_stepQuot_one_linearEquiv_of_mem_augIdeal (GroupH n m ℓ) 𝔫 hX
    change ((LinearEquiv.prodCongr (LinearEquiv.refl (S ⧸ 𝔫) _) _)
      (relAugIdeal_stepQuot_one_linearEquiv (GroupH n m ℓ) 𝔫 cX)).1 = 0
    dsimp only [cX]; rw [thetaClass_def, h1]; rfl
  refine ⟨(e cX).2, ?_, ?_⟩
  · apply e.injective
    rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul]
    change e cX = (e cX).2.1 • e cA + (e cX).2.2 • e cB
    rw [thetaModThetaSqEquiv_algA, thetaModThetaSqEquiv_algB]; ext <;> simp [heX_fst]
  · rintro ⟨α, β⟩ heq
    have himg := congrArg e heq
    rw [map_add, LinearEquiv.map_smul, LinearEquiv.map_smul] at himg
    change e cX = α • e cA + β • e cB at himg
    rw [thetaModThetaSqEquiv_algA, thetaModThetaSqEquiv_algB] at himg
    ext
    · simpa using (congrArg (fun q ↦ q.2.1) himg).symm
    · simpa using (congrArg (fun q ↦ q.2.2) himg).symm

/-- Lifting $\alpha = \pi(s)$ and $\beta = \pi(t)$ to $s, t \in S$ converts the residue-class
identity $[X] = \alpha [A] + \beta [B]$ in $\Theta / \Theta^2$ into the congruence
$X - (s \cdot A + t \cdot B) \in \Theta^2$. -/
theorem sub_mem_relAugIdeal_sq_iff_quotient_coords {S : Type*} [CommRing S] (𝔫 : Ideal S)
    {n m ℓ : ℕ} {X : MonoidAlgebra S (GroupH n m ℓ)} (hX : X ∈ relAugIdeal (GroupH n m ℓ) 𝔫)
    (s t : S) :
    X - (s • algA S n m ℓ + t • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 ↔
      thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 hX) =
        Ideal.Quotient.mk 𝔫 s •
            thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)) +
          Ideal.Quotient.mk 𝔫 t •
            thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)) := by
  have hlin : s • algA S n m ℓ + t • algB S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
    add_mem
      (smul_mem_relAugIdeal_pow s (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)))
      (smul_mem_relAugIdeal_pow t (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)))
  rw [← thetaClass_smul, ← thetaClass_smul, ← thetaClass_add,
    thetaClass_eq_iff 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 hX) hlin]

end ThetaModThetaSq

/-! ### 4. Commutator and Power Approximations -/

section CommutatorAndPowerApproximations

/-- Commutator approximation $[B, A] \equiv C \pmod{\Theta^3}$. -/
theorem lie_algB_algA_sub_algC_mem_pow_three {S : Type*} [CommRing S] (𝔫 : Ideal S) (n m ℓ : ℕ) :
    ⁅algB S n m ℓ, algA S n m ℓ⁆ - algC S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 := by
  have hba : genB n m ℓ * genA n m ℓ = genA n m ℓ * genB n m ℓ * genC n m ℓ := by
    have hc := paperComm_genB_genA n m ℓ; rw [paperComm_def] at hc
    calc genB n m ℓ * genA n m ℓ
        = genA n m ℓ * genB n m ℓ *
            ((genB n m ℓ)⁻¹ * (genA n m ℓ)⁻¹ * genB n m ℓ * genA n m ℓ) := by group
      _ = genA n m ℓ * genB n m ℓ * genC n m ℓ := by rw [hc]
  have hprod : (1 + algB S n m ℓ) * (1 + algA S n m ℓ) =
      (1 + algA S n m ℓ) * (1 + algB S n m ℓ) * (1 + algC S n m ℓ) := by
    have h1 : ∀ g : GroupH n m ℓ,
        1 + (MonoidAlgebra.single g (1 : S) - 1) = MonoidAlgebra.single g 1 := fun _ ↦
      add_sub_cancel 1 _
    rw [algA_def, algB_def, algC_def, h1, h1, h1, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul, hba]
  have hid : ⁅algB S n m ℓ, algA S n m ℓ⁆ - algC S n m ℓ =
      (algA S n m ℓ + algB S n m ℓ + algA S n m ℓ * algB S n m ℓ) * algC S n m ℓ := by
    rw [Ring.lie_def]
    calc algB S n m ℓ * algA S n m ℓ - algA S n m ℓ * algB S n m ℓ - algC S n m ℓ
        = ((1 + algB S n m ℓ) * (1 + algA S n m ℓ) -
            (1 + algA S n m ℓ) * (1 + algB S n m ℓ)) - algC S n m ℓ := by noncomm_ring
      _ = ((1 + algA S n m ℓ) * (1 + algB S n m ℓ) * (1 + algC S n m ℓ) -
            (1 + algA S n m ℓ) * (1 + algB S n m ℓ)) - algC S n m ℓ := by rw [hprod]
      _ = (algA S n m ℓ + algB S n m ℓ + algA S n m ℓ * algB S n m ℓ) * algC S n m ℓ := by
          noncomm_ring
  rw [hid]
  have hA1 := mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)
  have hB1 := mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)
  have hAB1 : algA S n m ℓ * algB S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
    ideal_pow_antitone_approx _ (by decide : 1 ≤ 2) (mul_mem_relAugIdeal_pow_add hA1 hB1)
  exact mul_mem_relAugIdeal_pow_add (add_mem (add_mem hA1 hB1) hAB1)
    (algC_mem_relAugIdeal_sq 𝔫 n m ℓ)

private lemma sub_linear_pows_mem_of_sub_mem_sq {S : Type*} [CommRing S] (𝔫 : Ideal S)
    {n m ℓ : ℕ} {X : MonoidAlgebra S (GroupH n m ℓ)} {s t : S}
    (hX : X - (s • algA S n m ℓ + t • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2) :
    X ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 ∧
      (s • algA S n m ℓ + t • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 ∧
      X ^ 2 - (s • algA S n m ℓ + t • algB S n m ℓ) ^ 2 ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 ∧
      X ^ 4 - (s • algA S n m ℓ + t • algB S n m ℓ) ^ 4 ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
  let U := s • algA S n m ℓ + t • algB S n m ℓ
  have hU1 : U ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
    add_mem
      (smul_mem_relAugIdeal_pow s (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)))
      (smul_mem_relAugIdeal_pow t (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)))
  have hX1 : X ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 := by
    have h := add_mem (ideal_pow_antitone_approx _ (by decide : 1 ≤ 2) hX) hU1
    dsimp only [U] at h; rwa [sub_add_cancel] at h
  have hsq : X ^ 2 - U ^ 2 ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 :=
    sq_sub_sq_mem_relAugIdeal_pow hX1 hU1 hX
  have h4diff : X ^ 4 - U ^ 4 ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
    rw [show X ^ 4 = (X ^ 2) ^ 2 by noncomm_ring, show U ^ 4 = (U ^ 2) ^ 2 by noncomm_ring]
    exact sq_sub_sq_mem_relAugIdeal_pow
      (by simpa using pow_mem_relAugIdeal_pow_mul hX1 2)
      (by simpa using pow_mem_relAugIdeal_pow_mul hU1 2) hsq
  exact ⟨hX1, hU1, hsq, h4diff⟩

/-- Square approximation $(s A + t B)^2 \equiv s^2 A^2 + t^2 B^2 + s t C \pmod{\Theta^3}$. -/
theorem algA_algB_linear_sq_sub_mem_pow_three {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h2_mem : (2 : S) ∈ 𝔫) (n m ℓ : ℕ) (s t : S) :
    (s • algA S n m ℓ + t • algB S n m ℓ) ^ 2 -
      (s ^ 2 • algA S n m ℓ ^ 2 + t ^ 2 • algB S n m ℓ ^ 2 + (s * t) • algC S n m ℓ) ∈
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 := by
  let A := algA S n m ℓ; let B := algB S n m ℓ; let C := algC S n m ℓ
  have hexp : (s • A + t • B) ^ 2 =
      s ^ 2 • A ^ 2 + t ^ 2 • B ^ 2 + (s * t) • (A * B + B * A) := by
    rw [sq (s • A + t • B), add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, ← sq, ← sq, ← sq, ← sq, mul_comm t s, smul_add]
    abel
  have hab : A * B + B * A - C = 2 * (A * B) + (⁅B, A⁆ - C) := by
    rw [Ring.lie_def]; noncomm_ring
  have hid : (s • A + t • B) ^ 2 - (s ^ 2 • A ^ 2 + t ^ 2 • B ^ 2 + (s * t) • C) =
      (s * t) • (2 * (A * B)) + (s * t) • (⁅B, A⁆ - C) := by
    rw [hexp, ← smul_add (s * t), ← hab, smul_sub]; abel
  rw [hid]
  have h2AB : 2 * (A * B) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 :=
    two_mul_mem_relAugIdeal_pow_succ h2_mem
      (mul_mem_relAugIdeal_pow_add (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ))
        (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)))
  exact add_mem (smul_mem_relAugIdeal_pow (s * t) h2AB)
    (smul_mem_relAugIdeal_pow (s * t) (lie_algB_algA_sub_algC_mem_pow_three 𝔫 n m ℓ))

/-- General square approximation: if $X \equiv s A + t B \pmod{\Theta^2}$, then
$X^2 \equiv s^2 A^2 + t^2 B^2 + s t C \pmod{\Theta^3}$. -/
theorem sq_sub_mem_pow_three_of_sub_mem_sq {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} {X : MonoidAlgebra S (GroupH n m ℓ)} {s t : S}
    (hX : X - (s • algA S n m ℓ + t • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2) :
    X ^ 2 - (s ^ 2 • algA S n m ℓ ^ 2 + t ^ 2 • algB S n m ℓ ^ 2 + (s * t) • algC S n m ℓ) ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 := by
  obtain ⟨_, _, hsq, _⟩ := sub_linear_pows_mem_of_sub_mem_sq 𝔫 hX
  simpa only [sub_add_sub_cancel] using
    add_mem hsq (algA_algB_linear_sq_sub_mem_pow_three 𝔫 h2_mem n m ℓ s t)

/-- Residue-field formulation of the square approximation in $\Theta^2 / \Theta^3$. -/
theorem stepQuot_sq_of_quotient_coords {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} {X : MonoidAlgebra S (GroupH n m ℓ)}
    (hX : X ∈ relAugIdeal (GroupH n m ℓ) 𝔫) (α β : S ⧸ 𝔫)
    (hcoords : thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 hX) =
      α • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)) +
        β • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ))) :
    thetaClass 𝔫 2 (pow_mem_relAugIdeal_pow hX 2) =
      α ^ 2 • thetaClass 𝔫 2 (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) 2) +
        β ^ 2 • thetaClass 𝔫 2 (pow_mem_relAugIdeal_pow (algB_mem_relAugIdeal 𝔫 n m ℓ) 2) +
        (α * β) • thetaClass 𝔫 2 (algC_mem_relAugIdeal_sq 𝔫 n m ℓ) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective β
  have hsub := (sub_mem_relAugIdeal_sq_iff_quotient_coords 𝔫 hX s t).mpr hcoords
  rw [← map_pow, ← map_pow, ← map_mul, ← thetaClass_smul, ← thetaClass_smul, ← thetaClass_smul,
    ← thetaClass_add, ← thetaClass_add, thetaClass_eq_iff 𝔫 2]
  exact sq_sub_mem_pow_three_of_sub_mem_sq 𝔫 h2_mem hsub

private lemma lie_algC_single_sub_one_sub_two_mul_algC_mem_pow_four {S : Type*} [CommRing S]
    [CharP S 4] (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} {g : GroupH n m ℓ}
    (hcomm : paperComm (genC n m ℓ) g = (genC n m ℓ ^ 2)⁻¹) :
    ⁅algC S n m ℓ, MonoidAlgebra.single g 1 - 1⁆ - 2 * algC S n m ℓ ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
  have h4 : (4 : S) = 0 := CharP.cast_eq_zero S 4
  let c := genC n m ℓ; let d := paperComm c g
  let C := algC S n m ℓ; let G := MonoidAlgebra.single g (1 : S) - 1
  let D := MonoidAlgebra.single d (1 : S) - 1
  have hc_lc2 : c ∈ lowerCentral (GroupH n m ℓ) 2 := by
    rw [lowerCentral_two, commutator_groupH_eq_zpowers]; exact Subgroup.mem_zpowers _
  have hd_lc3 : d ∈ lowerCentral (GroupH n m ℓ) 3 := by
    rw [lowerCentral_succ_succ]
    have hd_comm : d = ⁅c⁻¹, g⁻¹⁆ := by
      dsimp only [d]; rw [paperComm_def, commutatorElement_def]; group
    rw [hd_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hc_lc2) (Subgroup.mem_top _)
  have hC2 : C ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 := algC_mem_relAugIdeal_sq 𝔫 n m ℓ
  have hD3 : D ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 3 :=
    single_sub_one_mem_relAugIdeal_pow_of_mem_lowerCentral 𝔫 (by decide : 1 ≤ 3) hd_lc3
  have hG1 : G ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
    mem_relAugIdeal_pow_one 𝔫 (augIdeal_le_relAugIdeal _ 𝔫 (single_sub_one_mem_augIdeal g))
  have hcg : c * g = g * c * d := by dsimp only [d]; rw [paperComm_def]; group
  have hprod : (1 + C) * (1 + G) = (1 + G) * (1 + C) * (1 + D) := by
    have h1 : ∀ u : GroupH n m ℓ,
        1 + (MonoidAlgebra.single u (1 : S) - 1) = MonoidAlgebra.single u 1 := fun _ ↦
      add_sub_cancel 1 _
    dsimp only [C, G, D]
    rw [algC_def, h1, h1, h1, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul, hcg]
  have hlie_sub_D : ⁅C, G⁆ - D ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
    have hid : ⁅C, G⁆ - D = (G + C + G * C) * D := by
      rw [Ring.lie_def]
      calc C * G - G * C - D
          = ((1 + C) * (1 + G) - (1 + G) * (1 + C)) - D := by noncomm_ring
        _ = ((1 + G) * (1 + C) * (1 + D) - (1 + G) * (1 + C)) - D := by rw [hprod]
        _ = (G + C + G * C) * D := by noncomm_ring
    rw [hid]
    have hC1 : C ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
      ideal_pow_antitone_approx _ (by decide : 1 ≤ 2) hC2
    have hGC1 : G * C ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
      ideal_pow_antitone_approx _ (by decide : 1 ≤ 3) (mul_mem_relAugIdeal_pow_add hG1 hC2)
    exact mul_mem_relAugIdeal_pow_add (add_mem (add_mem hG1 hC1) hGC1) hD3
  have hc2d : c ^ 2 * d = 1 := by dsimp only [d]; rw [hcomm, mul_inv_cancel]
  have hrel : (1 + C) ^ 2 * (1 + D) = 1 := by
    dsimp only [C, D]
    rw [algC_def, add_sub_cancel, add_sub_cancel, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.single_mul_single, one_mul, hc2d, MonoidAlgebra.one_def]
  have hD_add_2C : D + 2 * C = -(C ^ 2 + 2 * (C * D) + C ^ 2 * D) := by
    have hzero : (1 + C) ^ 2 * (1 + D) - 1 = 0 := sub_eq_zero.mpr hrel
    have hexp : (1 + C) ^ 2 * (1 + D) - 1 =
        (D + 2 * C) + (C ^ 2 + 2 * (C * D) + C ^ 2 * D) := by noncomm_ring
    rw [hexp] at hzero; exact eq_neg_of_add_eq_zero_left hzero
  have hD_sub_2C : D - 2 * C ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
    rw [sub_eq_add_neg, (two_mul_eq_neg_two_mul_algebra_of_four_eq_zero h4 C).symm, hD_add_2C]
    have hC_sq : C ^ 2 ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
      rw [sq]; exact mul_mem_relAugIdeal_pow_add hC2 hC2
    have h2CD : 2 * (C * D) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
      two_mul_mem_relAugIdeal_pow_succ h2_mem
        (ideal_pow_antitone_approx _ (by decide : 3 ≤ 5) (mul_mem_relAugIdeal_pow_add hC2 hD3))
    have hC2D : C ^ 2 * D ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
      ideal_pow_antitone_approx _ (by decide : 4 ≤ 7) (mul_mem_relAugIdeal_pow_add hC_sq hD3)
    exact neg_mem (add_mem (add_mem hC_sq h2CD) hC2D)
  simpa only [sub_add_sub_cancel] using add_mem hlie_sub_D hD_sub_2C

/-- Commutator approximation $[C, A] \equiv 2 C \pmod{\Theta^4}$. -/
theorem lie_algC_algA_sub_two_mul_algC_mem_pow_four {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) (n m ℓ : ℕ) :
    ⁅algC S n m ℓ, algA S n m ℓ⁆ - 2 * algC S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
  lie_algC_single_sub_one_sub_two_mul_algC_mem_pow_four 𝔫 h2_mem (paperComm_genC_genA n m ℓ)

/-- Commutator approximation $[C, B] \equiv 2 C \pmod{\Theta^4}$. -/
theorem lie_algC_algB_sub_two_mul_algC_mem_pow_four {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) (n m ℓ : ℕ) :
    ⁅algC S n m ℓ, algB S n m ℓ⁆ - 2 * algC S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
  lie_algC_single_sub_one_sub_two_mul_algC_mem_pow_four 𝔫 h2_mem (paperComm_genC_genB n m ℓ)

private lemma lie_smul_smul {S A : Type*} [CommRing S] [Ring A] [Algebra S A] (r₁ r₂ : S)
    (x y : A) : ⁅r₁ • x, r₂ • y⁆ = (r₁ * r₂) • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm r₂ r₁,
    ← smul_sub]

private lemma lie_algC_sq_mem_pow_five {S : Type*} [CommRing S] [CharP S 4] (𝔫 : Ideal S)
    (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} {P : MonoidAlgebra S (GroupH n m ℓ)}
    (hz : P ^ 2 - 2 * P ∈ Subalgebra.center S (MonoidAlgebra S (GroupH n m ℓ)))
    (hCP : ⁅algC S n m ℓ, P⁆ - 2 * algC S n m ℓ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4) :
    ⁅algC S n m ℓ, P ^ 2⁆ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
  have h4SH : (4 : MonoidAlgebra S (GroupH n m ℓ)) = 0 :=
    algebra_four_eq_zero S (MonoidAlgebra S (GroupH n m ℓ))
  let C := algC S n m ℓ; let z := P ^ 2 - 2 * P
  have hzC := Subalgebra.mem_center_iff.mp hz C
  have hlie_eq : ⁅C, P ^ 2⁆ = 2 * (⁅C, P⁆ - 2 * C) := by
    rw [(sub_add_cancel (P ^ 2) (2 * P)).symm, Ring.lie_def, Ring.lie_def]
    calc C * (z + 2 * P) - (z + 2 * P) * C
        = (C * z - z * C) + 2 * (C * P - P * C - 2 * C) +
            (4 : MonoidAlgebra S (GroupH n m ℓ)) * C := by noncomm_ring
      _ = 2 * (C * P - P * C - 2 * C) := by
          rw [hzC.symm, sub_self, zero_add, h4SH, zero_mul, add_zero]
  rw [hlie_eq]; exact two_mul_mem_relAugIdeal_pow_succ h2_mem hCP

/-- Fourth-power approximation
$(s A + t B)^4 \equiv s^4 A^4 + t^4 B^4 + s^2 t^2 C^2 \pmod{\Theta^5}$. -/
theorem algA_algB_linear_pow_four_sub_mem_pow_five {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) (n m ℓ : ℕ) (s t : S) :
    (s • algA S n m ℓ + t • algB S n m ℓ) ^ 4 -
      (s ^ 4 • algA S n m ℓ ^ 4 + t ^ 4 • algB S n m ℓ ^ 4 +
        (s ^ 2 * t ^ 2) • algC S n m ℓ ^ 2) ∈
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
  have h4SH : (4 : MonoidAlgebra S (GroupH n m ℓ)) = 0 :=
    algebra_four_eq_zero S (MonoidAlgebra S (GroupH n m ℓ))
  let A := algA S n m ℓ; let B := algB S n m ℓ; let C := algC S n m ℓ
  let U := (s • A + t • B) ^ 2
  let X₁ := s ^ 2 • A ^ 2; let X₂ := t ^ 2 • B ^ 2; let X₃ := (s * t) • C
  let V := X₁ + X₂ + X₃
  have hU2 : U ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 := by
    have hlin : s • A + t • B ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 1 :=
      add_mem
        (smul_mem_relAugIdeal_pow s (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)))
        (smul_mem_relAugIdeal_pow t (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)))
    simpa using pow_mem_relAugIdeal_pow_mul hlin 2
  have hX₁2 : X₁ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 :=
    smul_mem_relAugIdeal_pow _ (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) 2)
  have hX₂2 : X₂ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 :=
    smul_mem_relAugIdeal_pow _ (pow_mem_relAugIdeal_pow (algB_mem_relAugIdeal 𝔫 n m ℓ) 2)
  have hX₃2 : X₃ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 :=
    smul_mem_relAugIdeal_pow _ (algC_mem_relAugIdeal_sq 𝔫 n m ℓ)
  have hU_sq_sub_V_sq : (s • A + t • B) ^ 4 - V ^ 2 ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
    rw [show (s • A + t • B) ^ 4 = U ^ 2 by dsimp only [U]; noncomm_ring]
    exact sq_sub_sq_mem_relAugIdeal_pow hU2 (add_mem (add_mem hX₁2 hX₂2) hX₃2)
      (algA_algB_linear_sq_sub_mem_pow_three 𝔫 h2_mem n m ℓ s t)
  have hB2A2 : ⁅B ^ 2, A ^ 2⁆ = 0 := by
    let zA := A ^ 2 - 2 * A; let zB := B ^ 2 - 2 * B
    have hzA := Subalgebra.mem_center_iff.mp (algA_sq_sub_two_mul_mem_center S n m ℓ)
    have hzB := Subalgebra.mem_center_iff.mp (algB_sq_sub_two_mul_mem_center S n m ℓ)
    rw [(sub_add_cancel (A ^ 2) (2 * A)).symm, (sub_add_cancel (B ^ 2) (2 * B)).symm,
      Ring.lie_def]
    calc (zB + 2 * B) * (zA + 2 * A) - (zA + 2 * A) * (zB + 2 * B)
        = (zB * zA - zA * zB) + 2 * (B * zA - zA * B) + 2 * (zB * A - A * zB) +
            (4 : MonoidAlgebra S (GroupH n m ℓ)) * (B * A - A * B) := by noncomm_ring
      _ = 0 := by
          rw [hzA zB, sub_self, hzA B, sub_self, mul_zero, (hzB A).symm, sub_self, mul_zero,
            h4SH, zero_mul, add_zero, add_zero, add_zero]
  have hCA2 := lie_algC_sq_mem_pow_five 𝔫 h2_mem (algA_sq_sub_two_mul_mem_center S n m ℓ)
    (lie_algC_algA_sub_two_mul_algC_mem_pow_four 𝔫 h2_mem n m ℓ)
  have hCB2 := lie_algC_sq_mem_pow_five 𝔫 h2_mem (algB_sq_sub_two_mul_mem_center S n m ℓ)
    (lie_algC_algB_sub_two_mul_algC_mem_pow_four 𝔫 h2_mem n m ℓ)
  have hpair : ∀ {P Q : MonoidAlgebra S (GroupH n m ℓ)},
      P ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 → Q ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2 →
      ⁅Q, P⁆ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 →
      P * Q + Q * P ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := fun {P Q} hP hQ hlie ↦ by
    rw [show P * Q + Q * P = 2 * (P * Q) + ⁅Q, P⁆ by rw [Ring.lie_def]; noncomm_ring]
    exact add_mem
      (two_mul_mem_relAugIdeal_pow_succ h2_mem (mul_mem_relAugIdeal_pow_add hP hQ)) hlie
  have hV_sq : V ^ 2 - (X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
    rw [show V ^ 2 - (X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2) =
        (X₁ * X₂ + X₂ * X₁) + (X₁ * X₃ + X₃ * X₁) + (X₂ * X₃ + X₃ * X₂) by
      dsimp only [V]; noncomm_ring]
    refine add_mem (add_mem (hpair hX₁2 hX₂2 ?_) (hpair hX₁2 hX₃2 ?_)) (hpair hX₂2 hX₃2 ?_)
    · dsimp only [X₁, X₂]; rw [lie_smul_smul, hB2A2, smul_zero]; exact zero_mem _
    · dsimp only [X₁, X₃]; rw [lie_smul_smul]; exact smul_mem_relAugIdeal_pow _ hCA2
    · dsimp only [X₂, X₃]; rw [lie_smul_smul]; exact smul_mem_relAugIdeal_pow _ hCB2
  have hX_sq_eq : X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 =
      s ^ 4 • A ^ 4 + t ^ 4 • B ^ 4 + (s ^ 2 * t ^ 2) • C ^ 2 := by
    dsimp only [X₁, X₂, X₃]
    have hsmul_sq : ∀ (r : S) (P : MonoidAlgebra S (GroupH n m ℓ)),
        (r • P) ^ 2 = r ^ 2 • P ^ 2 := fun r P ↦ by rw [sq, smul_mul_smul_comm, ← sq, ← sq]
    rw [hsmul_sq, hsmul_sq, hsmul_sq]
    congr 2 <;> simp [← pow_mul, mul_pow]
  rw [← hX_sq_eq]
  simpa only [sub_add_sub_cancel] using add_mem hU_sq_sub_V_sq hV_sq

/-- General fourth-power approximation: if $X \equiv s A + t B \pmod{\Theta^2}$, then
$X^4 \equiv s^4 A^4 + t^4 B^4 + s^2 t^2 C^2 \pmod{\Theta^5}$. -/
theorem pow_four_sub_mem_pow_five_of_sub_mem_sq {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} {X : MonoidAlgebra S (GroupH n m ℓ)}
    {s t : S}
    (hX : X - (s • algA S n m ℓ + t • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2) :
    X ^ 4 - (s ^ 4 • algA S n m ℓ ^ 4 + t ^ 4 • algB S n m ℓ ^ 4 +
      (s ^ 2 * t ^ 2) • algC S n m ℓ ^ 2) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 5 := by
  obtain ⟨_, _, _, h4diff⟩ := sub_linear_pows_mem_of_sub_mem_sq 𝔫 hX
  simpa only [sub_add_sub_cancel] using
    add_mem h4diff (algA_algB_linear_pow_four_sub_mem_pow_five 𝔫 h2_mem n m ℓ s t)

/-- Residue-field formulation of the fourth-power approximation in $\Theta^4 / \Theta^5$. -/
theorem stepQuot_pow_four_of_quotient_coords {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} {X : MonoidAlgebra S (GroupH n m ℓ)}
    (hX : X ∈ relAugIdeal (GroupH n m ℓ) 𝔫) (α β : S ⧸ 𝔫)
    (hcoords : thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 hX) =
      α • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)) +
        β • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ))) :
    thetaClass 𝔫 4 (pow_mem_relAugIdeal_pow hX 4) =
      α ^ 4 • thetaClass 𝔫 4 (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) 4) +
        β ^ 4 • thetaClass 𝔫 4 (pow_mem_relAugIdeal_pow (algB_mem_relAugIdeal 𝔫 n m ℓ) 4) +
        (α ^ 2 * β ^ 2) •
          thetaClass 𝔫 4 (pow_mem_relAugIdeal_pow_mul (algC_mem_relAugIdeal_sq 𝔫 n m ℓ) 2) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective β
  have hsub := (sub_mem_relAugIdeal_sq_iff_quotient_coords 𝔫 hX s t).mpr hcoords
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul,
    ← thetaClass_smul, ← thetaClass_smul, ← thetaClass_smul,
    ← thetaClass_add, ← thetaClass_add, thetaClass_eq_iff 𝔫 4]
  exact pow_four_sub_mem_pow_five_of_sub_mem_sq 𝔫 h2_mem hsub

/-- In characteristic $4$, $B^{2^{m + 1}} = A^{2^{m + 1}}$ in $S[H]$. -/
theorem algB_pow_two_pow_succ_eq_algA_pow (S : Type*) [CommRing S] [CharP S 4] (n m ℓ : ℕ) :
    algB S n m ℓ ^ (2 ^ (m + 1)) = algA S n m ℓ ^ (2 ^ (m + 1)) := by
  have h4 : (4 : S) = 0 := CharP.cast_eq_zero S 4
  have hA := single_sub_one_pow_two_pow_of_four_eq_zero h4 (genA n m ℓ) (n := m + 1) (by omega)
  have hB := single_sub_one_pow_two_pow_of_four_eq_zero h4 (genB n m ℓ) (n := m + 1) (by omega)
  have hbm1 : genB n m ℓ ^ (2 ^ (m + 1)) = genA n m ℓ ^ (2 ^ (m + 1)) := by
    rw [pow_succ, pow_mul, genB_pow, ← pow_mul, ← pow_succ]
  rw [algB_def, algA_def, hB, hA, Nat.add_sub_cancel, genB_pow, hbm1]

/-- In characteristic $4$, if $\ell < m$, then $C^{2^m} = 0$ in $S[H]$. -/
theorem algC_pow_two_pow_eq_zero (S : Type*) [CommRing S] [CharP S 4] {n m ℓ : ℕ}
    (hℓm : ℓ < m) : algC S n m ℓ ^ (2 ^ m) = 0 := by
  have hC := single_sub_one_pow_two_pow_of_four_eq_zero (CharP.cast_eq_zero S 4) (genC n m ℓ)
    (n := m) (by omega)
  have hc1 : genC n m ℓ ^ (2 ^ (m - 1)) = 1 := by
    have hmul : 2 ^ (m - 1) = 2 ^ ℓ * 2 ^ (m - 1 - ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hmul, pow_mul, genC_pow, one_pow]
  have hc2 : genC n m ℓ ^ (2 ^ m) = 1 := by
    have hmul : 2 ^ m = 2 ^ ℓ * 2 ^ (m - ℓ) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hmul, pow_mul, genC_pow, one_pow]
  rw [algC_def, hC, hc1, hc2, ← MonoidAlgebra.one_def, sub_self, mul_zero, add_zero]

/-- $2^{m + 1}$-th power approximation for $\ell < m$:
$(s A + t B)^{2^{m + 1}} \equiv (s + t)^{2^{m + 1}} A^{2^{m + 1}}
\pmod{\Theta^{1 + 2^{m + 1}}}$. -/
theorem algA_algB_linear_pow_two_pow_succ_sub_mem {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hℓm : ℓ < m) (s t : S) :
    (s • algA S n m ℓ + t • algB S n m ℓ) ^ (2 ^ (m + 1)) -
      (s + t) ^ (2 ^ (m + 1)) • algA S n m ℓ ^ (2 ^ (m + 1)) ∈
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
  have h4 : (4 : S) = 0 := CharP.cast_eq_zero S 4
  let A := algA S n m ℓ; let B := algB S n m ℓ; let C := algC S n m ℓ
  have hA1 := mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)
  have hB1 := mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ)
  have hstep1 : (s • A + t • B) ^ (2 ^ (m + 1)) -
      (s ^ (2 ^ (m + 1)) • A ^ (2 ^ (m + 1)) + t ^ (2 ^ (m + 1)) • B ^ (2 ^ (m + 1)) +
        (s ^ (2 ^ m) * t ^ (2 ^ m)) • C ^ (2 ^ m)) ∈
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
    · simpa [Nat.add_comm 1] using algA_algB_linear_pow_four_sub_mem_pow_five 𝔫 h2_mem n 1 ℓ s t
    · let k := m - 1
      have hk1 : 1 ≤ k := by omega
      have h4k : 4 * 2 ^ k = 2 ^ (m + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
      have h4k_pred : 4 * 2 ^ (k - 1) = 2 ^ m := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
      let U := (s • A + t • B) ^ 4
      let X₁ := s ^ 4 • A ^ 4; let X₂ := t ^ 4 • B ^ 4; let X₃ := (s ^ 2 * t ^ 2) • C ^ 2
      let V := X₁ + X₂ + X₃
      have hU4 : U ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
        simpa using pow_mem_relAugIdeal_pow_mul
          (add_mem (smul_mem_relAugIdeal_pow s hA1) (smul_mem_relAugIdeal_pow t hB1)) 4
      have hX₁4 : X₁ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
        smul_mem_relAugIdeal_pow _ (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) 4)
      have hX₂4 : X₂ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
        smul_mem_relAugIdeal_pow _ (pow_mem_relAugIdeal_pow (algB_mem_relAugIdeal 𝔫 n m ℓ) 4)
      have hX₃4 : X₃ ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 :=
        smul_mem_relAugIdeal_pow _
          (pow_mem_relAugIdeal_pow_mul (algC_mem_relAugIdeal_sq 𝔫 n m ℓ) 2)
      have hUVk : U ^ (2 ^ k) - V ^ (2 ^ k) ∈
          relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
        have h := pow_two_pow_sub_mem_relAugIdeal_pow hU4 (add_mem (add_mem hX₁4 hX₂4) hX₃4)
          (algA_algB_linear_pow_four_sub_mem_pow_five 𝔫 h2_mem n m ℓ s t) k
        rwa [h4k, Nat.add_comm _ 1] at h
      rw [show U ^ (2 ^ k) = (s • A + t • B) ^ (2 ^ (m + 1)) by
        dsimp only [U]; rw [← pow_mul, h4k]] at hUVk
      have hcX₁ := Subalgebra.smul_mem _ (algA_pow_four_mem_center S n m ℓ) (s ^ 4)
      have hcX₂ := Subalgebra.smul_mem _ (algB_pow_four_mem_center S n m ℓ) (t ^ 4)
      have hcomm12 : Commute X₁ X₂ := (Subalgebra.mem_center_iff.mp hcX₁ X₂).symm
      have hcomm12_3 : Commute (X₁ + X₂) X₃ :=
        (Subalgebra.mem_center_iff.mp (Subalgebra.add_mem _ hcX₁ hcX₂) X₃).symm
      have hVk_expand : V ^ (2 ^ k) - (X₁ ^ (2 ^ k) + X₂ ^ (2 ^ k) + X₃ ^ (2 ^ k)) ∈
          relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
        have hp1 := add_pow_two_pow_of_four_eq_zero h4 hcomm12_3 hk1
        have hp2 := add_pow_two_pow_of_four_eq_zero h4 hcomm12 hk1
        rw [show V ^ (2 ^ k) - (X₁ ^ (2 ^ k) + X₂ ^ (2 ^ k) + X₃ ^ (2 ^ k)) =
            2 * (X₁ ^ (2 ^ (k - 1)) * X₂ ^ (2 ^ (k - 1))) +
              2 * ((X₁ + X₂) ^ (2 ^ (k - 1)) * X₃ ^ (2 ^ (k - 1))) by
          dsimp only [V]; rw [hp1, hp2]; abel]
        have h2m_add : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, mul_two]
        have h2cross : ∀ {P Q : MonoidAlgebra S (GroupH n m ℓ)},
            P ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 → Q ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 →
            2 * (P ^ (2 ^ (k - 1)) * Q ^ (2 ^ (k - 1))) ∈
              relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := fun {P Q} hP hQ ↦ by
          have hpP : P ^ (2 ^ (k - 1)) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ (2 ^ m) := by
            simpa [h4k_pred] using pow_mem_relAugIdeal_pow_mul hP (2 ^ (k - 1))
          have hpQ : Q ^ (2 ^ (k - 1)) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ (2 ^ m) := by
            simpa [h4k_pred] using pow_mem_relAugIdeal_pow_mul hQ (2 ^ (k - 1))
          rw [Nat.add_comm 1]
          exact two_mul_mem_relAugIdeal_pow_succ h2_mem
            (h2m_add ▸ mul_mem_relAugIdeal_pow_add hpP hpQ)
        exact add_mem (h2cross hX₁4 hX₂4) (h2cross (add_mem hX₁4 hX₂4) hX₃4)
      have hsmul_pow : ∀ (r : S) (P : MonoidAlgebra S (GroupH n m ℓ)) (q : ℕ),
          (r • P) ^ q = r ^ q • P ^ q := fun r P q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]
      have h2k : 2 * 2 ^ k = 2 ^ m := by rw [mul_comm, ← pow_succ]; congr 1; omega
      have hX_pows : X₁ ^ (2 ^ k) + X₂ ^ (2 ^ k) + X₃ ^ (2 ^ k) =
          s ^ (2 ^ (m + 1)) • A ^ (2 ^ (m + 1)) + t ^ (2 ^ (m + 1)) • B ^ (2 ^ (m + 1)) +
            (s ^ (2 ^ m) * t ^ (2 ^ m)) • C ^ (2 ^ m) := by
        dsimp only [X₁, X₂, X₃]
        rw [hsmul_pow, hsmul_pow, hsmul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          h4k, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, h2k]
      rw [hX_pows] at hVk_expand
      simpa only [sub_add_sub_cancel] using add_mem hUVk hVk_expand
  rw [algB_pow_two_pow_succ_eq_algA_pow S n m ℓ, algC_pow_two_pow_eq_zero S hℓm,
    smul_zero, add_zero, ← add_smul] at hstep1
  have hst : (s + t) ^ (2 ^ (m + 1)) =
      s ^ (2 ^ (m + 1)) + t ^ (2 ^ (m + 1)) + 2 * (s ^ (2 ^ m) * t ^ (2 ^ m)) := by
    simpa using add_pow_two_pow_of_four_eq_zero_ring h4 (Commute.all s t) (n := m + 1) (by omega)
  have h2Apow : (2 * (s ^ (2 ^ m) * t ^ (2 ^ m))) • A ^ (2 ^ (m + 1)) ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
    rw [Nat.add_comm 1]
    exact smul_mem_relAugIdeal_pow_succ (Ideal.mul_mem_right _ 𝔫 h2_mem)
      (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) (2 ^ (m + 1)))
  have hdiff2 : (s ^ (2 ^ (m + 1)) + t ^ (2 ^ (m + 1))) • A ^ (2 ^ (m + 1)) -
      (s + t) ^ (2 ^ (m + 1)) • A ^ (2 ^ (m + 1)) ∈
        relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
    rw [hst, add_smul (s ^ (2 ^ (m + 1)) + t ^ (2 ^ (m + 1))) (2 * (s ^ (2 ^ m) * t ^ (2 ^ m))),
      sub_add_cancel_left]
    exact neg_mem h2Apow
  simpa only [sub_add_sub_cancel] using add_mem hstep1 hdiff2

/-- General $2^{m + 1}$-th power approximation: for $\ell < m$, if
$X \equiv s A + t B \pmod{\Theta^2}$, then
$X^{2^{m + 1}} \equiv (s + t)^{2^{m + 1}} A^{2^{m + 1}} \pmod{\Theta^{1 + 2^{m + 1}}}$. -/
theorem pow_two_pow_succ_sub_mem_of_sub_mem_sq {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hℓm : ℓ < m)
    {X : MonoidAlgebra S (GroupH n m ℓ)} {s t : S}
    (hX : X - (s • algA S n m ℓ + t • algB S n m ℓ) ∈ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 2) :
    X ^ (2 ^ (m + 1)) - (s + t) ^ (2 ^ (m + 1)) • algA S n m ℓ ^ (2 ^ (m + 1)) ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
  obtain ⟨hX1, hU1, _, h4diff⟩ := sub_linear_pows_mem_of_sub_mem_sq 𝔫 hX
  have hpow_diff : X ^ (2 ^ (m + 1)) - (s • algA S n m ℓ + t • algB S n m ℓ) ^ (2 ^ (m + 1)) ∈
      relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
    have h4m : 4 * 2 ^ (m - 1) = 2 ^ (m + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
    have h := pow_two_pow_sub_mem_relAugIdeal_pow
      (by simpa using pow_mem_relAugIdeal_pow_mul hX1 4)
      (by simpa using pow_mem_relAugIdeal_pow_mul hU1 4) h4diff (m - 1)
    rwa [← pow_mul, ← pow_mul, h4m, Nat.add_comm _ 1] at h
  simpa only [sub_add_sub_cancel] using
    add_mem hpow_diff (algA_algB_linear_pow_two_pow_succ_sub_mem 𝔫 h2_mem hℓm s t)

/-- Residue-field formulation of the $2^{m + 1}$-th power approximation in
$\Theta^{2^{m + 1}} / \Theta^{1 + 2^{m + 1}}$. -/
theorem stepQuot_pow_two_pow_succ_of_quotient_coords {S : Type*} [CommRing S] [CharP S 4]
    (𝔫 : Ideal S) (h2_mem : (2 : S) ∈ 𝔫) {n m ℓ : ℕ} (hℓm : ℓ < m)
    {X : MonoidAlgebra S (GroupH n m ℓ)} (hX : X ∈ relAugIdeal (GroupH n m ℓ) 𝔫)
    (α β : S ⧸ 𝔫)
    (hcoords : thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 hX) =
      α • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algA_mem_relAugIdeal 𝔫 n m ℓ)) +
        β • thetaClass 𝔫 1 (mem_relAugIdeal_pow_one 𝔫 (algB_mem_relAugIdeal 𝔫 n m ℓ))) :
    thetaClass 𝔫 (2 ^ (m + 1)) (pow_mem_relAugIdeal_pow hX (2 ^ (m + 1))) =
      (α + β) ^ (2 ^ (m + 1)) •
        thetaClass 𝔫 (2 ^ (m + 1))
          (pow_mem_relAugIdeal_pow (algA_mem_relAugIdeal 𝔫 n m ℓ) (2 ^ (m + 1))) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective β
  have hsub := (sub_mem_relAugIdeal_sq_iff_quotient_coords 𝔫 hX s t).mpr hcoords
  rw [← map_add, ← map_pow, ← thetaClass_smul, thetaClass_eq_iff 𝔫 (2 ^ (m + 1)),
    Nat.add_comm _ 1]
  exact pow_two_pow_succ_sub_mem_of_sub_mem_sq 𝔫 h2_mem hℓm hsub

end CommutatorAndPowerApproximations

/-! ### 5. Cyclic and Dihedral Quotient Reductions -/

section NonVanishingWitnesses

private def genHToCyclicPow (m : ℕ) : Fin 3 → PresentedCyclicPow (m + 1)
  | 0 => cyclicPowU (m + 1) | 1 => cyclicPowU (m + 1) | 2 => 1

private lemma genHToCyclicPow_rels {n m ℓ : ℕ} (hmn : m < n) (r : FreeGroup (Fin 3))
    (hr : r ∈ groupHRels n m ℓ) : FreeGroup.lift (genHToCyclicPow m) r = 1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, genHToCyclicPow]
    have hmul : 2 ^ n = 2 ^ (m + 1) * 2 ^ (n - (m + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hmul, pow_mul, cyclicPowU_pow, one_pow]
  · simp [genHToCyclicPow]
  · simp [genHToCyclicPow]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genHToCyclicPow]; group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToCyclicPow]; group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToCyclicPow]; group

/-- Quotient group homomorphism $H \twoheadrightarrow C_{2^{m + 1}}$ sending $a \mapsto u$,
$b \mapsto u$, and $c \mapsto 1$ when $m < n$. -/
def groupHToCyclicPow {n m ℓ : ℕ} (hmn : m < n) : GroupH n m ℓ →* PresentedCyclicPow (m + 1) :=
  PresentedGroup.toGroup (genHToCyclicPow_rels hmn)

@[simp, grind =] theorem groupHToCyclicPow_genA {n m ℓ : ℕ} (hmn : m < n) :
    groupHToCyclicPow hmn (genA n m ℓ) = cyclicPowU (m + 1) :=
  PresentedGroup.toGroup.of (genHToCyclicPow_rels hmn)
@[simp, grind =] theorem groupHToCyclicPow_genB {n m ℓ : ℕ} (hmn : m < n) :
    groupHToCyclicPow hmn (genB n m ℓ) = cyclicPowU (m + 1) :=
  PresentedGroup.toGroup.of (genHToCyclicPow_rels hmn)
@[simp, grind =] theorem groupHToCyclicPow_genC {n m ℓ : ℕ} (hmn : m < n) :
    groupHToCyclicPow hmn (genC n m ℓ) = 1 :=
  PresentedGroup.toGroup.of (genHToCyclicPow_rels hmn)

theorem groupHToCyclicPow_surjective {n m ℓ : ℕ} (hmn : m < n) :
    Function.Surjective (groupHToCyclicPow (ℓ := ℓ) hmn) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨⟨⟩, rfl⟩; exact ⟨genA n m ℓ, groupHToCyclicPow_genA hmn⟩

/-- Cyclic reduction non-vanishing: if $1 \le m < n$, `[CharP S 4]`, $2 \in \mathfrak{n}$, and
$2 \notin \mathfrak{n}^2$, then
$A^{2^{m + 1}} \notin \Delta(SH : \mathfrak{n})^{1 + 2^{m + 1}}$. -/
theorem algA_pow_two_pow_succ_notMem_relAugIdeal_pow {S : Type*} [CommRing S] [CharP S 4]
    {𝔫 : Ideal S} (h2_mem : (2 : S) ∈ 𝔫) (h2_not_sq : (2 : S) ∉ 𝔫 ^ 2) {n m ℓ : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    algA S n m ℓ ^ (2 ^ (m + 1)) ∉ relAugIdeal (GroupH n m ℓ) 𝔫 ^ (1 + 2 ^ (m + 1)) := by
  intro hmem
  let φ := MonoidAlgebra.mapDomainAlgHom S S (groupHToCyclicPow (ℓ := ℓ) hmn)
  have hφA : φ (algA S n m ℓ) = cyclicPowUAlg S (m + 1) := by
    rw [algA_def, cyclicPowUAlg_def, map_sub, map_one]; simp [φ]
  have himg := mem_relAugIdeal_pow_mapDomainAlgHom (groupHToCyclicPow (ℓ := ℓ) hmn) 𝔫
    (1 + 2 ^ (m + 1)) hmem
  change φ (algA S n m ℓ ^ (2 ^ (m + 1))) ∈ _ at himg
  rw [map_pow, hφA] at himg
  exact cyclicPowUAlg_pow_two_pow_notMem_relAugIdeal_pow (CharP.cast_eq_zero S 4) h2_mem
    h2_not_sq (by omega : 2 ≤ m + 1) himg

private def genHToD16 : Fin 3 → PresentedD16
  | 0 => d16U | 1 => d16V | 2 => d16W

private lemma genHToD16_rels {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r : FreeGroup (Fin 3)) (hr : r ∈ groupHRels n m ℓ) : FreeGroup.lift genHToD16 r = 1 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, genHToD16]
    rw [show 2 ^ n = 2 * 2 ^ (n - 1) by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn],
      pow_mul, d16U_sq, one_pow]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToD16]
    rw [show 2 ^ m = 2 * 2 ^ (m - 1) by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm],
      pow_mul, pow_mul, d16V_sq, d16U_sq, one_pow, inv_one, mul_one]
  · simp only [map_pow, FreeGroup.lift_apply_of, genHToD16]
    rw [show 2 ^ ℓ = 4 * 2 ^ (ℓ - 2) by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, Nat.add_sub_of_le hℓ],
      pow_mul, d16W_pow_four, one_pow]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genHToD16]
    change paperComm d16V d16U * d16W⁻¹ = 1; rw [d16_comm_vu, mul_inv_cancel]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToD16]
    change paperComm d16W d16U * d16W ^ 2 = 1; rw [d16_comm_wu, ← pow_add, d16W_pow_four]
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genHToD16]
    change paperComm d16W d16V * d16W ^ 2 = 1; rw [d16_comm_wv, ← pow_add, d16W_pow_four]

/-- Quotient group homomorphism $H \twoheadrightarrow D_{16}$ sending $a \mapsto u$,
$b \mapsto v$, and $c \mapsto w$ when $2 \le \ell$ and $1 \le m, n$. -/
def groupHToPresentedD16 {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    GroupH n m ℓ →* PresentedD16 :=
  PresentedGroup.toGroup (genHToD16_rels hℓ hm hn)

@[simp, grind =] theorem groupHToPresentedD16_genA {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m)
    (hn : 1 ≤ n) : groupHToPresentedD16 hℓ hm hn (genA n m ℓ) = d16U :=
  PresentedGroup.toGroup.of (genHToD16_rels hℓ hm hn)
@[simp, grind =] theorem groupHToPresentedD16_genB {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m)
    (hn : 1 ≤ n) : groupHToPresentedD16 hℓ hm hn (genB n m ℓ) = d16V :=
  PresentedGroup.toGroup.of (genHToD16_rels hℓ hm hn)
@[simp, grind =] theorem groupHToPresentedD16_genC {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m)
    (hn : 1 ≤ n) : groupHToPresentedD16 hℓ hm hn (genC n m ℓ) = d16W :=
  PresentedGroup.toGroup.of (genHToD16_rels hℓ hm hn)

theorem groupHToPresentedD16_surjective {n m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Surjective (groupHToPresentedD16 hℓ hm hn) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩; fin_cases i
  · exact ⟨genA n m ℓ, groupHToPresentedD16_genA hℓ hm hn⟩
  · exact ⟨genB n m ℓ, groupHToPresentedD16_genB hℓ hm hn⟩
  · exact ⟨genC n m ℓ, groupHToPresentedD16_genC hℓ hm hn⟩

/-- Dihedral reduction non-vanishing: if $2 \le \ell$, $1 \le m, n$, `[CharP S 4]`,
$2 \in \mathfrak{n}$, and $2 \notin \mathfrak{n}^2$, then
$2 C \notin \Delta(SH : \mathfrak{n})^4$. -/
theorem two_mul_algC_notMem_relAugIdeal_pow_four {S : Type*} [CommRing S] [CharP S 4]
    {𝔫 : Ideal S} (h2_mem : (2 : S) ∈ 𝔫) (h2_not_sq : (2 : S) ∉ 𝔫 ^ 2) {n m ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    2 * algC S n m ℓ ∉ relAugIdeal (GroupH n m ℓ) 𝔫 ^ 4 := by
  intro hmem
  let φ := MonoidAlgebra.mapDomainAlgHom S S (groupHToPresentedD16 hℓ hm hn)
  have hφC : φ (algC S n m ℓ) = d16WAlg S := by
    rw [algC_def, d16WAlg_def, map_sub, map_one]; simp [φ]
  have himg := mem_relAugIdeal_pow_mapDomainAlgHom (groupHToPresentedD16 hℓ hm hn) 𝔫 4 hmem
  change φ (2 * algC S n m ℓ) ∈ _ at himg
  rw [map_mul, map_ofNat, hφC,
    two_mul_d16WAlg_mem_relAugIdeal_pow_four_iff 𝔫 h2_mem (CharP.cast_eq_zero S 4)] at himg
  exact h2_not_sq himg

end NonVanishingWitnesses

end Papers.arxiv_2508_14169
