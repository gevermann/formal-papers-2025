module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_2508_07373.GraphActionsVoltage
public import Papers.arxiv_2508_07373.PadicSeriesVal

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.BinomialSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Branched $\mathbb{Z}_p$-Voltage Towers and the Unramified Power Series

Formalizes §6.3 tower carriers and unramified power-series infrastructure of
Gambheera and Vallières (`arXiv:2508.07373v1`) under standard Lean axioms on `TauCeti.SerreGraph`:
branched $\mathbb{Z}_p$-voltage towers $X = X_0 \leftarrow X_1 \leftarrow \cdots \leftarrow X_n
\leftarrow \cdots$, ramified and unramified vertex loci, ramification exponents $k_v$ and $n_1$,
natural transition branched covers $f_{m, n} : X_m \to X_n$, the binomial unit homomorphism
$\rho : \mathbb{Z}_p \to \mathbb{Z}_p\llbracket X \rrbracket^\times$, and the unramified power
series $g(X) = \det(\widetilde{\mathbf{D}} - \widetilde{\mathbf{A}}_\rho) \in
\mathbb{Z}_p\llbracket X \rrbracket$ together with its nonvanishing when every layer $X_n$ is
connected.

## Main declarations

- `levelGroup`, `toLevelGroupHom`, `transitionGroupHom`, `ZpVoltageTower`: finite cyclic quotients
  $\Gamma_n = \mathbb{Z}_p / p^n \mathbb{Z}_p$ and the branched $\mathbb{Z}_p$-voltage tower
  carrier $(X, \mathcal{G}, \alpha)$.
- `ZpVoltageTower.levelSubgroup`, `ZpVoltageTower.levelVoltage`, `ZpVoltageTower.levelGraph`,
  `ZpVoltageTower.unramifiedVertices`, `ZpVoltageTower.ramifiedVertices`, `ZpVoltageTower.ramExp`,
  `ZpVoltageTower.maxRamExp`, `ZpVoltageTower.levelTransitionCover`: finite tower layers
  $X_n = X(\Gamma_n, \mathcal{G}_n, \alpha_n)$, ramification exponents $k_v$ and $n_1$, fiber
  counts, and natural transition branched covers $f_{m, n} : X_m \to X_n$.
- `binomialUnit`, `binomialUnitHom`, `one_add_X_pow_sub_one_dvd_binomialSeries_mul`,
  `evalAtRootSubOne_binomialSeries`, `ZpVoltageTower.unramifiedDegMatrix`,
  `ZpVoltageTower.unramifiedRhoAdjMatrix`, `ZpVoltageTower.unramifiedPowerSeries`,
  `ZpVoltageTower.evalAtRootSubOne_unramifiedPowerSeries`,
  `ZpVoltageTower.unramifiedPowerSeries_ne_zero`: the group homomorphism $\rho : \mathbb{Z}_p \to
  \mathbb{Z}_p\llbracket X \rrbracket^\times$, evaluation at $p$-power roots of unity, the
  unramified power series $g(X)$, and its nonvanishing when all $X_n$ are connected.

## Source correspondence

- §6.3: `levelGroup`, `toLevelGroupHom`, `transitionGroupHom`,
  `ZpVoltageTower`, `ZpVoltageTower.levelSubgroup`, `ZpVoltageTower.levelVoltage`,
  `ZpVoltageTower.levelGraph`, `ZpVoltageTower.unramifiedVertices`,
  `ZpVoltageTower.ramifiedVertices`, `ZpVoltageTower.ramExp`, `ZpVoltageTower.maxRamExp`,
  `ZpVoltageTower.levelTransitionCover`, `binomialUnitHom`,
  `evalAtRootSubOne_binomialSeries`, `ZpVoltageTower.unramifiedPowerSeries`,
  `ZpVoltageTower.evalAtRootSubOne_unramifiedPowerSeries`,
  `ZpVoltageTower.unramifiedPowerSeries_ne_zero`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators Matrix PowerSeries
namespace Papers.arxiv_2508_07373
open scoped Papers.arxiv_2508_07373
noncomputable section
open Finset TauCeti TauCeti.SerreGraph

/-! ### §1. Branched $\mathbb{Z}_p$-Voltage Towers and Transition Branched Covers -/

/-- The finite cyclic level group $\Gamma_n = \mathbb{Z}_p / p^n \mathbb{Z}_p \simeq
\mathbb{Z} / p^n \mathbb{Z}$, written multiplicatively as `Multiplicative (ZMod (p ^ n))`. -/
abbrev levelGroup (p n : ℕ) : Type := Multiplicative (ZMod (p ^ n))

/-- The natural surjective projection $\pi_n : \mathbb{Z}_p \to \Gamma_n$ between multiplicative
wrappers of $\mathbb{Z}_p$ and $\mathbb{Z} / p^n \mathbb{Z}$. -/
def toLevelGroupHom (p n : ℕ) [Fact p.Prime] :
    Multiplicative ℤ_[p] →* levelGroup p n :=
  (PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative

@[simp] theorem toLevelGroupHom_ofAdd (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    toLevelGroupHom p n (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (PadicInt.toZModPow n a) := by
  unfold toLevelGroupHom; rfl

/-- Surjectivity of $\pi_n : \mathbb{Z}_p \to \Gamma_n$. -/
theorem surjective_toLevelGroupHom (p n : ℕ) [Fact p.Prime] :
    Function.Surjective (toLevelGroupHom p n) :=
  TauCeti.surjective_toMultiplicative_toZModPow p n

/-- Natural transition group homomorphism $\Gamma_m \to \Gamma_n$ for $n \le m$, induced by
reduction $\mathbb{Z} / p^m \mathbb{Z} \to \mathbb{Z} / p^n \mathbb{Z}$. -/
def transitionGroupHom (p : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    levelGroup p m →* levelGroup p n :=
  (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))).toAddMonoidHom.toMultiplicative

@[simp] theorem transitionGroupHom_ofAdd (p : ℕ) {n m : ℕ} (hnm : n ≤ m) (x : ZMod (p ^ m)) :
    transitionGroupHom p hnm (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)) x) := by
  unfold transitionGroupHom; rfl

/-- Compatibility of `transitionGroupHom` with `toLevelGroupHom`: $\pi_{m, n} \circ \pi_m =
\pi_n$. -/
@[simp] theorem transitionGroupHom_comp_toLevelGroupHom (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (hnm : n ≤ m) :
    (transitionGroupHom p hnm).comp (toLevelGroupHom p m) = toLevelGroupHom p n :=
  MonoidHom.ext fun x ↦ by
    rw [← ofAdd_toAdd x, MonoidHom.comp_apply, toLevelGroupHom_ofAdd, transitionGroupHom_ofAdd,
      toLevelGroupHom_ofAdd, ZMod.castHom_apply, PadicInt.cast_toZModPow n m hnm x.toAdd]

@[simp] theorem transitionGroupHom_apply_toLevelGroupHom (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (hnm : n ≤ m) (x : Multiplicative ℤ_[p]) :
    transitionGroupHom p hnm (toLevelGroupHom p m x) = toLevelGroupHom p n x :=
  DFunLike.congr_fun (transitionGroupHom_comp_toLevelGroupHom p hnm) x

@[simp] theorem transitionGroupHom_refl (p n : ℕ) :
    transitionGroupHom p (le_refl n) = MonoidHom.id (levelGroup p n) :=
  MonoidHom.ext fun x ↦ by
    rw [← ofAdd_toAdd x, MonoidHom.id_apply, transitionGroupHom_ofAdd, ZMod.castHom_self,
      RingHom.id_apply]

/-- Transitivity of `transitionGroupHom` across $n \le m \le l$. -/
theorem transitionGroupHom_trans (p : ℕ) {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l) :
    (transitionGroupHom p hnm).comp (transitionGroupHom p hml) =
      transitionGroupHom p (hnm.trans hml) :=
  MonoidHom.ext fun x ↦ by
    rw [← ofAdd_toAdd x]
    simp only [MonoidHom.comp_apply, transitionGroupHom_ofAdd]
    rw [← RingHom.comp_apply, ZMod.castHom_comp]

/-- Surjectivity of $\Gamma_m \to \Gamma_n$ for $n \le m$. -/
theorem surjective_transitionGroupHom (p : ℕ) [Fact p.Prime] {n m : ℕ} (hnm : n ≤ m) :
    Function.Surjective (transitionGroupHom p hnm) := fun y ↦ by
  obtain ⟨x, rfl⟩ := surjective_toLevelGroupHom p n y
  exact ⟨toLevelGroupHom p m x, transitionGroupHom_apply_toLevelGroupHom p hnm x⟩

/-- Cardinality of the kernel of $\Gamma_m \to \Gamma_n$ equals $p^{m - n}$ for $n \le m$. -/
theorem card_ker_transitionGroupHom (p : ℕ) [hp : Fact p.Prime] {n m : ℕ} (hnm : n ≤ m) :
    Nat.card (transitionGroupHom p hnm).ker = p ^ (m - n) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have hmul := Subgroup.card_mul_index (transitionGroupHom p hnm).ker
  have hind : (transitionGroupHom p hnm).ker.index = p ^ n := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
        (surjective_transitionGroupHom p hnm)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardm : Nat.card (levelGroup p m) = p ^ m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hind, hcardm] at hmul
  have hpow : p ^ m = p ^ (m - n) * p ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos n) (hmul.trans hpow)

/-- Data specifying a branched $\mathbb{Z}_p$-voltage tower over a base Serre graph `X`: a family
`𝒢` of closed subgroups of `Multiplicative ℤ_[p]` indexed by `X.V` and an inversion-antisymmetric
additive $\mathbb{Z}_p$-voltage assignment `α : X.E → ℤ_[p]`. -/
@[ext] structure ZpVoltageTower (p : ℕ) [Fact p.Prime] (X : SerreGraph) where
  /-- Closed vertex-inertia subgroups $G_v \le \mathbb{Z}_p$ indexed by $v \in V_X$. -/
  𝒢 : X.V → ClosedSubgroup (Multiplicative ℤ_[p])
  /-- Additive $\mathbb{Z}_p$-voltage assignment on directed edges of `X`. -/
  α : X.E → ℤ_[p]
  /-- Voltage reversal law $\alpha(\bar{s}) = -\alpha(s)$ for all $s \in \mathbf{E}_X$. -/
  α_rev : ∀ s : X.E, α (X.rev s) = -α s

namespace ZpVoltageTower

section Basic
variable {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)

/-- Level-$n$ vertex subgroup $\Gamma_{n, v} = \pi_n(G_v) \le \Gamma_n$. -/
def levelSubgroup (n : ℕ) (v : X.V) : Subgroup (levelGroup p n) :=
  (T.𝒢 v).toSubgroup.map (toLevelGroupHom p n)

theorem levelSubgroup_def (n : ℕ) (v : X.V) :
    T.levelSubgroup n v = (T.𝒢 v).toSubgroup.map (toLevelGroupHom p n) := by
  unfold levelSubgroup; rfl

/-- Level-$n$ multiplicative voltage $\alpha_n = \pi_n \circ \alpha : \mathbf{E}_X \to \Gamma_n$. -/
def levelVoltage (n : ℕ) (s : X.E) : levelGroup p n :=
  Multiplicative.ofAdd (PadicInt.toZModPow n (T.α s))

theorem levelVoltage_def (n : ℕ) (s : X.E) :
    T.levelVoltage n s = Multiplicative.ofAdd (PadicInt.toZModPow n (T.α s)) := by
  unfold levelVoltage; rfl

/-- The reduced voltage $\alpha_n$ is a multiplicative voltage assignment on `X`. -/
theorem isVoltageAssignment_levelVoltage (n : ℕ) :
    IsVoltageAssignment X (T.levelVoltage n) := by
  rw [isVoltageAssignment_iff]
  intro s
  rw [levelVoltage_def, levelVoltage_def, T.α_rev s, map_neg, ofAdd_neg]

/-- The $n$-th finite graph layer $X_n = X(\Gamma_n, \mathcal{G}_n, \alpha_n)$ of a branched
$\mathbb{Z}_p$-voltage tower. -/
@[expose] def levelGraph (n : ℕ) : SerreGraph :=
  voltageGraph X (T.levelSubgroup n) (T.levelVoltage n) (T.isVoltageAssignment_levelVoltage n)

theorem levelGraph_def (n : ℕ) :
    T.levelGraph n =
      voltageGraph X (T.levelSubgroup n) (T.levelVoltage n)
        (T.isVoltageAssignment_levelVoltage n) := rfl

/-- Left $\Gamma_n$-action on vertices of `T.levelGraph n`. -/
scoped instance instMulActionLevelGraphV (n : ℕ) :
    MulAction (levelGroup p n) (T.levelGraph n).V :=
  instMulActionVoltageVertex

/-- Left $\Gamma_n$-action on directed edges of `T.levelGraph n`. -/
scoped instance instMulActionLevelGraphE (n : ℕ) :
    MulAction (levelGroup p n) (T.levelGraph n).E :=
  instMulActionVoltageDart

/-- Compatible $\Gamma_n$-action on `T.levelGraph n`. -/
scoped instance instIsSerreGraphActionLevelGraph (n : ℕ) :
    IsSerreGraphAction (levelGroup p n) (T.levelGraph n) :=
  instIsSerreGraphActionVoltage X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)

/-- The $\Gamma_n$-action on `T.levelGraph n` is without inversion. -/
scoped instance instActsWithoutInversionLevelGraph (n : ℕ) :
    ActsWithoutInversion (levelGroup p n) (T.levelGraph n) :=
  instActsWithoutInversionVoltage X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)

/-- The $\Gamma_n$-action on `T.levelGraph n` is free on directed edges. -/
scoped instance instActsFreelyOnDartsLevelGraph (n : ℕ) :
    ActsFreelyOnDarts (levelGroup p n) (T.levelGraph n) :=
  instActsFreelyOnDartsVoltage X (T.levelSubgroup n) (T.levelVoltage n)
    (T.isVoltageAssignment_levelVoltage n)

/-- Finiteness of `(T.levelGraph n).V` when `X.V` is finite. -/
scoped instance instFiniteLevelGraphV [Finite X.V] (n : ℕ) : Finite (T.levelGraph n).V := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : Finite (levelGroup p n) := Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd
  exact instFiniteVoltageVertex

/-- Finiteness of `(T.levelGraph n).E` when `X.E` is finite. -/
scoped instance instFiniteLevelGraphE [Finite X.E] (n : ℕ) : Finite (T.levelGraph n).E := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : Finite (levelGroup p n) := Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd
  exact instFiniteVoltageDart

/-- `Fintype` instance on `(T.levelGraph n).V` when `X.V` has `Fintype`. -/
scoped instance instFintypeLevelGraphV [Fintype X.V] (n : ℕ) : Fintype (T.levelGraph n).V := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : Fintype (levelGroup p n) := Fintype.ofEquiv (ZMod (p ^ n)) Multiplicative.ofAdd
  exact instFintypeVoltageVertex

/-- `Fintype` instance on `(T.levelGraph n).E` when `X.E` has `Fintype`. -/
scoped instance instFintypeLevelGraphE [Fintype X.E] (n : ℕ) : Fintype (T.levelGraph n).E := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : Fintype (levelGroup p n) := Fintype.ofEquiv (ZMod (p ^ n)) Multiplicative.ofAdd
  exact instFintypeVoltageDart

/-- Natural branched cover $X_n \to X$ from the $n$-th tower layer to the base graph `X`. -/
def levelBaseCover (n : ℕ) : BranchedCover (T.levelGraph n) X :=
  @voltageBranchedCover (levelGroup p n) _
    (let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
     Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd)
    X (T.levelSubgroup n) (T.levelVoltage n) (T.isVoltageAssignment_levelVoltage n)

@[simp] theorem levelBaseCover_mapV (n : ℕ) (w : (T.levelGraph n).V) :
    (T.levelBaseCover n).mapV w = w.base := by
  let fn : Finite (levelGroup p n) :=
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd
  unfold levelBaseCover
  exact @voltageBranchedCover_mapV (levelGroup p n) _ fn X (T.levelSubgroup n)
    (T.levelVoltage n) (T.isVoltageAssignment_levelVoltage n) w

@[simp] theorem levelBaseCover_ramIdx (n : ℕ) (w : (T.levelGraph n).V) :
    (T.levelBaseCover n).ramIdx w = Nat.card (T.levelSubgroup n w.base) := by
  let fn : Finite (levelGroup p n) :=
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    Finite.of_equiv (ZMod (p ^ n)) Multiplicative.ofAdd
  unfold levelBaseCover
  exact @voltageBranchedCover_ramIdx (levelGroup p n) _ fn X (T.levelSubgroup n)
    (T.levelVoltage n) (T.isVoltageAssignment_levelVoltage n) w

/-- Canonical graph isomorphism $X_0 \simeq X$ at the bottom of the $\mathbb{Z}_p$-tower. -/
def levelZeroIso : (T.levelGraph 0).Iso X where
  equivV :=
    { toFun := fun w ↦ w.base
      invFun := fun v ↦ ⟨v, 1⟩
      left_inv := fun ⟨v, c⟩ ↦ by
        have : Subsingleton (ZMod (p ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
        have : Subsingleton (levelGroup p 0) := Multiplicative.ofAdd.subsingleton
        induction c using Quotient.inductionOn' with
        | h σ =>
          exact congrArg (VoltageVertex.mk v)
            (congrArg QuotientGroup.mk (Subsingleton.elim 1 σ))
      right_inv := fun _ ↦ rfl }
  equivE :=
    { toFun := fun e ↦ e.edge
      invFun := fun s ↦ ⟨s, 1⟩
      left_inv := fun ⟨s, σ⟩ ↦ by
        have : Subsingleton (ZMod (p ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
        have : Subsingleton (levelGroup p 0) := Multiplicative.ofAdd.subsingleton
        exact VoltageDart.ext rfl (Subsingleton.elim 1 σ)
      right_inv := fun _ ↦ rfl }
  map_src _ := rfl
  map_rev _ := rfl

/-- Set $V^{\mathrm{unr}} = \{v \in V_X : G_v = \bot\}$ of unramified vertices of `T`. -/
def unramifiedVertices : Set X.V := {v : X.V | T.𝒢 v = ⊥}

@[simp] theorem mem_unramifiedVertices (v : X.V) :
    v ∈ T.unramifiedVertices ↔ T.𝒢 v = ⊥ := by
  unfold unramifiedVertices; rfl

/-- Set $V^{\mathrm{ram}} = \{v \in V_X : G_v \neq \bot\}$ of ramified vertices of `T`. -/
def ramifiedVertices : Set X.V := {v : X.V | T.𝒢 v ≠ ⊥}

@[simp] theorem mem_ramifiedVertices (v : X.V) :
    v ∈ T.ramifiedVertices ↔ T.𝒢 v ≠ ⊥ := by
  unfold ramifiedVertices; rfl

/-- Finset $V^{\mathrm{unr}}$ of unramified vertices when $V_X$ is finite. -/
def unramifiedFinset [Fintype X.V] : Finset X.V := by
  classical
  exact Finset.univ.filter fun v ↦ T.𝒢 v = ⊥

@[simp] theorem mem_unramifiedFinset [Fintype X.V] (v : X.V) :
    v ∈ T.unramifiedFinset ↔ T.𝒢 v = ⊥ := by
  unfold unramifiedFinset
  classical
  simp

/-- Finset $V^{\mathrm{ram}}$ of ramified vertices when $V_X$ is finite. -/
def ramifiedFinset [Fintype X.V] : Finset X.V := by
  classical
  exact Finset.univ.filter fun v ↦ T.𝒢 v ≠ ⊥

@[simp] theorem mem_ramifiedFinset [Fintype X.V] (v : X.V) :
    v ∈ T.ramifiedFinset ↔ T.𝒢 v ≠ ⊥ := by
  unfold ramifiedFinset
  classical
  simp

/-- Subtype carrier of unramified vertices $V^{\mathrm{unr}}$. -/
abbrev UnrV [Fintype X.V] : Type _ := ↥T.unramifiedFinset

/-- Subtype carrier of ramified vertices $V^{\mathrm{ram}}$. -/
abbrev RamV [Fintype X.V] : Type _ := ↥T.ramifiedFinset

/-- Disjointness of `unramifiedFinset` and `ramifiedFinset`. -/
theorem disjoint_unramifiedFinset_ramifiedFinset [Fintype X.V] :
    Disjoint T.unramifiedFinset T.ramifiedFinset := by
  classical
  exact Finset.disjoint_left.mpr fun v h1 h2 ↦
    (T.mem_ramifiedFinset v).mp h2 ((T.mem_unramifiedFinset v).mp h1)

/-- Partition $V_X = V^{\mathrm{unr}} \cup V^{\mathrm{ram}}$ as finsets. -/
theorem unramifiedFinset_union_ramifiedFinset [Fintype X.V] [DecidableEq X.V] :
    T.unramifiedFinset ∪ T.ramifiedFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_unramifiedFinset, mem_ramifiedFinset, Finset.mem_univ, iff_true]
  exact em (T.𝒢 v = ⊥)

/-- Equivalence `(UnrV ⊕ RamV) ≃ X.V` partitioning vertices into unramified and ramified loci. -/
def unrSumRamEquiv [Fintype X.V] : T.UnrV ⊕ T.RamV ≃ X.V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := by
    classical
    exact if hv : v ∈ T.unramifiedFinset then Sum.inl ⟨v, hv⟩
      else Sum.inr ⟨v, (T.mem_ramifiedFinset v).mpr ((T.mem_unramifiedFinset v).not.mp hv)⟩
  left_inv := by
    rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · simp [hv]
    · have hnot : v ∉ T.unramifiedFinset :=
        (T.mem_unramifiedFinset v).not.mpr ((T.mem_ramifiedFinset v).mp hv)
      simp [hnot]
  right_inv v := by
    by_cases hv : v ∈ T.unramifiedFinset <;> simp [hv]

@[simp] theorem unrSumRamEquiv_inl [Fintype X.V] (u : T.UnrV) :
    T.unrSumRamEquiv (Sum.inl u) = u.1 := by
  unfold unrSumRamEquiv; rfl

@[simp] theorem unrSumRamEquiv_inr [Fintype X.V] (v : T.RamV) :
    T.unrSumRamEquiv (Sum.inr v) = v.1 := by
  unfold unrSumRamEquiv; rfl

/-- Unique ramification exponent $k_v \in \mathbb{N}$ of a ramified vertex $v \in V^{\mathrm{ram}}$
characterized by $G_v = p^{k_v} \mathbb{Z}_p$. -/
def ramExp (v : X.V) (hv : T.𝒢 v ≠ ⊥) : ℕ :=
  ((Iwasawa.closedSubgroup_padicInt_eq_bot_or_existsUnique p (T.𝒢 v)).resolve_left hv).choose

/-- For any ramified vertex $v$, $G_v = p^{k_v} \mathbb{Z}_p$ (`Iwasawa.padicIntClosedLevel`). -/
theorem 𝒢_eq_padicIntClosedLevel (v : X.V) (hv : T.𝒢 v ≠ ⊥) :
    T.𝒢 v = Iwasawa.padicIntClosedLevel p (T.ramExp v hv) :=
  ((Iwasawa.closedSubgroup_padicInt_eq_bot_or_existsUnique p (T.𝒢 v)).resolve_left
    hv).choose_spec.1

/-- Uniqueness of the ramification exponent $k_v$ satisfying $G_v = p^k \mathbb{Z}_p$. -/
theorem eq_ramExp_of_𝒢_eq (v : X.V) (hv : T.𝒢 v ≠ ⊥) {k : ℕ}
    (hk : T.𝒢 v = Iwasawa.padicIntClosedLevel p k) : k = T.ramExp v hv :=
  ((Iwasawa.closedSubgroup_padicInt_eq_bot_or_existsUnique p (T.𝒢 v)).resolve_left
    hv).choose_spec.2 k hk

/-- Maximum ramification exponent $n_1 = \max_{v \in V^{\mathrm{ram}}} k_v$ (`0` if
$V^{\mathrm{ram}} = \varnothing$). -/
def maxRamExp [Fintype X.V] : ℕ :=
  T.ramifiedFinset.attach.sup fun v ↦ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2)

theorem maxRamExp_def [Fintype X.V] :
    T.maxRamExp =
      T.ramifiedFinset.attach.sup fun v ↦ T.ramExp v.1 ((T.mem_ramifiedFinset v.1).mp v.2) := by
  unfold maxRamExp; rfl

/-- Every ramified vertex $v \in V^{\mathrm{ram}}$ satisfies $k_v \le n_1$. -/
theorem ramExp_le_maxRamExp [Fintype X.V] (v : X.V) (hv : T.𝒢 v ≠ ⊥) :
    T.ramExp v hv ≤ T.maxRamExp := by
  rw [maxRamExp_def]
  let v' : ↥T.ramifiedFinset := ⟨v, (T.mem_ramifiedFinset v).mpr hv⟩
  exact Finset.le_sup (f := fun w : ↥T.ramifiedFinset ↦
    T.ramExp w.1 ((T.mem_ramifiedFinset w.1).mp w.2)) (Finset.mem_attach _ v')

/-- At an unramified vertex $v \in V^{\mathrm{unr}}$, $\Gamma_{n, v} = \bot$ at every level $n$. -/
@[simp] theorem levelSubgroup_eq_bot_of_eq_bot (n : ℕ) {v : X.V} (hv : T.𝒢 v = ⊥) :
    T.levelSubgroup n v = ⊥ := by
  rw [levelSubgroup_def, hv, ClosedSubgroup.toSubgroup_bot, Subgroup.map_bot]

/-- At an unramified vertex $v \in V^{\mathrm{unr}}$, $|\Gamma_{n, v}| = 1$. -/
theorem card_levelSubgroup_of_eq_bot (n : ℕ) {v : X.V} (hv : T.𝒢 v = ⊥) :
    Nat.card (T.levelSubgroup n v) = 1 := by
  rw [T.levelSubgroup_eq_bot_of_eq_bot n hv, Subgroup.card_bot]

/-- Above an unramified vertex $v \in V^{\mathrm{unr}}$, there are $p^n$ vertices in $X_n$. -/
theorem card_quotient_levelSubgroup_of_eq_bot (n : ℕ) {v : X.V} (hv : T.𝒢 v = ⊥) :
    Nat.card (levelGroup p n ⧸ T.levelSubgroup n v) = p ^ n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rw [← Subgroup.index_eq_card, T.levelSubgroup_eq_bot_of_eq_bot n hv, Subgroup.index_bot,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Characterization of $\Gamma_{n, v}$ at a ramified vertex $v$: an element $x \in \Gamma_n$ lies
in $\Gamma_{n, v}$ iff $p^{k_v} \mid x$ in $\mathbb{Z} / p^n \mathbb{Z}$. -/
theorem mem_levelSubgroup_iff_of_ne_bot (n : ℕ) {v : X.V} (hv : T.𝒢 v ≠ ⊥)
    (x : levelGroup p n) :
    x ∈ T.levelSubgroup n v ↔ (p : ZMod (p ^ n)) ^ T.ramExp v hv ∣ x.toAdd := by
  rw [levelSubgroup_def, T.𝒢_eq_padicIntClosedLevel v hv, Iwasawa.padicIntClosedLevel_toSubgroup,
    Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ TauCeti.padicIntLevel p (T.ramExp v hv) := hy
    obtain ⟨b, hb⟩ := (TauCeti.mem_padicIntLevel_iff p (T.ramExp v hv)).mp hy'
    refine ⟨PadicInt.toZModPow n b, ?_⟩
    rw [← ofAdd_toAdd y, toLevelGroupHom_ofAdd, toAdd_ofAdd, hb, map_mul, map_pow, map_natCast]
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) z
    refine ⟨Multiplicative.ofAdd ((p : ℤ_[p]) ^ T.ramExp v hv * b), ?_, ?_⟩
    · change Multiplicative.ofAdd ((p : ℤ_[p]) ^ T.ramExp v hv * b) ∈
        TauCeti.padicIntLevel p (T.ramExp v hv)
      exact (TauCeti.mem_padicIntLevel_iff p (T.ramExp v hv)).mpr ⟨b, rfl⟩
    · apply Multiplicative.toAdd.injective
      rw [toLevelGroupHom_ofAdd, toAdd_ofAdd, map_mul, map_pow, map_natCast, hb, ← hz]

/-- When $v \in V^{\mathrm{ram}}$ and $n \ge k_v$, $\Gamma_{n, v}$ equals the kernel of
`transitionGroupHom p` from level $n$ to level $k_v$. -/
theorem levelSubgroup_eq_ker_transitionGroupHom {n : ℕ} {v : X.V} (hv : T.𝒢 v ≠ ⊥)
    (hn : T.ramExp v hv ≤ n) :
    T.levelSubgroup n v = (transitionGroupHom p hn).ker := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : NeZero (p ^ T.ramExp v hv) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  ext x
  rw [T.mem_levelSubgroup_iff_of_ne_bot n hv x, MonoidHom.mem_ker]
  set y : ZMod (p ^ n) := x.toAdd
  have hx : x = Multiplicative.ofAdd y := (ofAdd_toAdd x).symm
  rw [hx, transitionGroupHom_ofAdd, ofAdd_eq_one]
  have hcast : ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ T.ramExp v hv)) y =
      (y.val : ZMod (p ^ T.ramExp v hv)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [hcast, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hval : y.val = (p ^ T.ramExp v hv * c.val) % p ^ n := by
      have h1 : y = ((p ^ T.ramExp v hv * c.val : ℕ) : ZMod (p ^ n)) := by
        push_cast; rw [ZMod.natCast_zmod_val, hc]
      rw [h1, ZMod.val_natCast]
    rw [hval]
    exact (Nat.dvd_mod_iff (pow_dvd_pow p hn)).mpr (dvd_mul_right _ _)
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val y, hq]
    push_cast; rfl

/-- When $v \in V^{\mathrm{ram}}$ and $n \ge k_v$, $|\Gamma_{n, v}| = p^{n - k_v}$. -/
theorem card_levelSubgroup_of_ne_bot {n : ℕ} {v : X.V} (hv : T.𝒢 v ≠ ⊥)
    (hn : T.ramExp v hv ≤ n) :
    Nat.card (T.levelSubgroup n v) = p ^ (n - T.ramExp v hv) := by
  rw [T.levelSubgroup_eq_ker_transitionGroupHom hv hn]
  exact card_ker_transitionGroupHom p hn

/-- When $v \in V^{\mathrm{ram}}$ and $n \ge k_v$, there are $p^{k_v}$ vertices in $X_n$ above
$v$. -/
theorem card_quotient_levelSubgroup_of_ne_bot {n : ℕ} {v : X.V} (hv : T.𝒢 v ≠ ⊥)
    (hn : T.ramExp v hv ≤ n) :
    Nat.card (levelGroup p n ⧸ T.levelSubgroup n v) = p ^ T.ramExp v hv := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rw [← Subgroup.index_eq_card]
  have hmul := Subgroup.card_mul_index (T.levelSubgroup n v)
  rw [T.card_levelSubgroup_of_ne_bot hv hn, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod] at hmul
  have hpow : p ^ n = p ^ (n - T.ramExp v hv) * p ^ T.ramExp v hv := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) (hmul.trans hpow)

/-- Under `transitionGroupHom p hnm`, $\Gamma_{m, v}$ maps onto $\Gamma_{n, v}$. -/
theorem map_transitionGroupHom_levelSubgroup {n m : ℕ} (hnm : n ≤ m) (v : X.V) :
    (T.levelSubgroup m v).map (transitionGroupHom p hnm) = T.levelSubgroup n v := by
  rw [levelSubgroup_def, levelSubgroup_def, Subgroup.map_map,
    transitionGroupHom_comp_toLevelGroupHom]

/-- Subgroup inclusion $\Gamma_{m, v} \le \pi_{m, n}^{-1}(\Gamma_{n, v})$ for $n \le m$. -/
theorem levelSubgroup_le_comap_transition {n m : ℕ} (hnm : n ≤ m) (v : X.V) :
    T.levelSubgroup m v ≤ (T.levelSubgroup n v).comap (transitionGroupHom p hnm) := by
  rw [← Subgroup.map_le_iff_le_comap, T.map_transitionGroupHom_levelSubgroup hnm v]

@[simp] theorem transitionGroupHom_levelVoltage {n m : ℕ} (hnm : n ≤ m) (s : X.E) :
    transitionGroupHom p hnm (T.levelVoltage m s) = T.levelVoltage n s := by
  simp [levelVoltage_def, PadicInt.cast_toZModPow n m hnm]

/-- Natural transition branched cover $f_{m, n} : X_m \to X_n$ for $n \le m$. -/
def levelTransitionCover {n m : ℕ} (hnm : n ≤ m) :
    BranchedCover (T.levelGraph m) (T.levelGraph n) where
  mapV w := ⟨w.base,
    QuotientGroup.map (T.levelSubgroup m w.base) (T.levelSubgroup n w.base)
      (transitionGroupHom p hnm) (T.levelSubgroup_le_comap_transition hnm w.base) w.coset⟩
  mapE e := ⟨e.edge, transitionGroupHom p hnm e.label⟩
  map_src _ := rfl
  map_rev e := by
    rcases e with ⟨s, σ⟩
    refine VoltageDart.ext rfl ?_
    change transitionGroupHom p hnm (σ * T.levelVoltage m s) =
      transitionGroupHom p hnm σ * T.levelVoltage n s
    rw [map_mul, T.transitionGroupHom_levelVoltage hnm s]
  ramIdx w := Nat.card ↥(T.levelSubgroup m w.base ⊓ (transitionGroupHom p hnm).ker)
  ramIdx_pos _ :=
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    have : Finite (levelGroup p m) := Finite.of_equiv (ZMod (p ^ m)) Multiplicative.ofAdd
    Nat.card_pos
  card_dart_fiber w en hsrc := by
    rcases w with ⟨v, cm⟩
    rcases en with ⟨s, σn⟩
    have hsv : X.src s = v := (VoltageVertex.mk.inj hsrc).1
    subst hsv
    induction cm using Quotient.inductionOn' with
    | h σ₀ =>
      have hmk : (QuotientGroup.mk σn : levelGroup p n ⧸ T.levelSubgroup n (X.src s)) =
          QuotientGroup.mk (transitionGroupHom p hnm σ₀) :=
        eq_of_heq (VoltageVertex.mk.inj hsrc).2
      have hmem_n : (transitionGroupHom p hnm σ₀)⁻¹ * σn ∈ T.levelSubgroup n (X.src s) :=
        QuotientGroup.eq.mp hmk.symm
      rw [← T.map_transitionGroupHom_levelSubgroup hnm (X.src s)] at hmem_n
      obtain ⟨g₀, hg₀, hg₀_eq⟩ := Subgroup.mem_map.mp hmem_n
      let σ₁ : levelGroup p m := σ₀ * g₀
      have hπσ₁ : transitionGroupHom p hnm σ₁ = σn := by
        dsimp [σ₁]; rw [map_mul, hg₀_eq, mul_inv_cancel_left]
      have hcos₁ : (QuotientGroup.mk σ₁ : levelGroup p m ⧸ T.levelSubgroup m (X.src s)) =
          QuotientGroup.mk σ₀ :=
        QuotientGroup.eq.mpr (by
          dsimp [σ₁]
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          exact (T.levelSubgroup m (X.src s)).inv_mem hg₀)
      refine Nat.card_congr
        { toFun := fun e ↦ ⟨σ₁⁻¹ * e.1.label, ?_, ?_⟩
          invFun := fun h ↦ ⟨⟨s, σ₁ * h.1⟩, ?_, ?_⟩
          left_inv := fun e ↦ ?_
          right_inv := fun h ↦ Subtype.ext (by dsimp; group) }
      · rcases e with ⟨⟨s', σ⟩, h1, h2⟩
        have hs' : s' = s := (VoltageDart.mk.inj h2).1
        subst hs'
        have hc : (QuotientGroup.mk σ : levelGroup p m ⧸ T.levelSubgroup m (X.src s')) =
            QuotientGroup.mk σ₁ :=
          (eq_of_heq (VoltageVertex.mk.inj h1).2).trans hcos₁.symm
        exact QuotientGroup.eq.mp hc.symm
      · rcases e with ⟨⟨s', σ⟩, _, h2⟩
        have hlbl : transitionGroupHom p hnm σ = σn := (VoltageDart.mk.inj h2).2
        exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hπσ₁, hlbl, inv_mul_cancel])
      · change (⟨X.src s, QuotientGroup.mk (σ₁ * h.1)⟩ : (T.levelGraph m).V) =
          ⟨X.src s, QuotientGroup.mk σ₀⟩
        rw [← hcos₁]
        congr 1
        exact QuotientGroup.eq.mpr (by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Subgroup.inv_mem_iff]
          exact h.2.1)
      · dsimp
        refine VoltageDart.ext rfl ?_
        rw [map_mul, hπσ₁, MonoidHom.mem_ker.mp h.2.2, mul_one]
      · rcases e with ⟨⟨s', σ⟩, _, h2⟩
        have hs' : s' = s := (VoltageDart.mk.inj h2).1
        subst hs'
        exact Subtype.ext (VoltageDart.ext rfl (by dsimp; group))

@[simp] theorem levelTransitionCover_mapV_mk {n m : ℕ} (hnm : n ≤ m) (v : X.V)
    (σ : levelGroup p m) :
    (T.levelTransitionCover hnm).mapV ⟨v, QuotientGroup.mk σ⟩ =
      ⟨v, QuotientGroup.mk (transitionGroupHom p hnm σ)⟩ := by
  unfold levelTransitionCover; rfl

@[simp] theorem levelTransitionCover_mapV_one {n m : ℕ} (hnm : n ≤ m) (v : X.V) :
    (T.levelTransitionCover hnm).mapV ⟨v, 1⟩ = ⟨v, 1⟩ := by
  change (T.levelTransitionCover hnm).mapV ⟨v, QuotientGroup.mk 1⟩ = ⟨v, QuotientGroup.mk 1⟩
  rw [levelTransitionCover_mapV_mk, map_one]

@[simp] theorem levelTransitionCover_mapE {n m : ℕ} (hnm : n ≤ m) (s : X.E)
    (σ : levelGroup p m) :
    (T.levelTransitionCover hnm).mapE ⟨s, σ⟩ = ⟨s, transitionGroupHom p hnm σ⟩ := by
  unfold levelTransitionCover; rfl

theorem levelTransitionCover_ramIdx {n m : ℕ} (hnm : n ≤ m) (w : (T.levelGraph m).V) :
    (T.levelTransitionCover hnm).ramIdx w =
      Nat.card ↥(T.levelSubgroup m w.base ⊓ (transitionGroupHom p hnm).ker) := by
  unfold levelTransitionCover; rfl

/-- Equivariance of `levelTransitionCover` on vertices with respect to `transitionGroupHom`. -/
theorem levelTransitionCover_mapV_smul {n m : ℕ} (hnm : n ≤ m) (σ : levelGroup p m)
    (w : (T.levelGraph m).V) :
    (T.levelTransitionCover hnm).mapV (σ • w) =
      transitionGroupHom p hnm σ • (T.levelTransitionCover hnm).mapV w := by
  rcases w with ⟨v, c⟩
  induction c using Quotient.inductionOn' with
  | h τ =>
    change (T.levelTransitionCover hnm).mapV ⟨v, QuotientGroup.mk (σ * τ)⟩ = _
    rw [levelTransitionCover_mapV_mk, map_mul]
    rfl

/-- Reflexivity of `levelTransitionCover` on vertices: $f_{n, n} = \mathrm{id}$. -/
@[simp] theorem levelTransitionCover_refl_mapV (n : ℕ) (w : (T.levelGraph n).V) :
    (T.levelTransitionCover (le_refl n)).mapV w = w := by
  rcases w with ⟨v, c⟩
  induction c using Quotient.inductionOn' with
  | h σ =>
    change (T.levelTransitionCover (le_refl n)).mapV ⟨v, QuotientGroup.mk σ⟩ =
      ⟨v, QuotientGroup.mk σ⟩
    rw [levelTransitionCover_mapV_mk, transitionGroupHom_refl, MonoidHom.id_apply]

/-- Transitivity of `levelTransitionCover` on vertices: $f_{n, m} \circ f_{m, l} = f_{n, l}$. -/
theorem levelTransitionCover_trans_mapV {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (w : (T.levelGraph l).V) :
    (T.levelTransitionCover hnm).mapV ((T.levelTransitionCover hml).mapV w) =
      (T.levelTransitionCover (hnm.trans hml)).mapV w := by
  rcases w with ⟨v, c⟩
  induction c using Quotient.inductionOn' with
  | h σ =>
    change (T.levelTransitionCover hnm).mapV
        ((T.levelTransitionCover hml).mapV ⟨v, QuotientGroup.mk σ⟩) =
      (T.levelTransitionCover (hnm.trans hml)).mapV ⟨v, QuotientGroup.mk σ⟩
    rw [levelTransitionCover_mapV_mk, levelTransitionCover_mapV_mk, levelTransitionCover_mapV_mk,
      ← MonoidHom.comp_apply, transitionGroupHom_trans]

/-- Transitivity of `levelTransitionCover` on darts. -/
theorem levelTransitionCover_trans_mapE {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l)
    (e : (T.levelGraph l).E) :
    (T.levelTransitionCover hnm).mapE ((T.levelTransitionCover hml).mapE e) =
      (T.levelTransitionCover (hnm.trans hml)).mapE e := by
  rcases e with ⟨s, σ⟩
  rw [levelTransitionCover_mapE, levelTransitionCover_mapE, levelTransitionCover_mapE,
    ← MonoidHom.comp_apply, transitionGroupHom_trans]

/-- Above an unramified vertex $v \in V^{\mathrm{unr}}$, `levelTransitionCover` has ramification
index $1$ for all $n \le m$. -/
theorem levelTransitionCover_ramIdx_of_eq_bot {n m : ℕ} (hnm : n ≤ m) (w : (T.levelGraph m).V)
    (hw : T.𝒢 w.base = ⊥) :
    (T.levelTransitionCover hnm).ramIdx w = 1 := by
  rw [levelTransitionCover_ramIdx, T.levelSubgroup_eq_bot_of_eq_bot m hw, bot_inf_eq,
    Subgroup.card_bot]

/-- Above a ramified vertex $v \in V^{\mathrm{ram}}$ with $k_v \le n \le m$,
`levelTransitionCover` has ramification index $p^{m - n}$. -/
theorem levelTransitionCover_ramIdx_of_ne_bot {n m : ℕ} (hnm : n ≤ m) (w : (T.levelGraph m).V)
    (hw : T.𝒢 w.base ≠ ⊥) (hn : T.ramExp w.base hw ≤ n) :
    (T.levelTransitionCover hnm).ramIdx w = p ^ (m - n) := by
  have hkm : T.ramExp w.base hw ≤ m := hn.trans hnm
  have hle : (transitionGroupHom p hnm).ker ≤ T.levelSubgroup m w.base := by
    rw [T.levelSubgroup_eq_ker_transitionGroupHom hw hkm]
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [← transitionGroupHom_trans p hn hnm, MonoidHom.comp_apply, hx, map_one]
  rw [levelTransitionCover_ramIdx, inf_of_le_right hle, card_ker_transitionGroupHom p hnm]

/-- Stabilization of vertex fibers above a ramified vertex $v$ for $n \ge k_v$: the vertex
projection of $f_{n, k_v}$ restricts to a bijection onto $\Gamma_{k_v}$ above $v$. -/
theorem bijective_quotientMap_of_ne_bot {n : ℕ} {v : X.V} (hv : T.𝒢 v ≠ ⊥)
    (hn : T.ramExp v hv ≤ n) :
    Function.Bijective
      (QuotientGroup.map (T.levelSubgroup n v) (T.levelSubgroup (T.ramExp v hv) v)
        (transitionGroupHom p hn) (T.levelSubgroup_le_comap_transition hn v)) := by
  refine ⟨?_, QuotientGroup.map_surjective_of_surjective _ _ _
    ((QuotientGroup.mk'_surjective _).comp (surjective_transitionGroupHom p hn)) _⟩
  intro c₁ c₂ h12
  induction c₁ using Quotient.inductionOn' with
  | h σ₁ =>
    induction c₂ using Quotient.inductionOn' with
    | h σ₂ =>
      change QuotientGroup.mk (transitionGroupHom p hn σ₁) =
        QuotientGroup.mk (transitionGroupHom p hn σ₂) at h12
      have hmem := QuotientGroup.eq.mp h12
      have hbot : T.levelSubgroup (T.ramExp v hv) v = ⊥ := by
        rw [T.levelSubgroup_eq_ker_transitionGroupHom hv le_rfl, transitionGroupHom_refl]
        exact MonoidHom.ker_id
      rw [hbot, Subgroup.mem_bot, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
        ← T.levelSubgroup_eq_ker_transitionGroupHom hv hn] at hmem
      exact QuotientGroup.eq.mpr hmem

end Basic
end ZpVoltageTower
open scoped ZpVoltageTower

/-! ### §2. The Binomial Unit Homomorphism and Unramified Power Series $g(X)$ -/

section BinomialAndUnramifiedSeries

/-- Multiplicative unit $(1 + X)^a \in \mathbb{Z}_p\llbracket X \rrbracket^\times$ attached to
$a \in \mathbb{Z}_p$. -/
def binomialUnit (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) : (ℤ_[p]⟦X⟧)ˣ where
  val := PowerSeries.binomialSeries ℤ_[p] a
  inv := PowerSeries.binomialSeries ℤ_[p] (-a)
  val_inv := by
    rw [← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero]
  inv_val := by
    rw [← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]

/-- The group homomorphism $\rho : \mathbb{Z}_p \to \mathbb{Z}_p\llbracket X \rrbracket^\times$
sending $a \mapsto (1 + X)^a = \sum_{i \ge 0} \binom{a}{i} X^i$. -/
def binomialUnitHom (p : ℕ) [Fact p.Prime] :
    Multiplicative ℤ_[p] →* (ℤ_[p]⟦X⟧)ˣ where
  toFun x := binomialUnit p x.toAdd
  map_one' := Units.ext (by simp [binomialUnit])
  map_mul' x y := Units.ext (by simp [binomialUnit, toAdd_mul, PowerSeries.binomialSeries_add])

@[simp] theorem coe_binomialUnitHom_ofAdd (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    ((binomialUnitHom p (Multiplicative.ofAdd a) : (ℤ_[p]⟦X⟧)ˣ) : ℤ_[p]⟦X⟧) =
      PowerSeries.binomialSeries ℤ_[p] a := by
  unfold binomialUnitHom binomialUnit; rfl

private lemma binomialSeries_mul_eq_subst (p : ℕ) [Fact p.Prime] (c b : ℤ_[p]) :
    PowerSeries.binomialSeries ℤ_[p] (c * b) =
      (PowerSeries.binomialSeries ℤ_[p] b).subst (PowerSeries.binomialSeries ℤ_[p] c - 1) := by
  open scoped PowerSeries.WithPiTopology in
  have h1 : Continuous fun u : ℤ_[p] ↦ PowerSeries.binomialSeries ℤ_[p] (c * u) :=
    PadicInt.continuous_binomialSeries.comp (continuous_const.mul continuous_id)
  open scoped PowerSeries.WithPiTopology in
  have h2 : Continuous fun u : ℤ_[p] ↦
      (PowerSeries.binomialSeries ℤ_[p] u).subst (PowerSeries.binomialSeries ℤ_[p] c - 1) :=
    PadicInt.continuous_binomialSeries.powerSeries_subst_binomialSeries_sub_one continuous_const
  have hnat : ∀ m : ℕ, PowerSeries.binomialSeries ℤ_[p] (c * (m : ℤ_[p])) =
      (PowerSeries.binomialSeries ℤ_[p] (m : ℤ_[p])).subst
        (PowerSeries.binomialSeries ℤ_[p] c - 1) := fun m ↦ by
    have hpow : PowerSeries.binomialSeries ℤ_[p] (c * (m : ℤ_[p])) =
        (PowerSeries.binomialSeries ℤ_[p] c) ^ m := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one, PowerSeries.binomialSeries_add, ih, pow_succ]
    have hsub : PowerSeries.HasSubst (PowerSeries.binomialSeries ℤ_[p] c - 1) :=
      TauCeti.hasSubst_binomialSeries_sub_one c
    rw [hpow, PowerSeries.binomialSeries_nat, ← PowerSeries.coe_substAlgHom hsub, map_pow,
      map_add, map_one, PowerSeries.substAlgHom_X, add_sub_cancel]
  open scoped PowerSeries.WithPiTopology in
  exact congrFun (PadicInt.denseRange_natCast.equalizer h1 h2 (funext hnat)) b

/-- Divisibility $((1 + X)^{p^n} - 1) \mid ((1 + X)^{p^n b} - 1)$ in
$\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem one_add_X_pow_sub_one_dvd_binomialSeries_mul (p : ℕ) [Fact p.Prime] (n : ℕ) (b : ℤ_[p]) :
    ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ n) - 1) ∣
      (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) ^ n * b) - 1) := by
  have hc : ((p : ℤ_[p]) ^ n) = ((p ^ n : ℕ) : ℤ_[p]) := (Nat.cast_pow p n).symm
  rw [hc, binomialSeries_mul_eq_subst p (p ^ n : ℕ) b, PowerSeries.binomialSeries_nat]
  set F := PowerSeries.binomialSeries ℤ_[p] b
  have hX : PowerSeries.X ∣ (F - 1) := by
    rw [PowerSeries.X_dvd_iff]; simp [F]
  obtain ⟨G, hG⟩ := hX
  have hsub : PowerSeries.HasSubst ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ n) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have heq : F.subst ((1 + PowerSeries.X : ℤ_[p]⟦X⟧) ^ (p ^ n) - 1) - 1 =
      (PowerSeries.substAlgHom hsub) (F - 1) := by
    rw [map_sub, map_one, PowerSeries.coe_substAlgHom]
  rw [heq, hG, map_mul, PowerSeries.substAlgHom_X]
  exact dvd_mul_right _ _

/-- Evaluating $(1 + X)^a \in \mathbb{Z}_p\llbracket X \rrbracket$ at $\zeta - 1$ for any
$p^n$-th root of unity $\zeta \in \mathbb{C}_p$ yields $\zeta^{a \bmod p^n}$. -/
theorem evalAtRootSubOne_binomialSeries (p : ℕ) [Fact p.Prime] {n : ℕ} {ζ : ℂ_[p]}
    (hζ : ζ ^ p ^ n = 1) (a : ℤ_[p]) :
    evalAtRootSubOne p (PowerSeries.binomialSeries ℤ_[p] a) ζ =
      ζ ^ (PadicInt.toZModPow n a).val := by
  set m : ℕ := (PadicInt.toZModPow n a).val
  have hker : a - (m : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨b, hb⟩ := hker
  have ha : a = (m : ℤ_[p]) + (p : ℤ_[p]) ^ n * b := by linear_combination hb
  obtain ⟨Q, hQ⟩ := one_add_X_pow_sub_one_dvd_binomialSeries_mul p n b
  let φ := evalPadicSeriesHom p (⟨ζ, mem_padicComplexInt_of_pow_eq_one p ⟨n, hζ⟩⟩ - 1)
    (isTopologicallyNilpotent_sub_one_of_pow p (n := n) (Subtype.ext (by simpa using hζ)))
  have hφX : φ (1 + PowerSeries.X) = ζ := by
    rw [map_add, map_one, ← evalAtRootSubOne_eq_evalPadicSeriesHom p hζ,
      evalAtRootSubOne_X p hζ, add_sub_cancel]
  have hφ1 : φ (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) ^ n * b)) = 1 := by
    have hsub0 : φ (PowerSeries.binomialSeries ℤ_[p] ((p : ℤ_[p]) ^ n * b) - 1) = 0 := by
      rw [hQ, map_mul, map_sub, map_pow, hφX, hζ, map_one, sub_self, zero_mul]
    exact sub_eq_zero.mp (by rwa [map_sub, map_one] at hsub0)
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, ha, PowerSeries.binomialSeries_add, map_mul,
    PowerSeries.binomialSeries_nat, map_pow, hφX, hφ1, mul_one]

namespace ZpVoltageTower

variable {p : ℕ} [hp : Fact p.Prime] {X : SerreGraph} (T : ZpVoltageTower p X)

/-- Diagonal degree matrix $\widetilde{\mathbf{D}}$ on the unramified vertices $V^{\mathrm{unr}}$
with entries $\mathrm{val}_X(u)$ in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
def unramifiedDegMatrix [Fintype X.V] [DecidableEq X.V] :
    Matrix T.UnrV T.UnrV ℤ_[p]⟦X⟧ :=
  Matrix.diagonal fun u ↦ (valency X u.1 : ℤ_[p]⟦X⟧)

theorem unramifiedDegMatrix_def [Fintype X.V] [DecidableEq X.V] :
    T.unramifiedDegMatrix = Matrix.diagonal fun u ↦ (valency X u.1 : ℤ_[p]⟦X⟧) := by
  unfold unramifiedDegMatrix; rfl

/-- Twisted adjacency matrix $\widetilde{\mathbf{A}}_\rho$ on $V^{\mathrm{unr}}$ with $(u, u')$
entry $\sum_{o(s) = u',\, t(s) = u} (1 + X)^{\alpha(s)}$. -/
def unramifiedRhoAdjMatrix [Fintype X.V] [Fintype X.E] [DecidableEq X.V] :
    Matrix T.UnrV T.UnrV ℤ_[p]⟦X⟧ :=
  Matrix.of fun u u' ↦
    ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = u.1),
      PowerSeries.binomialSeries ℤ_[p] (T.α s)

theorem unramifiedRhoAdjMatrix_def [Fintype X.V] [Fintype X.E] [DecidableEq X.V] :
    T.unramifiedRhoAdjMatrix = Matrix.of fun u u' ↦
      ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = u.1),
        PowerSeries.binomialSeries ℤ_[p] (T.α s) := by
  unfold unramifiedRhoAdjMatrix; rfl

@[simp] theorem unramifiedRhoAdjMatrix_apply [Fintype X.V] [Fintype X.E] [DecidableEq X.V]
    (u u' : T.UnrV) :
    T.unramifiedRhoAdjMatrix u u' =
      ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = u.1),
        PowerSeries.binomialSeries ℤ_[p] (T.α s) := by
  unfold unramifiedRhoAdjMatrix; rfl

/-- The unramified power series $g(X) = \det(\widetilde{\mathbf{D}} - \widetilde{\mathbf{A}}_\rho)
\in \mathbb{Z}_p\llbracket X \rrbracket$ of a branched $\mathbb{Z}_p$-voltage tower. -/
def unramifiedPowerSeries [Fintype X.V] [Fintype X.E] [DecidableEq X.V] : ℤ_[p]⟦X⟧ :=
  (T.unramifiedDegMatrix - T.unramifiedRhoAdjMatrix).det

theorem unramifiedPowerSeries_def [Fintype X.V] [Fintype X.E] [DecidableEq X.V] :
    T.unramifiedPowerSeries = (T.unramifiedDegMatrix - T.unramifiedRhoAdjMatrix).det := by
  unfold unramifiedPowerSeries; rfl

/-- Evaluation of `unramifiedPowerSeries` at $\zeta - 1$ for any $p^n$-th root of unity
$\zeta \in \mathbb{C}_p$. -/
theorem evalAtRootSubOne_unramifiedPowerSeries [Fintype X.V] [Fintype X.E] [DecidableEq X.V]
    {n : ℕ} {ζ : ℂ_[p]} (hζ : ζ ^ p ^ n = 1) :
    evalAtRootSubOne p T.unramifiedPowerSeries ζ =
      (Matrix.diagonal (fun u : T.UnrV ↦ (valency X u.1 : ℂ_[p])) -
        Matrix.of (fun u u' : T.UnrV ↦
          ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = u'.1 ∧ X.tgt s = u.1),
            ζ ^ (PadicInt.toZModPow n (T.α s)).val)).det := by
  let φ := evalPadicSeriesHom p (⟨ζ, mem_padicComplexInt_of_pow_eq_one p ⟨n, hζ⟩⟩ - 1)
    (isTopologicallyNilpotent_sub_one_of_pow p (n := n) (Subtype.ext (by simpa using hζ)))
  rw [evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, unramifiedPowerSeries_def,
    RingHom.map_det φ (T.unramifiedDegMatrix - T.unramifiedRhoAdjMatrix)]
  congr 1
  ext u u'
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, unramifiedDegMatrix_def,
    unramifiedRhoAdjMatrix_apply, map_sub, map_sum, Matrix.of_apply]
  congr 1
  · by_cases hu : u = u'
    · subst hu; simp
    · simp [Matrix.diagonal_apply_ne _ hu]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← evalAtRootSubOne_eq_evalPadicSeriesHom p hζ, evalAtRootSubOne_binomialSeries p hζ]

private lemma constantCoeff_unramifiedPowerSeries [Fintype X.V] [Fintype X.E] [DecidableEq X.V] :
    PowerSeries.constantCoeff T.unramifiedPowerSeries =
      (((laplacianMatrix X ℤ).submatrix (Subtype.val : T.UnrV → X.V) Subtype.val).det : ℤ_[p]) := by
  rw [unramifiedPowerSeries_def,
    RingHom.map_det (PowerSeries.constantCoeff (R := ℤ_[p])),
    ← eq_intCast (Int.castRingHom ℤ_[p]),
    RingHom.map_det (Int.castRingHom ℤ_[p])]
  congr 1
  ext u u'
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, unramifiedDegMatrix_def,
    unramifiedRhoAdjMatrix_apply, map_sub, map_sum, PowerSeries.binomialSeries_constantCoeff,
    Finset.sum_const, nsmul_eq_mul, mul_one, Matrix.submatrix_apply, laplacianMatrix_apply,
    adjMatrix_apply, eq_intCast, Int.cast_natCast]
  by_cases hu : u = u'
  · subst hu; simp
  · have hval : u.1 ≠ u'.1 := fun h ↦ hu (Subtype.ext h)
    simp [Matrix.diagonal_apply_ne _ hu, degMatrix_apply_ne _ _ hval]

private lemma filter_outgoingDarts_tgt_eq {Y : SerreGraph} [Fintype Y.E] [DecidableEq Y.V]
    (u v : Y.V) :
    (outgoingDarts Y u).filter (fun d ↦ Y.tgt d = v) =
      Finset.univ.filter (fun d : Y.E ↦ Y.src d = u ∧ Y.tgt d = v) := by
  ext d; simp [mem_outgoingDarts]

private lemma laplacianOp_apply_vertex (K : Type*) [CommRing K] (Y : SerreGraph)
    [Finite Y.V] [Fintype Y.E] [DecidableEq Y.V] (y : Chain0 K Y) (w : Y.V) :
    laplacianOp K Y y w =
      (valency Y w : K) * y w - ∑ e ∈ outgoingDarts Y w, y (Y.tgt e) := by
  let _ := Fintype.ofFinite Y.V
  have hm := LinearMap.toMatrix_mulVec_repr (Finsupp.basisSingleOne (ι := Y.V) (R := K))
    Finsupp.basisSingleOne (laplacianOp K Y) y
  rw [toMatrix_laplacianOp] at hm
  have h1 : laplacianOp K Y y w =
      ∑ w' : Y.V, (degMatrix Y K w w' * y w' - adjMatrix Y K w w' * y w') := by
    simpa [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, Matrix.mulVec, dotProduct,
      laplacianMatrix_apply, sub_mul] using (congrFun hm w).symm
  rw [h1, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'; simp [degMatrix_apply_ne _ _ hw'.symm]
    · intro h; exact absurd (Finset.mem_univ w) h
  · rw [← Finset.sum_fiberwise_of_maps_to (g := Y.tgt) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    have htr : adjMatrix Y K w w' = adjMatrix Y K w' w :=
      (isSymm_adjMatrix Y K).apply w' w
    have hc : ∀ e ∈ (outgoingDarts Y w).filter (fun e ↦ Y.tgt e = w'), y (Y.tgt e) = y w' :=
      fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    rw [htr, adjMatrix_apply, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      filter_outgoingDarts_tgt_eq]

private lemma submatrix_laplacian_det_ne_zero_of_ramified [Fintype X.V] [Fintype X.E]
    [DecidableEq X.V] (hX : X.Connected) (hram : ∃ v : X.V, T.𝒢 v ≠ ⊥) :
    ((laplacianMatrix X ℤ).submatrix (Subtype.val : T.UnrV → X.V) Subtype.val).det ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := hram
  set B : Matrix T.UnrV T.UnrV ℚ :=
    (laplacianMatrix X ℚ).submatrix (Subtype.val : T.UnrV → X.V) Subtype.val
  suffices hB : B.det ≠ 0 by
    intro h0
    have hmap := RingHom.map_det (Int.castRingHom ℚ)
      ((laplacianMatrix X ℤ).submatrix (Subtype.val : T.UnrV → X.V) Subtype.val)
    rw [h0, map_zero] at hmap
    refine hB ?_
    convert hmap.symm using 2
    ext u u'; simp [B, ← map_laplacianMatrix X (Int.castRingHom ℚ)]
  by_contra hB0
  obtain ⟨x, hx_ne, hBx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB0
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : T.UnrV, x u₁ ≠ 0 := Function.ne_iff.mp hx_ne
  have hne : (Finset.univ : Finset T.UnrV).Nonempty := ⟨u₁, Finset.mem_univ u₁⟩
  obtain ⟨u₀, -, hu₀_max⟩ := Finset.exists_max_image Finset.univ (fun u ↦ |x u|) hne
  have hMpos : 0 < |x u₀| := (abs_pos.mpr hu₁).trans_le (hu₀_max u₁ (Finset.mem_univ u₁))
  let extX : X.V → ℚ := fun v ↦ if hv : v ∈ T.unramifiedFinset then x ⟨v, hv⟩ else 0
  have hext_le : ∀ v : X.V, |extX v| ≤ |x u₀| := fun v ↦ by
    dsimp [extX]; split_ifs with hv
    · exact hu₀_max ⟨v, hv⟩ (Finset.mem_univ _)
    · rw [abs_zero]; exact hMpos.le
  have hstep : ∀ u : T.UnrV, |x u| = |x u₀| → ∀ s : X.E, X.src s = u.1 →
      |extX (X.tgt s)| = |x u₀| := by
    intro u hu_eq s hs
    have hrow : B.mulVec x u = 0 := congrFun hBx u
    have hrow' : (valency X u.1 : ℚ) * x u = ∑ u' : T.UnrV, adjMatrix X ℚ u.1 u'.1 * x u' := by
      have hsplit : (∑ u' : T.UnrV,
          (degMatrix X ℚ u.1 u'.1 * x u' - adjMatrix X ℚ u.1 u'.1 * x u')) = 0 := by
        simpa [B, Matrix.mulVec, dotProduct, laplacianMatrix_apply, sub_mul] using hrow
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hsplit
      rw [← hsplit, Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; simp [degMatrix_apply_ne _ _ (fun h ↦ hu' (Subtype.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hsum_darts : ∑ d ∈ outgoingDarts X u.1, extX (X.tgt d) =
        ∑ u' : T.UnrV, adjMatrix X ℚ u.1 u'.1 * x u' := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := X.tgt) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      have hsymm := isSymm_adjMatrix X ℚ
      have huniv : ∑ v : X.V,
          ∑ d ∈ (outgoingDarts X u.1).filter (fun d ↦ X.tgt d = v), extX (X.tgt d) =
          ∑ v : X.V, adjMatrix X ℚ u.1 v * extX v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hc : ∀ d ∈ (outgoingDarts X u.1).filter (fun d ↦ X.tgt d = v),
            extX (X.tgt d) = extX v := fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have htr : adjMatrix X ℚ u.1 v = adjMatrix X ℚ v u.1 := by
          simpa using congrFun (congrFun hsymm.eq v) u.1
        rw [htr, adjMatrix_apply, filter_outgoingDarts_tgt_eq]
      rw [huniv, ← T.unramifiedFinset_union_ramifiedFinset,
        Finset.sum_union T.disjoint_unramifiedFinset_ramifiedFinset]
      have hram0 : ∑ v ∈ T.ramifiedFinset, adjMatrix X ℚ u.1 v * extX v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnot : v ∉ T.unramifiedFinset :=
          (T.mem_unramifiedFinset v).not.mpr ((T.mem_ramifiedFinset v).mp hv)
        simp [extX, hnot]
      rw [hram0, add_zero, ← Finset.sum_coe_sort T.unramifiedFinset]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      simp [extX, u'.2]
    have habs_eq : (valency X u.1 : ℚ) * |x u₀| =
        |∑ d ∈ outgoingDarts X u.1, extX (X.tgt d)| := by
      rw [hsum_darts, ← hrow', abs_mul, Nat.abs_cast, hu_eq]
    have hdiff_zero : ∑ d ∈ outgoingDarts X u.1, (|x u₀| - |extX (X.tgt d)|) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun d _ ↦ sub_nonneg.mpr (hext_le (X.tgt d)))
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← valency_eq_card_outgoingDarts, nsmul_eq_mul,
        habs_eq, sub_nonpos]
      exact Finset.abs_sum_le_sum_abs _ _
    have hd_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun d _ ↦ sub_nonneg.mpr (hext_le (X.tgt d)))).mp hdiff_zero s
      ((mem_outgoingDarts X u.1 s).mpr hs)
    linarith
  obtain ⟨p₀⟩ := X.preconnected_iff.mp (X.connected_iff.mp hX).2 u₀.1 v₀
  have hwalk : ∀ {b : X.V}, X.Path u₀.1 b → |extX b| = |x u₀| := by
    intro b q
    induction q with
    | nil => simp [extX, u₀.2]
    | @cons c d q e ih =>
      have hc_mem : c ∈ T.unramifiedFinset := by
        by_contra hnot
        have h0 : |extX c| = 0 := by simp [extX, hnot]
        linarith [ih]
      have hcu : |x ⟨c, hc_mem⟩| = |x u₀| := by simpa [extX, hc_mem] using ih
      exact e.2.2 ▸ hstep ⟨c, hc_mem⟩ hcu e.1 e.2.1
  have hv₀_abs := hwalk p₀
  have hv₀_not : v₀ ∉ T.unramifiedFinset := (T.mem_unramifiedFinset v₀).not.mpr hv₀
  have hv₀_zero : |extX v₀| = 0 := by simp [extX, hv₀_not]
  linarith

/-- If `X` is connected and every finite tower layer `X_n` is connected, the unramified power
series $g(X)$ is nonzero in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem unramifiedPowerSeries_ne_zero [Fintype X.V] [Fintype X.E] [DecidableEq X.V]
    (hX : X.Connected) (hConn : ∀ n : ℕ, (T.levelGraph n).Connected) :
    T.unramifiedPowerSeries ≠ 0 := by
  by_cases hram : ∃ v : X.V, T.𝒢 v ≠ ⊥
  · intro h0
    have hc := T.constantCoeff_unramifiedPowerSeries
    rw [h0, map_zero] at hc
    exact submatrix_laplacian_det_ne_zero_of_ramified T hX hram (Int.cast_eq_zero.mp hc.symm)
  · push Not at hram
    have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
    have hζ1 : ζ ^ p ^ 1 = 1 := by rw [pow_one]; exact hζ.pow_eq_one
    intro h0
    have hev := T.evalAtRootSubOne_unramifiedPowerSeries hζ1
    rw [h0, evalAtRootSubOne_eq_evalPadicSeriesHom p hζ1, map_zero] at hev
    let eU : T.UnrV ≃ X.V :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, (T.mem_unramifiedFinset v).mpr (hram v)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    set N : Matrix X.V X.V ℂ_[p] :=
      Matrix.of fun v w ↦
        (if v = w then (valency X v : ℂ_[p]) else 0) -
          ∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v ∧ X.tgt s = w),
            ζ ^ (PadicInt.toZModPow 1 (T.α s)).val
    have hNdet : N.det = 0 := by
      rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self eU Nᵀ]
      refine Eq.trans ?_ hev.symm
      congr 1; ext u u'
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, N, Matrix.of_apply,
        Matrix.sub_apply, Matrix.diagonal_apply, eU, Equiv.coe_fn_mk]
      congr 1
      by_cases h : u'.1 = u.1
      · have hu : u = u' := Subtype.ext h.symm
        simp [h, hu]
      · have hu : u ≠ u' := fun heq ↦ h (congrArg Subtype.val heq.symm)
        simp [h, hu]
    obtain ⟨x, hx_ne, hNx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hNdet
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    have hrow_x : ∀ v : X.V, (valency X v : ℂ_[p]) * x v =
        ∑ s ∈ outgoingDarts X v, ζ ^ (PadicInt.toZModPow 1 (T.α s)).val * x (X.tgt s) := by
      intro v
      have hv : (∑ w : X.V, ((if v = w then (valency X v : ℂ_[p]) else 0) * x w -
          (∑ s ∈ Finset.univ.filter (fun s : X.E ↦ X.src s = v ∧ X.tgt s = w),
            ζ ^ (PadicInt.toZModPow 1 (T.α s)).val) * x w)) = 0 := by
        simpa [N, Matrix.mulVec, dotProduct, sub_mul] using congrFun hNx v
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hv
      have hdiag : (∑ w : X.V, (if v = w then (valency X v : ℂ_[p]) else 0) * x w) =
          (valency X v : ℂ_[p]) * x v := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw; simp [hw.symm]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [← hdiag, hv, ← Finset.sum_fiberwise_of_maps_to (g := X.tgt) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hc : ∀ s ∈ (outgoingDarts X v).filter (fun s ↦ X.tgt s = w),
          ζ ^ (PadicInt.toZModPow 1 (T.α s)).val * x (X.tgt s) =
            ζ ^ (PadicInt.toZModPow 1 (T.α s)).val * x w :=
        fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, filter_outgoingDarts_tgt_eq]
    let cVal : ∀ v : X.V, (levelGroup p 1 ⧸ T.levelSubgroup 1 v) → ℕ := fun v c ↦
      Quotient.liftOn' c (fun σ : levelGroup p 1 ↦ σ.toAdd.val) fun σ₁ σ₂ h12 ↦ by
        have hmem : σ₁⁻¹ * σ₂ ∈ T.levelSubgroup 1 v := QuotientGroup.leftRel_apply.mp h12
        rw [T.levelSubgroup_eq_bot_of_eq_bot 1 (hram v), Subgroup.mem_bot, inv_mul_eq_one] at hmem
        rw [hmem]
    have hζ_add : ∀ a b : ZMod (p ^ 1), ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := fun a b ↦ by
      have hp1 : p ^ 1 = p := pow_one p
      have hmod : (a.val + b.val) % p = (a + b).val := by
        simpa [hp1] using (ZMod.val_add a b).symm
      rw [← pow_add, ← Nat.div_add_mod (a.val + b.val) p, hmod, pow_add, pow_mul, hζ.pow_eq_one,
        one_pow, one_mul]
    let y : Chain0 ℂ_[p] (T.levelGraph 1) :=
      Finsupp.equivFunOnFinite.symm fun w ↦ ζ ^ cVal w.base w.coset * x w.base
    have hy_app : ∀ w : (T.levelGraph 1).V, y w = ζ ^ cVal w.base w.coset * x w.base :=
      fun w ↦ Finsupp.equivFunOnFinite_symm_apply_apply _ w
    have hy_ker : y ∈ LinearMap.ker (laplacianOp ℂ_[p] (T.levelGraph 1)) := by
      classical
      rw [LinearMap.mem_ker]
      ext w
      rw [Finsupp.zero_apply, laplacianOp_apply_vertex, sub_eq_zero]
      obtain ⟨v, σ, hσ⟩ : ∃ (v : X.V) (σ : levelGroup p 1), w = ⟨v, QuotientGroup.mk σ⟩ := by
        rcases w with ⟨v, c⟩
        induction c using Quotient.inductionOn' with
        | h σ => exact ⟨v, σ, rfl⟩
      let w₀ : (T.levelGraph 1).V := ⟨v, QuotientGroup.mk σ⟩
      rw [show w = w₀ from hσ]
      have hval_eq : valency (T.levelGraph 1) w₀ = valency X v := by
        have hv1 := (T.levelBaseCover 1).valency_eq_ramIdx_mul w₀
        rw [hv1, T.levelBaseCover_ramIdx, T.levelBaseCover_mapV,
          T.card_levelSubgroup_of_eq_bot 1 (hram v), one_mul]
      have hout_bij : ∑ e ∈ outgoingDarts (T.levelGraph 1) w₀,
          y ((T.levelGraph 1).tgt e) =
          ∑ s ∈ outgoingDarts X v,
            y ((T.levelGraph 1).tgt ⟨s, σ⟩) := by
        refine (Finset.sum_bij (fun s _ ↦ (⟨s, σ⟩ : (T.levelGraph 1).E)) ?_ ?_ ?_ ?_).symm
        · intro s hs
          have hs' : X.src s = v := (mem_outgoingDarts X v s).mp hs
          refine (mem_outgoingDarts (T.levelGraph 1) w₀ (⟨s, σ⟩ : (T.levelGraph 1).E)).mpr ?_
          change (⟨X.src s, QuotientGroup.mk σ⟩ : (T.levelGraph 1).V) = w₀
          dsimp only [w₀]; rw [hs']
        · intro s₁ _ s₂ _ h; exact (VoltageDart.mk.inj h).1
        · intro e he
          have he' : (T.levelGraph 1).src e = w₀ :=
            (mem_outgoingDarts (T.levelGraph 1) w₀ e).mp he
          rcases e with ⟨s, τ⟩
          have hs : X.src s = v := (VoltageVertex.mk.inj he').1
          subst hs
          have hτ : (QuotientGroup.mk τ : levelGroup p 1 ⧸ T.levelSubgroup 1 (X.src s)) =
              QuotientGroup.mk σ := eq_of_heq (VoltageVertex.mk.inj he').2
          have hmem := QuotientGroup.eq.mp hτ
          rw [T.levelSubgroup_eq_bot_of_eq_bot 1 (hram _), Subgroup.mem_bot,
            inv_mul_eq_one] at hmem
          exact ⟨s, (mem_outgoingDarts X (X.src s) s).mpr rfl, VoltageDart.ext rfl hmem.symm⟩
        · intros; rfl
      rw [hval_eq, hout_bij, hy_app]
      have hsum_y : ∑ s ∈ outgoingDarts X v, y ((T.levelGraph 1).tgt ⟨s, σ⟩) =
          ζ ^ σ.toAdd.val *
            ∑ s ∈ outgoingDarts X v, ζ ^ (PadicInt.toZModPow 1 (T.α s)).val * x (X.tgt s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hy_app]
        change ζ ^ (σ.toAdd + PadicInt.toZModPow 1 (T.α s)).val * x (X.tgt s) = _
        rw [hζ_add, mul_assoc]
      rw [hsum_y, ← hrow_x v]
      change (valency X v : ℂ_[p]) * (ζ ^ σ.toAdd.val * x v) = _
      ring
    rw [ker_laplacianOp_eq_span ℂ_[p] (T.levelGraph 1) (hConn 1),
      Submodule.mem_span_singleton] at hy_ker
    obtain ⟨c₀, hc₀⟩ := hy_ker
    have hy_const : ∀ w : (T.levelGraph 1).V, y w = c₀ := fun w ↦ by
      rw [← hc₀, Finsupp.smul_apply]
      have hsum : (∑ w' : (T.levelGraph 1).V, Finsupp.single w' (1 : ℂ_[p])) w = 1 := by
        rw [← Finsupp.lapply_apply (R := ℂ_[p]) w, map_sum]
        simp
      rw [hsum, smul_eq_mul, mul_one]
    have hy0 := (hy_app ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩).symm.trans
      (hy_const ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd 0)⟩)
    have hy1 := (hy_app ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩).symm.trans
      (hy_const ⟨v₀, QuotientGroup.mk (Multiplicative.ofAdd 1)⟩)
    have hval1 : (1 : ZMod (p ^ 1)).val = 1 := by
      have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.out.one_lt⟩
      exact ZMod.val_one (p ^ 1)
    change ζ ^ (0 : ZMod (p ^ 1)).val * x v₀ = c₀ at hy0
    change ζ ^ (1 : ZMod (p ^ 1)).val * x v₀ = c₀ at hy1
    rw [ZMod.val_zero, pow_zero, one_mul] at hy0
    rw [hval1, pow_one, ← hy0] at hy1
    have hζ_eq_one : ζ = 1 := mul_right_cancel₀ hv₀ (hy1.trans (one_mul (x v₀)).symm)
    exact hζ.ne_one hp.out.one_lt hζ_eq_one

end ZpVoltageTower
end BinomialAndUnramifiedSeries

end
end Papers.arxiv_2508_07373
