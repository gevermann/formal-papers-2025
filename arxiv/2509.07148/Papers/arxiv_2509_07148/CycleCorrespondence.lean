module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2509_07148.Necklaces
public import Papers.arxiv_2509_07148.YoungSubgroup

import Mathlib.Tactic.Group

/-!
# Cycle-to-Necklace Correspondence and Young Conjugacy Classes

This module formalizes Observation 1 (`\label{obs:conjugacy}`) from Section 4 and the repaired
cardinality formula Eq. `\eqref{eq:2}` from Section 8 of Yury A. Neretin, *On algebras of
conjugacy classes of symmetric groups with respect to Young subgroups* (`arXiv:2509.07148v1`).

Given a finite colored set `(Ω, color)` and a permutation `g : Equiv.Perm Ω`, decomposing `g` into
disjoint cycles (orbits of `SameCycle g`) associates a cyclic colored necklace to each cycle,
yielding a finite neck mess `permNeckMess color g : NeckMess ι` equipped with a canonical
color-preserving bead bijection `permNeckMessBeadEquiv color g : (permNeckMess color g).Bead ≃ Ω`
intertwining one-step bead rotation `NeckMess.step` with `g`.

Via the equivalence between `NeckMess.Iso` and color-preserving step-intertwining bead bijections,
this yields:
- **Observation 1**: a canonical bijection `observation1_youngConjClasses_equiv` between Young
  conjugacy classes `S_N // Y` and isomorphism classes of neck messes with bead color counts
  `colorMult color`.
- **Stabilizer identification**: a group isomorphism `youngCentralizerMulEquivNeckMessAut`
  between the Young centralizer `Z_Y(g)` and `NeckMess.Aut (permNeckMess color g)`.
- **Repaired Eq. `\eqref{eq:2}`**: `#Γ[θ] = (#Y) / (#Aut(θ)) = (∏ j, m_j!) / (#Aut(θ))`.

## Main declarations

- `NeckMess.step`: the bead-rotation permutation on `P.Bead`.
- `NeckMess.isoOfBeadEquiv`: constructs a `NeckMess.Iso` from a color-preserving, step-intertwining
  bijection on beads.
- `NeckMess.autMulEquivYoungCentralizerStep`: group isomorphism
  `NeckMess.Aut P ≃* youngCentralizer P.beadColor P.step`.
- `permNeckMess`, `permNeckMessBeadEquiv`: the neck mess of disjoint cycles of `g : Equiv.Perm Ω`
  and its canonical bijection onto `Ω`.
- `permNeckMess_iso_iff`: `Nonempty (NeckMess.Iso (permNeckMess color g₁) (permNeckMess color g₂))
  ↔ YoungConj color g₁ g₂`.
- `observation1_youngConjClasses_equiv`: Observation 1 (`\label{obs:conjugacy}`).
- `youngConjugacyClassOfNeckMess`: the Young conjugacy class `Γ[θ]` attached to a neck mess class.
- `youngCentralizerMulEquivNeckMessAut`: group isomorphism
  `youngCentralizer color g ≃* NeckMess.Aut (permNeckMess color g)`.
- `card_youngConjugacyClassOfNeckMess_mul_autCard`,
  `card_youngConjugacyClassOfNeckMess_eq_div`: repaired Eq. `\eqref{eq:2}`.

## Source correspondence

- Section 4, Observation 1 (`\label{obs:conjugacy}`): `permNeckMess`, `permNeckMessClass`,
  `observation1_youngConjClasses_equiv`.
- Section 8, Eq. `\eqref{eq:2}` (repaired): `youngConjugacyClassOfNeckMess`,
  `youngCentralizerMulEquivNeckMessAut`, `card_youngConjugacyClassOfNeckMess_mul_autCard`,
  `card_youngConjugacyClassOfNeckMess_eq_div`.
-/

public section

namespace Papers.arxiv_2509_07148

open Equiv Equiv.Perm Finset

/-! ### Bead-rotation permutation on a neck mess and bead-level isomorphisms -/

namespace NeckMess

/-- The one-step cyclic rotation permutation on the beads of a neck mess `P`, rotating each
component necklace `P.item i` by `finRotate`. -/
def step {ι : Type*} (P : NeckMess ι) : Equiv.Perm P.Bead :=
  Equiv.sigmaCongrRight fun i => finRotate ((P.item i).lenPred + 1)

@[simp]
theorem step_apply {ι : Type*} (P : NeckMess ι) (b : P.Bead) :
    P.step b = ⟨b.1, finRotate ((P.item b.1).lenPred + 1) b.2⟩ := by
  rfl

@[simp]
theorem step_symm_apply {ι : Type*} (P : NeckMess ι) (b : P.Bead) :
    P.step.symm b = ⟨b.1, (finRotate ((P.item b.1).lenPred + 1)).symm b.2⟩ := by
  rfl

private theorem step_pow_apply {ι : Type*} (P : NeckMess ι) (n : ℕ) (b : P.Bead) :
    (P.step ^ n) b = ⟨b.1, (finRotate ((P.item b.1).lenPred + 1) ^ n) b.2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, step_apply, pow_succ', Equiv.Perm.mul_apply]

private theorem finRotate_pow_apply (m k : ℕ) (x : Fin m) :
    (finRotate m ^ k) x = (finRotate m)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private theorem finRotate_sameCycle (m : ℕ) (x y : Fin (m + 1)) :
    (finRotate (m + 1)).SameCycle x y := by
  have hx : (finRotate (m + 1) ^ x.1) 0 = x := by
    rw [finRotate_pow_apply, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have hy : (finRotate (m + 1) ^ y.1) 0 = y := by
    rw [finRotate_pow_apply, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have h1 : (finRotate (m + 1)).SameCycle 0 x := by
    rw [← hx]
    exact SameCycle.pow_right (SameCycle.refl _ _)
  have h2 : (finRotate (m + 1)).SameCycle 0 y := by
    rw [← hy]
    exact SameCycle.pow_right (SameCycle.refl _ _)
  exact h1.symm.trans h2

/-- Two beads in a neck mess `P` lie in the same cycle of `P.step` if and only if they belong to
the same component necklace. -/
theorem sameCycle_step_iff {ι : Type*} (P : NeckMess ι) (b₁ b₂ : P.Bead) :
    P.step.SameCycle b₁ b₂ ↔ b₁.1 = b₂.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [step_pow_apply] at hk
    have hfst := congrArg Sigma.fst hk
    exact hfst
  · intro h
    rcases b₁ with ⟨i, k₁⟩
    rcases b₂ with ⟨j, k₂⟩
    dsimp only at h
    subst h
    obtain ⟨n, hn⟩ := (finRotate_sameCycle (P.item i).lenPred k₁ k₂).exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, step_pow_apply, hn]

/-- The bead bijection induced by a neck mess isomorphism intertwines `step`. -/
theorem Iso.toBeadEquiv_step {ι : Type*} {P Q : NeckMess ι} (φ : Iso P Q) (b : P.Bead) :
    φ.toBeadEquiv (P.step b) = Q.step (φ.toBeadEquiv b) := by
  rcases b with ⟨i, k⟩
  exact Sigma.ext rfl (heq_of_eq ((φ.beadIso i).map_finRotate k))

/-- Two neck mess isomorphisms with the same underlying bead bijection are equal. -/
theorem Iso.toBeadEquiv_injective {ι : Type*} {P Q : NeckMess ι} :
    Function.Injective (Iso.toBeadEquiv : Iso P Q → P.Bead ≃ Q.Bead) := by
  intro φ ψ h
  ext i k
  · have hi := congrArg (fun e : P.Bead ≃ Q.Bead => (e ⟨i, 0⟩).1) h
    exact congrArg Fin.val hi
  · exact congrArg (fun e : P.Bead ≃ Q.Bead => ((e ⟨i, k⟩).2 : ℕ)) h

private lemma sameCycle_of_intertwine {α β : Type*} (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (e : α ≃ β) (hstep : ∀ x, e (σ x) = τ (e x)) {x y : α} :
    σ.SameCycle x y ↔ τ.SameCycle (e x) (e y) := by
  have hsc : Function.Semiconj e σ τ := hstep
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (Function.Semiconj.perm_zpow_right hsc k x).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, e.injective ((Function.Semiconj.perm_zpow_right hsc k x).trans hk)⟩

/-- Construct a `NeckMess.Iso P Q` from any bijection `e : P.Bead ≃ Q.Bead` preserving bead colors
and intertwining `P.step` with `Q.step`. -/
def isoOfBeadEquiv {ι : Type*} {P Q : NeckMess ι} (e : P.Bead ≃ Q.Bead)
    (hcol : ∀ b, Q.beadColor (e b) = P.beadColor b)
    (hstep : ∀ b, e (P.step b) = Q.step (e b)) : Iso P Q := by
  have hstep_symm : ∀ b, e.symm (Q.step b) = P.step (e.symm b) := fun b => by
    apply e.injective
    rw [e.apply_symm_apply, hstep, e.apply_symm_apply]
  have hfst : ∀ (i : Fin P.count) (k : Fin ((P.item i).lenPred + 1)),
      (e ⟨i, k⟩).1 = (e ⟨i, 0⟩).1 := fun i k => by
    have h1 : P.step.SameCycle ⟨i, k⟩ ⟨i, 0⟩ := (P.sameCycle_step_iff _ _).mpr rfl
    exact (Q.sameCycle_step_iff _ _).mp ((sameCycle_of_intertwine P.step Q.step e hstep).mp h1)
  have hfst_symm : ∀ (j : Fin Q.count) (k : Fin ((Q.item j).lenPred + 1)),
      (e.symm ⟨j, k⟩).1 = (e.symm ⟨j, 0⟩).1 := fun j k => by
    have h1 : Q.step.SameCycle ⟨j, k⟩ ⟨j, 0⟩ := (Q.sameCycle_step_iff _ _).mpr rfl
    exact (P.sameCycle_step_iff _ _).mp
      ((sameCycle_of_intertwine Q.step P.step e.symm hstep_symm).mp h1)
  let σ : Fin P.count ≃ Fin Q.count :=
    { toFun := fun i => (e ⟨i, 0⟩).1
      invFun := fun j => (e.symm ⟨j, 0⟩).1
      left_inv := fun i => by
        have h1 : e.symm (e ⟨i, 0⟩) = ⟨i, 0⟩ := e.symm_apply_apply _
        have h2 := hfst_symm (e ⟨i, 0⟩).1 (e ⟨i, 0⟩).2
        rw [show (⟨(e ⟨i, 0⟩).1, (e ⟨i, 0⟩).2⟩ : Q.Bead) = e ⟨i, 0⟩ from rfl, h1] at h2
        exact h2.symm
      right_inv := fun j => by
        have h1 : e (e.symm ⟨j, 0⟩) = ⟨j, 0⟩ := e.apply_symm_apply _
        have h2 := hfst (e.symm ⟨j, 0⟩).1 (e.symm ⟨j, 0⟩).2
        rw [show (⟨(e.symm ⟨j, 0⟩).1, (e.symm ⟨j, 0⟩).2⟩ : P.Bead) = e.symm ⟨j, 0⟩ from rfl,
          h1] at h2
        exact h2.symm }
  refine ⟨σ, fun i => ?_⟩
  let toE : Fin ((P.item i).lenPred + 1) ≃ Fin ((Q.item (σ i)).lenPred + 1) :=
    { toFun := fun k => cast (congrArg (fun j => Fin ((Q.item j).lenPred + 1)) (hfst i k))
        (e ⟨i, k⟩).2
      invFun := fun k => cast (congrArg (fun i' => Fin ((P.item i').lenPred + 1))
        ((hfst_symm (σ i) k).trans (σ.symm_apply_apply i))) (e.symm ⟨σ i, k⟩).2
      left_inv := fun k => by
        have he1 : e ⟨i, k⟩ = ⟨σ i, cast (congrArg (fun j => Fin ((Q.item j).lenPred + 1))
            (hfst i k)) (e ⟨i, k⟩).2⟩ :=
          Sigma.ext (hfst i k) (cast_heq _ _).symm
        have h2 : e.symm (e ⟨i, k⟩) = ⟨i, k⟩ := e.symm_apply_apply ⟨i, k⟩
        rw [he1] at h2
        exact eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj_iff.mp h2).2)
      right_inv := fun k => by
        have he1 : e.symm ⟨σ i, k⟩ = ⟨i, cast (congrArg (fun i' => Fin ((P.item i').lenPred + 1))
            ((hfst_symm (σ i) k).trans (σ.symm_apply_apply i))) (e.symm ⟨σ i, k⟩).2⟩ :=
          Sigma.ext ((hfst_symm (σ i) k).trans (σ.symm_apply_apply i)) (cast_heq _ _).symm
        have h2 : e (e.symm ⟨σ i, k⟩) = ⟨σ i, k⟩ := e.apply_symm_apply ⟨σ i, k⟩
        rw [he1] at h2
        exact eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj_iff.mp h2).2) }
  refine ⟨toE, fun k => ?_, fun k => ?_⟩
  · have he1 : e ⟨i, k⟩ = ⟨σ i, toE k⟩ := Sigma.ext (hfst i k) (cast_heq _ _).symm
    have hc := hcol ⟨i, k⟩
    rw [he1] at hc
    exact hc
  · have he1 : e ⟨i, k⟩ = ⟨σ i, toE k⟩ := Sigma.ext (hfst i k) (cast_heq _ _).symm
    have he2 : e ⟨i, finRotate ((P.item i).lenPred + 1) k⟩ =
        ⟨σ i, toE (finRotate ((P.item i).lenPred + 1) k)⟩ :=
      Sigma.ext (hfst i _) (cast_heq _ _).symm
    have hs := hstep ⟨i, k⟩
    rw [step_apply, he1, he2, step_apply] at hs
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

@[simp]
theorem toBeadEquiv_isoOfBeadEquiv {ι : Type*} {P Q : NeckMess ι} (e : P.Bead ≃ Q.Bead)
    (hcol : ∀ b, Q.beadColor (e b) = P.beadColor b)
    (hstep : ∀ b, e (P.step b) = Q.step (e b)) :
    (isoOfBeadEquiv e hcol hstep).toBeadEquiv = e := by
  refine Equiv.ext fun b => ?_
  rcases b with ⟨i, k⟩
  refine Sigma.ext ?_ ?_
  · have h1 : P.step.SameCycle ⟨i, k⟩ ⟨i, 0⟩ := (P.sameCycle_step_iff _ _).mpr rfl
    exact ((Q.sameCycle_step_iff _ _).mp
      ((sameCycle_of_intertwine P.step Q.step e hstep).mp h1)).symm
  · exact cast_heq _ _

/-- Neck mess isomorphisms `P ≃ Q` are in canonical bijection with color-preserving,
step-intertwining bead bijections `P.Bead ≃ Q.Bead`. -/
def isoEquivBeadIso {ι : Type*} (P Q : NeckMess ι) :
    Iso P Q ≃
      { e : P.Bead ≃ Q.Bead //
        (∀ b, Q.beadColor (e b) = P.beadColor b) ∧ (∀ b, e (P.step b) = Q.step (e b)) } where
  toFun φ := ⟨φ.toBeadEquiv, φ.beadColor_toBeadEquiv, φ.toBeadEquiv_step⟩
  invFun e := isoOfBeadEquiv e.1 e.2.1 e.2.2
  left_inv _ := Iso.toBeadEquiv_injective (toBeadEquiv_isoOfBeadEquiv _ _ _)
  right_inv e := Subtype.ext (toBeadEquiv_isoOfBeadEquiv e.1 e.2.1 e.2.2)

/-- Group isomorphism identifying `NeckMess.Aut P` with the Young centralizer of `P.step`
with respect to `P.beadColor`. -/
def autMulEquivYoungCentralizerStep {ι : Type*} (P : NeckMess ι) :
    Aut P ≃* youngCentralizer P.beadColor P.step where
  toFun φ :=
    ⟨⟨φ.toBeadEquiv, (mem_youngSubgroup_iff P.beadColor _).mpr φ.beadColor_toBeadEquiv⟩,
      (mem_youngCentralizer_iff_commute P.beadColor P.step _).mpr
        (Equiv.ext fun b => φ.toBeadEquiv_step b)⟩
  invFun h :=
    isoOfBeadEquiv (h.1 : Equiv.Perm P.Bead)
      ((mem_youngSubgroup_iff P.beadColor _).mp h.1.2)
      (fun b => by
        have hcomm := (mem_youngCentralizer_iff_commute P.beadColor P.step h.1).mp h.2
        exact DFunLike.congr_fun hcomm b)
  left_inv _ := Iso.toBeadEquiv_injective (toBeadEquiv_isoOfBeadEquiv _ _ _)
  right_inv _ := Subtype.ext (Subtype.ext (toBeadEquiv_isoOfBeadEquiv _ _ _))
  map_mul' _ _ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun b => ?_))
    rcases b with ⟨i, k⟩
    rfl

end NeckMess

/-! ### Cycle decomposition of a permutation into a colored neck mess -/

section PermNeckMess

variable {Ω ι : Type*}

private lemma perm_isPeriodicPt_orderOf (g : Equiv.Perm Ω) (x : Ω) :
    Function.IsPeriodicPt g (orderOf g) x := by
  change g^[orderOf g] x = x
  have hpow : ∀ n : ℕ, (g ^ n) x = g^[n] x := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
  rw [← hpow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

private lemma perm_minimalPeriod_pos [Finite Ω] (g : Equiv.Perm Ω) (x : Ω) :
    0 < Function.minimalPeriod g x :=
  (perm_isPeriodicPt_orderOf g x).minimalPeriod_pos (orderOf_pos g)

private lemma perm_pow_eq_iterate (g : Equiv.Perm Ω) (n : ℕ) (x : Ω) :
    (g ^ n) x = g^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma perm_iterate_finRotate [Finite Ω] (g : Equiv.Perm Ω) (x : Ω)
    (k : Fin ((Function.minimalPeriod g x - 1) + 1)) :
    g^[((finRotate ((Function.minimalPeriod g x - 1) + 1) k) : ℕ)] x = g (g^[k.1] x) := by
  have hpos : 0 < Function.minimalPeriod g x := perm_minimalPeriod_pos g x
  by_cases hlast : k.1 = Function.minimalPeriod g x - 1
  · have hrot : finRotate ((Function.minimalPeriod g x - 1) + 1) k = 0 := by
      have hk : k = Fin.last (Function.minimalPeriod g x - 1) := Fin.ext hlast
      rw [hk]
      exact finRotate_last'
    rw [hrot, Fin.val_zero, Function.iterate_zero_apply, ← Function.iterate_succ_apply' g k.1 x]
    have hsucc : k.1.succ = Function.minimalPeriod g x := by omega
    rw [hsucc, Function.iterate_minimalPeriod]
  · have hlt : k.1 < Function.minimalPeriod g x - 1 := by omega
    have hlt' : k.1 + 1 < (Function.minimalPeriod g x - 1) + 1 := by omega
    have hrot : (finRotate ((Function.minimalPeriod g x - 1) + 1) k : ℕ) = k.1 + 1 := by
      rw [finRotate_apply]
      change (k.1 + 1 % ((Function.minimalPeriod g x - 1) + 1)) %
          ((Function.minimalPeriod g x - 1) + 1) = k.1 + 1
      have h1 : 1 % ((Function.minimalPeriod g x - 1) + 1) = 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt hlt']
    rw [hrot, Function.iterate_succ_apply']

/-- The necklace attached to the cycle of `g` starting at representative `x : Ω`. -/
noncomputable def cycleNecklace (color : Ω → ι) (g : Equiv.Perm Ω) (x : Ω) :
    Necklace ι where
  lenPred := Function.minimalPeriod g x - 1
  bead k := color (g^[k.1] x)

private noncomputable def orbitCard [Fintype Ω] (g : Equiv.Perm Ω) : ℕ :=
  @Fintype.card (Quotient (SameCycle.setoid g))
    (@Quotient.fintype _ _ (SameCycle.setoid g) (Classical.decRel _))

private noncomputable def orbitEnum [Fintype Ω] (g : Equiv.Perm Ω) :
    Quotient (SameCycle.setoid g) ≃ Fin (orbitCard g) :=
  @Fintype.equivFin (Quotient (SameCycle.setoid g))
    (@Quotient.fintype _ _ (SameCycle.setoid g) (Classical.decRel _))

/-- The finite neck mess obtained by decomposing `g : Equiv.Perm Ω` into disjoint cycles (including
fixed points) and reading the `color` of elements along each cycle. -/
noncomputable def permNeckMess [Fintype Ω] (color : Ω → ι)
    (g : Equiv.Perm Ω) : NeckMess ι where
  count := orbitCard g
  item i := cycleNecklace color g ((orbitEnum g).symm i).out

/-- Canonical bijection between the beads of `permNeckMess color g` and `Ω`, mapping bead `(i, k)`
to `g^[k] x₀` where `x₀` is the representative of the `i`-th cycle of `g`. -/
noncomputable def permNeckMessBeadEquiv [Fintype Ω] (color : Ω → ι)
    (g : Equiv.Perm Ω) : (permNeckMess color g).Bead ≃ Ω := by
  refine Equiv.ofBijective
    (fun b => g^[b.2.1] ((orbitEnum g).symm b.1).out) ⟨?_, ?_⟩
  · intro b₁ b₂ h
    dsimp only at h
    have hsc1 :
        g.SameCycle ((orbitEnum g).symm b₁.1).out (g^[b₁.2.1] ((orbitEnum g).symm b₁.1).out) := by
      rw [← perm_pow_eq_iterate]
      exact SameCycle.pow_right (SameCycle.refl _ _)
    have hsc2 :
        g.SameCycle ((orbitEnum g).symm b₂.1).out (g^[b₂.2.1] ((orbitEnum g).symm b₂.1).out) := by
      rw [← perm_pow_eq_iterate]
      exact SameCycle.pow_right (SameCycle.refl _ _)
    rw [← h] at hsc2
    have hsame : g.SameCycle ((orbitEnum g).symm b₁.1).out ((orbitEnum g).symm b₂.1).out :=
      hsc1.trans hsc2.symm
    have hq : ((orbitEnum g).symm b₁.1) = ((orbitEnum g).symm b₂.1) := by
      rw [← Quotient.out_eq ((orbitEnum g).symm b₁.1),
        ← Quotient.out_eq ((orbitEnum g).symm b₂.1)]
      exact Quotient.sound hsame
    have hfst : b₁.1 = b₂.1 := (orbitEnum g).symm.injective hq
    rcases b₁ with ⟨i, k₁⟩
    rcases b₂ with ⟨j, k₂⟩
    dsimp only at hfst h
    subst hfst
    have hpos := perm_minimalPeriod_pos g ((orbitEnum g).symm i).out
    have hk1 : k₁.1 < Function.minimalPeriod g ((orbitEnum g).symm i).out := by
      have := k₁.2
      dsimp only [permNeckMess, cycleNecklace] at this
      omega
    have hk2 : k₂.1 < Function.minimalPeriod g ((orbitEnum g).symm i).out := by
      have := k₂.2
      dsimp only [permNeckMess, cycleNecklace] at this
      omega
    have heq := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hk1 hk2).mp h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext heq))
  · intro y
    let i := orbitEnum g (Quotient.mk (SameCycle.setoid g) y)
    have hq : Quotient.mk (SameCycle.setoid g) ((orbitEnum g).symm i).out =
        Quotient.mk (SameCycle.setoid g) y := by
      rw [Quotient.out_eq]
      exact (orbitEnum g).symm_apply_apply _
    have hsc : g.SameCycle ((orbitEnum g).symm i).out y := Quotient.exact hq
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    rw [perm_pow_eq_iterate] at hn
    have hpos := perm_minimalPeriod_pos g ((orbitEnum g).symm i).out
    let k : Fin (((permNeckMess color g).item i).lenPred + 1) :=
      ⟨n % Function.minimalPeriod g ((orbitEnum g).symm i).out, by
        dsimp only [permNeckMess, cycleNecklace]
        have := Nat.mod_lt n hpos
        omega⟩
    refine ⟨⟨i, k⟩, ?_⟩
    dsimp only [k]
    rw [Function.iterate_mod_minimalPeriod_eq, hn]

/-- `permNeckMessBeadEquiv color g` preserves colors from `(permNeckMess color g).Bead` to `Ω`. -/
theorem color_permNeckMessBeadEquiv [Fintype Ω] (color : Ω → ι)
    (g : Equiv.Perm Ω) (b : (permNeckMess color g).Bead) :
    color (permNeckMessBeadEquiv color g b) = (permNeckMess color g).beadColor b := by
  rfl

/-- `permNeckMessBeadEquiv color g` intertwines `NeckMess.step` with `g`. -/
theorem permNeckMessBeadEquiv_step [Fintype Ω] (color : Ω → ι)
    (g : Equiv.Perm Ω) (b : (permNeckMess color g).Bead) :
    permNeckMessBeadEquiv color g ((permNeckMess color g).step b) =
      g (permNeckMessBeadEquiv color g b) :=
  perm_iterate_finRotate g ((orbitEnum g).symm b.1).out b.2

/-- The bead color multiplicities of `permNeckMess color g` equal `colorMult color`. -/
theorem colorCount_permNeckMess [Fintype Ω] [DecidableEq ι] (color : Ω → ι)
    (g : Equiv.Perm Ω) (j : ι) :
    (permNeckMess color g).colorCount j = colorMult color j := by
  rw [NeckMess.colorCount_def, colorMult_def]
  let e := permNeckMessBeadEquiv color g
  refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [color_permNeckMessBeadEquiv color g b, hb]
  · intro b₁ _ b₂ _ h
    exact e.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← color_permNeckMessBeadEquiv color g (e.symm x), e.apply_symm_apply, hx]

/-- Any color-preserving bijection intertwining two permutations `g₁` and `g₂` induces a
neck mess isomorphism between `permNeckMess color₁ g₁` and `permNeckMess color₂ g₂`. -/
noncomputable def permNeckMessIsoOfEquiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    {color₁ : Ω₁ → ι} {color₂ : Ω₂ → ι}
    {g₁ : Equiv.Perm Ω₁} {g₂ : Equiv.Perm Ω₂} (e : Ω₁ ≃ Ω₂)
    (hcol : ∀ x, color₂ (e x) = color₁ x) (hstep : ∀ x, e (g₁ x) = g₂ (e x)) :
    NeckMess.Iso (permNeckMess color₁ g₁) (permNeckMess color₂ g₂) :=
  NeckMess.isoOfBeadEquiv
    (((permNeckMessBeadEquiv color₁ g₁).trans e).trans (permNeckMessBeadEquiv color₂ g₂).symm)
    (fun b => by
      dsimp only [Equiv.trans_apply]
      rw [← color_permNeckMessBeadEquiv color₂ g₂, Equiv.apply_symm_apply, hcol,
        color_permNeckMessBeadEquiv color₁ g₁ b])
    (fun b => by
      dsimp only [Equiv.trans_apply]
      apply (permNeckMessBeadEquiv color₂ g₂).injective
      rw [Equiv.apply_symm_apply, permNeckMessBeadEquiv_step, permNeckMessBeadEquiv_step,
        Equiv.apply_symm_apply, hstep])

/-- Two permutations on `(Ω, color)` yield isomorphic neck messes if and only if they are
conjugate by an element of the Young subgroup `youngSubgroup color`. -/
theorem permNeckMess_iso_iff [Fintype Ω] (color : Ω → ι)
    (g₁ g₂ : Equiv.Perm Ω) :
    Nonempty (NeckMess.Iso (permNeckMess color g₁) (permNeckMess color g₂)) ↔
      YoungConj color g₁ g₂ := by
  constructor
  · rintro ⟨φ⟩
    let h : Equiv.Perm Ω :=
      ((permNeckMessBeadEquiv color g₁).symm.trans φ.toBeadEquiv).trans
        (permNeckMessBeadEquiv color g₂)
    have hmem : h ∈ youngSubgroup color := by
      rw [mem_youngSubgroup_iff]
      intro x
      dsimp only [h, Equiv.trans_apply]
      rw [color_permNeckMessBeadEquiv color g₂, φ.beadColor_toBeadEquiv,
        ← color_permNeckMessBeadEquiv color g₁, Equiv.apply_symm_apply]
    refine ⟨h, hmem, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext x
    change h (g₁ x) = g₂ (h x)
    dsimp only [h, Equiv.trans_apply]
    have hstep1 : (permNeckMessBeadEquiv color g₁).symm (g₁ x) =
        (permNeckMess color g₁).step ((permNeckMessBeadEquiv color g₁).symm x) := by
      apply (permNeckMessBeadEquiv color g₁).injective
      rw [Equiv.apply_symm_apply, permNeckMessBeadEquiv_step, Equiv.apply_symm_apply]
    rw [hstep1, φ.toBeadEquiv_step, permNeckMessBeadEquiv_step]
  · rintro ⟨h, hmem, rfl⟩
    refine ⟨permNeckMessIsoOfEquiv h ((mem_youngSubgroup_iff color h).mp hmem) fun x => ?_⟩
    change h (g₁ x) = (h * g₁ * h⁻¹) (h x)
    simp

/-- Group isomorphism identifying the Young centralizer `youngCentralizer color g` with the
automorphism group `NeckMess.Aut (permNeckMess color g)` of its cycle neck mess. -/
noncomputable def youngCentralizerMulEquivNeckMessAut [Fintype Ω]
    (color : Ω → ι) (g : Equiv.Perm Ω) :
    youngCentralizer color g ≃* NeckMess.Aut (permNeckMess color g) := by
  let e := permNeckMessBeadEquiv color g
  let conjEquiv : youngCentralizer color g ≃*
      youngCentralizer (permNeckMess color g).beadColor (permNeckMess color g).step :=
    { toFun := fun h =>
        ⟨⟨e.symm.permCongr (h.1 : Equiv.Perm Ω), (mem_youngSubgroup_iff _ _).mpr fun b => by
            rw [Equiv.permCongr_apply, Equiv.symm_symm,
              ← color_permNeckMessBeadEquiv color g (e.symm _),
              e.apply_symm_apply, (mem_youngSubgroup_iff color _).mp h.1.2,
              color_permNeckMessBeadEquiv color g b]⟩,
          (mem_youngCentralizer_iff_commute _ _ _).mpr (Equiv.ext fun b => by
            change e.symm ((h.1 : Equiv.Perm Ω) (e ((permNeckMess color g).step b))) =
              (permNeckMess color g).step (e.symm ((h.1 : Equiv.Perm Ω) (e b)))
            apply e.injective
            rw [e.apply_symm_apply]
            have hstep_l : e ((permNeckMess color g).step b) = g (e b) :=
              permNeckMessBeadEquiv_step color g b
            have hstep_r :
                e ((permNeckMess color g).step (e.symm ((h.1 : Equiv.Perm Ω) (e b)))) =
                  g ((h.1 : Equiv.Perm Ω) (e b)) := by
              rw [permNeckMessBeadEquiv_step color g, e.apply_symm_apply]
            rw [hstep_l, hstep_r]
            have hc := (mem_youngCentralizer_iff_commute color g h.1).mp h.2
            exact DFunLike.congr_fun hc (e b))⟩
      invFun := fun h =>
        ⟨⟨e.permCongr (h.1 : Equiv.Perm (permNeckMess color g).Bead),
            (mem_youngSubgroup_iff color _).mpr fun x => by
              rw [Equiv.permCongr_apply, color_permNeckMessBeadEquiv color g,
                (mem_youngSubgroup_iff _ _).mp h.1.2,
                ← color_permNeckMessBeadEquiv color g (e.symm x), e.apply_symm_apply]⟩,
          (mem_youngCentralizer_iff_commute color g _).mpr (Equiv.ext fun x => by
            change e ((h.1 : Equiv.Perm (permNeckMess color g).Bead) (e.symm (g x))) =
              g (e ((h.1 : Equiv.Perm (permNeckMess color g).Bead) (e.symm x)))
            have hs : e.symm (g x) = (permNeckMess color g).step (e.symm x) := by
              apply e.injective
              rw [e.apply_symm_apply, permNeckMessBeadEquiv_step color g, e.apply_symm_apply]
            have hc := (mem_youngCentralizer_iff_commute _ _ h.1).mp h.2
            have hc' : (h.1 : Equiv.Perm (permNeckMess color g).Bead)
                ((permNeckMess color g).step (e.symm x)) =
                (permNeckMess color g).step
                  ((h.1 : Equiv.Perm (permNeckMess color g).Bead) (e.symm x)) :=
              DFunLike.congr_fun hc (e.symm x)
            rw [hs, hc', permNeckMessBeadEquiv_step color g])⟩
      left_inv := fun h => Subtype.ext (Subtype.ext (Equiv.ext fun x => by
        change e (e.symm ((h.1 : Equiv.Perm Ω) (e (e.symm x)))) = (h.1 : Equiv.Perm Ω) x
        simp))
      right_inv := fun h => Subtype.ext (Subtype.ext (Equiv.ext fun b => by
        change e.symm (e ((h.1 : Equiv.Perm (permNeckMess color g).Bead) (e.symm (e b)))) =
          (h.1 : Equiv.Perm (permNeckMess color g).Bead) b
        simp))
      map_mul' := fun h₁ h₂ => Subtype.ext (Subtype.ext (Equiv.ext fun b => by
        change e.symm ((h₁.1 : Equiv.Perm Ω) ((h₂.1 : Equiv.Perm Ω) (e b))) =
          e.symm ((h₁.1 : Equiv.Perm Ω) (e (e.symm ((h₂.1 : Equiv.Perm Ω) (e b)))))
        simp)) }
  exact conjEquiv.trans (NeckMess.autMulEquivYoungCentralizerStep (permNeckMess color g)).symm

/-- The order of the Young centralizer of `g` equals the automorphism group order `#Aut(θ)` of
its cycle neck mess class `θ`. -/
theorem card_youngCentralizer_eq_autCard [Fintype Ω]
    (color : Ω → ι) (g : Equiv.Perm Ω) :
    Nat.card (youngCentralizer color g) = (NeckMessClass.mk (permNeckMess color g)).autCard := by
  rw [NeckMessClass.autCard_mk]
  exact Nat.card_congr (youngCentralizerMulEquivNeckMessAut color g).toEquiv

end PermNeckMess

/-! ### Observation 1 (`\label{obs:conjugacy}`) and Repaired Eq. `\eqref{eq:2}` -/

section Observation1

variable {Ω ι : Type*}

/-- Map sending each Young conjugacy class `[g] ∈ S_N // Y` to the isomorphism class of its
cycle neck mess (with prescribed bead color multiplicities `colorMult color`). -/
noncomputable def permNeckMessClass [Fintype Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : YoungConjClasses color) : NeckMessClassWithMult (colorMult color) :=
  Quotient.lift
    (fun g : Equiv.Perm Ω =>
      ⟨NeckMessClass.mk (permNeckMess color g), funext (colorCount_permNeckMess color g)⟩)
    (fun g₁ g₂ h => Subtype.ext <| by
      rw [NeckMessClass.mk_eq_mk_iff]
      exact (permNeckMess_iso_iff color g₁ g₂).mpr h)
    θ

@[simp]
theorem permNeckMessClass_mk [Fintype Ω] [DecidableEq ι]
    (color : Ω → ι) (g : Equiv.Perm Ω) :
    (permNeckMessClass color (Quotient.mk (youngConjSetoid color) g)).1 =
      NeckMessClass.mk (permNeckMess color g) := by
  rfl

/-- **Observation 1** (`\label{obs:conjugacy}` in Section 4 of Neretin, `arXiv:2509.07148v1`):
Young conjugacy classes `S_N // Y` are in canonical one-to-one correspondence with isomorphism
classes of neck messes having `colorMult color j` beads of each color `j`. -/
noncomputable def observation1_youngConjClasses_equiv [Fintype Ω] [DecidableEq ι]
    (color : Ω → ι) :
    YoungConjClasses color ≃ NeckMessClassWithMult (colorMult color) := by
  refine Equiv.ofBijective (permNeckMessClass color) ⟨?_, ?_⟩
  · intro θ₁ θ₂ h
    refine Quotient.inductionOn₂ θ₁ θ₂ (fun g₁ g₂ h' => ?_) h
    have hiso : Nonempty (NeckMess.Iso (permNeckMess color g₁) (permNeckMess color g₂)) :=
      (NeckMessClass.mk_eq_mk_iff _ _).mp (congrArg Subtype.val h')
    exact Quotient.sound ((permNeckMess_iso_iff color g₁ g₂).mp hiso)
  · rintro ⟨q, hq⟩
    refine Quotient.inductionOn q (fun P hP => ?_) hq
    have hfiber : ∀ j : ι,
        Fintype.card {b : P.Bead // P.beadColor b = j} = Fintype.card {x : Ω // color x = j} := by
      intro j
      rw [Fintype.card_subtype, Fintype.card_subtype, ← NeckMess.colorCount_def,
        ← colorMult_def]
      exact congrFun hP j
    let e : P.Bead ≃ Ω :=
      Equiv.ofFiberEquiv fun j => Fintype.equivOfCardEq (hfiber j)
    have hcol : ∀ b : P.Bead, color (e b) = P.beadColor b :=
      Equiv.ofFiberEquiv_map _
    let g : Equiv.Perm Ω := e.permCongr P.step
    refine ⟨Quotient.mk (youngConjSetoid color) g, Subtype.ext ?_⟩
    rw [permNeckMessClass_mk]
    change NeckMessClass.mk (permNeckMess color g) = NeckMessClass.mk P
    rw [NeckMessClass.mk_eq_mk_iff]
    refine ⟨(NeckMess.isoOfBeadEquiv (e.trans (permNeckMessBeadEquiv color g).symm)
      (fun b => by
        dsimp only [Equiv.trans_apply]
        rw [← color_permNeckMessBeadEquiv color g, Equiv.apply_symm_apply, hcol])
      (fun b => by
        dsimp only [Equiv.trans_apply]
        apply (permNeckMessBeadEquiv color g).injective
        rw [Equiv.apply_symm_apply, permNeckMessBeadEquiv_step, Equiv.apply_symm_apply]
        change e (P.step b) = (e.permCongr P.step) (e b)
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply])).symm⟩

@[simp]
theorem observation1_youngConjClasses_equiv_apply [Fintype Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : YoungConjClasses color) :
    observation1_youngConjClasses_equiv color θ = permNeckMessClass color θ := by
  rfl

noncomputable instance instFintypeNeckMessClassWithMult [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι] (color : Ω → ι) : Fintype (NeckMessClassWithMult (colorMult color)) :=
  Fintype.ofEquiv (YoungConjClasses color) (observation1_youngConjClasses_equiv color)

/-- The Young conjugacy class `Γ[θ] ⊆ Equiv.Perm Ω` corresponding via Observation 1 to a
neck mess isomorphism class `θ` with bead multiplicities `colorMult color`. -/
noncomputable def youngConjugacyClassOfNeckMess [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : NeckMessClassWithMult (colorMult color)) : Finset (Equiv.Perm Ω) :=
  youngConjugacyClass color ((observation1_youngConjClasses_equiv color).symm θ)

theorem youngConjugacyClassOfNeckMess_def [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : NeckMessClassWithMult (colorMult color)) :
    youngConjugacyClassOfNeckMess color θ =
      youngConjugacyClass color ((observation1_youngConjClasses_equiv color).symm θ) := by
  rfl

/-- A permutation `g : Equiv.Perm Ω` belongs to `Γ[θ]` if and only if its cycle neck mess has
isomorphism class `θ.1`. -/
theorem mem_youngConjugacyClassOfNeckMess_iff [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : NeckMessClassWithMult (colorMult color)) (g : Equiv.Perm Ω) :
    g ∈ youngConjugacyClassOfNeckMess color θ ↔
      NeckMessClass.mk (permNeckMess color g) = θ.1 := by
  rw [youngConjugacyClassOfNeckMess, mem_youngConjugacyClass_iff, Equiv.eq_symm_apply]
  change permNeckMessClass color (Quotient.mk (youngConjSetoid color) g) = θ ↔ _
  constructor
  · intro h
    rw [← permNeckMessClass_mk color g]
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- Orbit-stabilizer identity for `Γ[θ]` indexed by `θ : YoungConjClasses color`:
`#Γ[θ] * #Aut(θ) = #Y`. -/
theorem card_youngConjugacyClass_mul_autCard [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : YoungConjClasses color) :
    (youngConjugacyClass color θ).card * (permNeckMessClass color θ).1.autCard =
      Nat.card (youngSubgroup color) :=
  Quotient.inductionOn θ fun g => by
    rw [permNeckMessClass_mk, ← card_youngCentralizer_eq_autCard color g]
    exact card_youngConjugacyClass_mul_card_youngCentralizer color g

/-- **Repaired Eq. `\eqref{eq:2}` (multiplicative form)**: for every neck mess isomorphism class
`θ` with color counts `colorMult color`, `#Γ[θ] * #Aut(θ) = #Y`. -/
theorem card_youngConjugacyClassOfNeckMess_mul_autCard [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (color : Ω → ι) (θ : NeckMessClassWithMult (colorMult color)) :
    (youngConjugacyClassOfNeckMess color θ).card * θ.1.autCard =
      Nat.card (youngSubgroup color) := by
  have h := card_youngConjugacyClass_mul_autCard color
    ((observation1_youngConjClasses_equiv color).symm θ)
  have hθ : permNeckMessClass color ((observation1_youngConjClasses_equiv color).symm θ) = θ :=
    (observation1_youngConjClasses_equiv color).apply_symm_apply θ
  rwa [hθ] at h

/-- **Repaired Eq. `\eqref{eq:2}` (division form)**: for every neck mess isomorphism class `θ`
with color counts `colorMult color`, `#Γ[θ] = (∏ j, (colorMult color j)!) / #Aut(θ)`. -/
theorem card_youngConjugacyClassOfNeckMess_eq_div [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    [DecidableEq ι] (color : Ω → ι) (θ : NeckMessClassWithMult (colorMult color)) :
    (youngConjugacyClassOfNeckMess color θ).card =
      (∏ j : ι, (colorMult color j).factorial) / θ.1.autCard := by
  rw [← card_youngSubgroup color, ← card_youngConjugacyClassOfNeckMess_mul_autCard color θ,
    Nat.mul_div_cancel _ θ.1.autCard_pos]

end Observation1

end Papers.arxiv_2509_07148
