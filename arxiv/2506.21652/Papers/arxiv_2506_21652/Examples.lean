module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iffat Jahan, Ananya Manas, "Pronormal
   L-subgroups of an L-group", arXiv:2506.21652 (v1), https://arxiv.org/abs/2506.21652, DOI:
   https://doi.org/10.5391/IJFIS.2024.24.1.61. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeSubgroup.Basic
public import PaperLib.GroupTheory.LatticeSubgroup.ClassicalPronormal
public import PaperLib.GroupTheory.LatticeSubgroup.Normalizer
public import PaperLib.GroupTheory.LatticeSubgroup.Nilpotent
public import PaperLib.GroupTheory.LatticeSubgroup.Pronormal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Examples and Intended-Domain Witnesses for Pronormal $L$-Subgroups

This module formalizes the concrete examples of pronormal $L$-subgroups from
Jahan–Manas (`arXiv:2506.21652v1`) together with joint intended-domain witnesses over
completely distributive lattices:

1. **The 7-element modular non-distributive lattice `SevenLattice`** (`M = {l, f, a, b, c, d, u}`
   with `l < f < {a, b, c} < d < u`): complete lattice instance, modularity
   (`isModularLattice_sevenLattice`), failure of distributivity
   (`not_isDistribLattice_sevenLattice`), and algebraic proof (`no_distrib_sevenLattice_example1`)
   that any distributive lattice satisfying the diamond relations collapses `a', b', c' ≤ f'`.
2. **Pronormal non-normal $L$-subgroup on $S_4$ over `SevenLattice`**: explicit characterizations of
   `d4One`, `d4Two`, `d4Three`, and `kleinFour` in `Equiv.Perm (Fin 4)`, the $L$-subgroups
   `example1Mu` and `example1Eta`, explicit conjugate and join computations at `c[0, 1, 2]` and
   `Equiv.swap 0 1 * Equiv.swap 2 3`, proof of `example1Eta.IsPronormalIn example1Mu`, and
   non-normality `¬ example1Eta.IsNormalIn example1Mu` witnessed at level `a`.
3. **Joint intended-domain witnesses over completely distributive lattices**: four-valued
   non-abelian pronormal and class-$2$ nilpotent witnesses over `unitInterval`, a maximal
   non-normal $L$-subgroup witness over `Bool`, and a four-valued upper well-ordered level-cut
   witness over `Fin 4`.

## Main declarations

- `SevenLattice`, `isModularLattice_sevenLattice`, `sevenLattice_not_distrib`,
  `not_isDistribLattice_sevenLattice`, `no_distrib_sevenLattice_example1`.
- `d4One`, `d4Two`, `d4Three`, `kleinFour`, `example1Mu`, `example1Eta`, `example1Eta_le_mu`,
  `example1Eta_conj_c012`, `example1Eta_sup_conj_c012`, `example1Eta_u_swap`,
  `example1Eta_isPronormalIn_mu`, `example1Eta_not_isNormalIn_mu`.
- `unitMu`, `unitEta`, `unitTheta`, `unit_pronormal_joint_witness`,
  `unitNilMu`, `unitNilEta`, `unitNilTheta`, `unit_nilpotent_joint_witness`,
  `boolMaximalEta`, `bool_maximal_witness`, `fin4Mu`, `fin4Eta`, `fin4_level_witness`.

## Source correspondence

- Example 1 (`Pronormal_L-subgroups_of_an_L-group.tex:270–330`):
  `SevenLattice`, `example1Mu`, `example1Eta`, `example1Eta_le_mu`, `example1Eta_conj_c012`,
  `example1Eta_sup_conj_c012`, `example1Eta_u_swap`, `example1Eta_isPronormalIn_mu`.
- Example 2 (`Pronormal_L-subgroups_of_an_L-group.tex:464–466`):
  `example1Eta_levelSubgroup_a`, `example1Eta_not_isNormalIn_mu`.

## Formalization Notes

- Section 2 (`Pronormal_L-subgroups_of_an_L-group.tex:79`) assumes throughout that `L` is a
  complete and completely distributive lattice, whereas Example 1 (`lines 270–330`) forces the
  7-element lattice `M = {l, f, a, b, c, d, u}` to satisfy the diamond relations
  `a ⊔ b = b ⊔ c = a ⊔ c = d` and `a ⊓ b, a ⊓ c, b ⊓ c ≤ f < a, b, c`. Hence `M` contains
  `M_3` and is modular non-distributive (`not_isDistribLattice_sevenLattice`,
  `no_distrib_sevenLattice_example1`). Example 1 and Example 2 are formalized faithfully over
  `CompleteLattice SevenLattice`, and complemented by genuine four-valued non-abelian witnesses
  over `CompletelyDistribLattice` carriers (`unitInterval`, `Bool`, and `Fin 4`).
-/

public section

namespace Papers.arxiv_2506_21652

/-! ### 1. The 7-Element Modular Non-Distributive Lattice `SevenLattice` -/

/-- The 7-element modular non-distributive lattice `{l, f, a, b, c, d, u}` with order
`l < f < {a, b, c} < d < u`. -/
inductive SevenLattice : Type
  | l | f | a | b | c | d | u
  deriving DecidableEq, Repr

namespace SevenLattice

/-- Finite enumeration of `SevenLattice`. -/
instance instFintype : Fintype SevenLattice where
  elems := {.l, .f, .a, .b, .c, .d, .u}
  complete x := by cases x <;> simp

/-- Decidable partial order relation on `SevenLattice`. -/
@[expose] def leBool : SevenLattice → SevenLattice → Bool
  | .l, _ => true | .f, .l => false | .f, _ => true
  | .a, .a | .a, .d | .a, .u => true | .a, _ => false
  | .b, .b | .b, .d | .b, .u => true | .b, _ => false
  | .c, .c | .c, .d | .c, .u => true | .c, _ => false
  | .d, .d | .d, .u => true | .d, _ => false
  | .u, .u => true | .u, _ => false

/-- Binary join on `SevenLattice`. -/
@[expose] def supOp : SevenLattice → SevenLattice → SevenLattice
  | .l, y => y | x, .l => x | .u, _ | _, .u => .u | .f, y => y | x, .f => x
  | .d, _ | _, .d => .d | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .d

/-- Binary meet on `SevenLattice`. -/
@[expose] def infOp : SevenLattice → SevenLattice → SevenLattice
  | .l, _ | _, .l => .l | .u, y => y | x, .u => x | .f, _ | _, .f => .f
  | .d, y => y | x, .d => x | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .f

/-- Lattice instance on `SevenLattice`. -/
instance instLattice : Lattice SevenLattice where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> first | exact absurd h1 Bool.false_ne_true |
      cases z <;> first | rfl | exact absurd h2 Bool.false_ne_true
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> first | rfl | exact absurd h1 Bool.false_ne_true |
      exact absurd h2 Bool.false_ne_true
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z hx hy := by
    cases x <;> cases y <;> first | exact hx | exact hy | cases z <;> first
      | rfl | exact absurd hx Bool.false_ne_true | exact absurd hy Bool.false_ne_true
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z hx hz := by
    cases y <;> cases z <;> first | exact hx | exact hz | cases x <;> first
      | rfl | exact absurd hx Bool.false_ne_true | exact absurd hz Bool.false_ne_true

/-- Bounded order instance on `SevenLattice` with `⊥ = .l` and `⊤ = .u`. -/
instance instBoundedOrder : BoundedOrder SevenLattice where
  bot := .l; bot_le x := by cases x <;> rfl
  top := .u; le_top x := by cases x <;> rfl

/-- Complete lattice structure on `SevenLattice` with `l = ⊥` and `u = ⊤`. -/
noncomputable instance instCompleteLattice : CompleteLattice SevenLattice :=
  Fintype.toCompleteLattice SevenLattice

/-- Decidable order relation on `SevenLattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : SevenLattice → SevenLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Inhabited instance on `SevenLattice`. -/
instance instInhabited : Inhabited SevenLattice := ⟨.l⟩

/-- Nontriviality of `SevenLattice`. -/
instance instNontrivial : Nontrivial SevenLattice := ⟨⟨.l, .u, by decide⟩⟩

/-- Definitional characterization of `⊥` on `SevenLattice`. -/
@[simp] lemma bot_eq : (⊥ : SevenLattice) = .l := rfl
/-- Definitional characterization of `⊤` on `SevenLattice`. -/
@[simp] lemma top_eq : (⊤ : SevenLattice) = .u := rfl
/-- Definitional characterization of `≤` on `SevenLattice`. -/
@[simp] lemma le_iff (x y : SevenLattice) : x ≤ y ↔ leBool x y = true := Iff.rfl
/-- Definitional characterization of `⊔` on `SevenLattice`. -/
@[simp] lemma sup_eq (x y : SevenLattice) : x ⊔ y = supOp x y := rfl
/-- Definitional characterization of `⊓` on `SevenLattice`. -/
@[simp] lemma inf_eq (x y : SevenLattice) : x ⊓ y = infOp x y := rfl

/-- Modularity instance on `SevenLattice`: `x ≤ z → (x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z)`. -/
instance instIsModularLattice : IsModularLattice SevenLattice where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    simp only [sup_eq, inf_eq, le_iff]
    cases x <;> cases z <;> first | exact absurd hxz Bool.false_ne_true | cases y <;> rfl

end SevenLattice

/-- `SevenLattice` is a modular lattice. -/
theorem isModularLattice_sevenLattice : IsModularLattice SevenLattice := inferInstance

/-- Distributivity fails on `SevenLattice` at the three middle atoms `a, b, c`. -/
theorem sevenLattice_not_distrib :
    SevenLattice.a ⊓ (SevenLattice.b ⊔ SevenLattice.c) ≠
      (SevenLattice.a ⊓ SevenLattice.b) ⊔ (SevenLattice.a ⊓ SevenLattice.c) := by
  simp only [SevenLattice.sup_eq, SevenLattice.inf_eq]; decide

/-- No distributive lattice structure on `SevenLattice` agrees with its lattice structure. -/
theorem not_isDistribLattice_sevenLattice :
    ¬ ∃ d : DistribLattice SevenLattice, d.toLattice = (inferInstance : Lattice SevenLattice) := by
  rintro ⟨d, hd⟩
  have heq := congrArg (fun L : Lattice SevenLattice ↦
    L.le (L.inf (L.sup .a .b) (L.sup .a .c)) (L.sup .a (L.inf .b .c))) hd
  exact absurd (heq ▸ d.le_sup_inf .a .b .c :
    ((SevenLattice.a ⊔ .b) ⊓ (.a ⊔ .c)) ≤ (.a ⊔ (.b ⊓ .c))) (by decide)

/-- In any distributive lattice, five elements satisfying the diamond meet and join relations
collapse the three middle elements below the lower node `f'`. -/
theorem no_distrib_sevenLattice_example1 {L' : Type*} [DistribLattice L']
    {f' a' b' c' d' : L'}
    (hab : a' ⊔ b' = d') (hbc : b' ⊔ c' = d') (hac : a' ⊔ c' = d')
    (hfab : a' ⊓ b' ≤ f') (hfac : a' ⊓ c' ≤ f') (hfbc : b' ⊓ c' ≤ f') :
    a' ≤ f' ∧ b' ≤ f' ∧ c' ≤ f' := by
  have step : ∀ p q r : L', p ⊔ r = d' → q ⊔ r = d' → p ⊓ q ≤ f' → p ⊓ r ≤ f' → p ≤ f' :=
    fun p q r hpr hqr hpq hpr_le ↦ by
      calc p = p ⊓ d' := (inf_eq_left.mpr (hpr ▸ le_sup_left)).symm
        _ = p ⊓ (q ⊔ r) := by rw [hqr]
        _ = (p ⊓ q) ⊔ (p ⊓ r) := inf_sup_left p q r
        _ ≤ f' := sup_le hpq hpr_le
  exact ⟨step a' b' c' hac hbc hfab hfac,
    step b' a' c' hbc hac (inf_comm b' a' ▸ hfab) hfbc,
    step c' a' b' (sup_comm b' c' ▸ hbc) hab (inf_comm c' a' ▸ hfac) (inf_comm c' b' ▸ hfbc)⟩

/-! ### 2. Subgroups of $S_4$ and the Pronormal Non-Normal $L$-Subgroup over `SevenLattice` -/

section Example1Subgroups

open Equiv Equiv.Perm

/-- The first dihedral Sylow $2$-subgroup `⟨(24), (1234)⟩` in 0-indexed `Equiv.Perm (Fin 4)`. -/
@[expose] def d4One : Subgroup (Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap 1 3, c[0, 1, 2, 3]}

/-- The second dihedral Sylow $2$-subgroup `⟨(12), (1324)⟩` in 0-indexed `Equiv.Perm (Fin 4)`. -/
@[expose] def d4Two : Subgroup (Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap 0 1, c[0, 2, 1, 3]}

/-- The third dihedral Sylow $2$-subgroup `⟨(23), (1342)⟩` in 0-indexed `Equiv.Perm (Fin 4)`. -/
@[expose] def d4Three : Subgroup (Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap 1 2, c[0, 2, 3, 1]}

/-- The Klein four-subgroup `{1, (12)(34), (13)(24), (14)(23)}` in 0-indexed
`Equiv.Perm (Fin 4)`. -/
@[expose] def kleinFour : Subgroup (Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3}

private lemma d4One_eq_carrier :
    (d4One : Set (Perm (Fin 4))) = {g : Perm (Fin 4) | ∀ i : Fin 4, g (i + 2) = g i + 2} := by
  let s : Perm (Fin 4) := Equiv.swap 1 3
  let r : Perm (Fin 4) := c[0, 1, 2, 3]
  let d4L : List (Perm (Fin 4)) := [1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s]
  have hdec : ∀ g : Perm (Fin 4),
      decide (∀ i : Fin 4, g (i + 2) = g i + 2) = decide (g ∈ d4L) := by decide
  refine Set.ext fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · let K : Subgroup (Perm (Fin 4)) :=
      { carrier := {x | ∀ i : Fin 4, x (i + 2) = x i + 2}
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {a b} ha hb i ↦ by
          simp only [Set.mem_ofPred_eq, mul_apply] at ha hb ⊢; rw [hb i, ha (b i)]
        inv_mem' := fun {a} ha i ↦ a.injective (by
          simp only [Set.mem_ofPred_eq] at ha
          calc a (a⁻¹ (i + 2)) = i + 2 := by rw [← mul_apply, mul_inv_cancel, one_apply]
            _ = a (a⁻¹ i + 2) := by rw [ha (a⁻¹ i), ← mul_apply, mul_inv_cancel, one_apply]) }
    exact ((Subgroup.closure_le K).mpr (by rintro x (rfl | rfl) i <;> fin_cases i <;> decide)) hg
  · have hg' : g ∈ d4L := of_decide_eq_true (hdec g ▸ decide_eq_true hg)
    have hr : r ∈ d4One := Subgroup.subset_closure (by simp [r])
    have hs : s ∈ d4One := Subgroup.subset_closure (by simp [s])
    simp only [d4L, List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [d4One.one_mem, hr, Subgroup.pow_mem d4One hr 2, Subgroup.pow_mem d4One hr 3, hs,
      Subgroup.mul_mem d4One hr hs, Subgroup.mul_mem d4One (Subgroup.pow_mem d4One hr 2) hs,
      Subgroup.mul_mem d4One (Subgroup.pow_mem d4One hr 3) hs]

/-- Membership characterization of `d4One`. -/
lemma mem_d4One_iff (g : Perm (Fin 4)) : g ∈ d4One ↔ ∀ i : Fin 4, g (i + 2) = g i + 2 := by
  change g ∈ (d4One : Set (Perm (Fin 4))) ↔ _; rw [d4One_eq_carrier]; rfl

/-- `d4Two` equals the conjugate of `d4One` by `c[0, 1, 2]`. -/
lemma d4Two_eq_conj : d4Two = Subgroup.conj (c[0, 1, 2] : Perm (Fin 4)) d4One := by
  refine le_antisymm ?_ ?_
  · rw [d4Two, Subgroup.closure_le]; rintro x (rfl | rfl) <;>
      simp only [SetLike.mem_coe, Subgroup.mem_conj_iff, mem_d4One_iff] <;> decide
  · rw [Subgroup.conj_le_iff_le_conj_inv, d4One, Subgroup.closure_le]
    have hs2 : Equiv.swap (0 : Fin 4) 1 ∈ d4Two := Subgroup.subset_closure (by simp)
    have hr2 : (c[0, 2, 1, 3] : Perm (Fin 4)) ∈ d4Two := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl) <;> simp only [SetLike.mem_coe, Subgroup.mem_conj_iff, inv_inv]
    · rw [show (c[0, 1, 2] : Perm (Fin 4)) * Equiv.swap 1 3 * c[0, 1, 2]⁻¹ =
        c[0, 2, 1, 3] ^ 2 * Equiv.swap 0 1 by decide]
      exact Subgroup.mul_mem d4Two (Subgroup.pow_mem d4Two hr2 2) hs2
    · rw [show (c[0, 1, 2] : Perm (Fin 4)) * c[0, 1, 2, 3] * c[0, 1, 2]⁻¹ =
        c[0, 2, 1, 3] ^ 3 by decide]; exact Subgroup.pow_mem d4Two hr2 3

/-- `d4Three` equals the conjugate of `d4One` by `(c[0, 1, 2])⁻¹`. -/
lemma d4Three_eq_conj : d4Three = Subgroup.conj (c[0, 1, 2] : Perm (Fin 4))⁻¹ d4One := by
  refine le_antisymm ?_ ?_
  · rw [d4Three, Subgroup.closure_le]; rintro x (rfl | rfl) <;>
      simp only [SetLike.mem_coe, Subgroup.mem_conj_iff, inv_inv, mem_d4One_iff] <;> decide
  · rw [Subgroup.conj_le_iff_le_conj_inv, inv_inv, d4One, Subgroup.closure_le]
    have hs3 : Equiv.swap (1 : Fin 4) 2 ∈ d4Three := Subgroup.subset_closure (by simp)
    have hr3 : (c[0, 2, 3, 1] : Perm (Fin 4)) ∈ d4Three := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl) <;> simp only [SetLike.mem_coe, Subgroup.mem_conj_iff]
    · rw [show (c[0, 1, 2] : Perm (Fin 4))⁻¹ * Equiv.swap 1 3 * c[0, 1, 2] =
        c[0, 2, 3, 1] ^ 2 * Equiv.swap 1 2 by decide]
      exact Subgroup.mul_mem d4Three (Subgroup.pow_mem d4Three hr3 2) hs3
    · rw [show (c[0, 1, 2] : Perm (Fin 4))⁻¹ * c[0, 1, 2, 3] * c[0, 1, 2] =
        c[0, 2, 3, 1] ^ 3 by decide]; exact Subgroup.pow_mem d4Three hr3 3

/-- Membership characterization of `d4Two` via conjugation to `d4One`. -/
lemma mem_d4Two_iff (g : Perm (Fin 4)) :
    g ∈ d4Two ↔ ∀ i : Fin 4,
      ((c[0, 1, 2] : Perm (Fin 4))⁻¹ * g * (c[0, 1, 2] : Perm (Fin 4))) (i + 2) =
      ((c[0, 1, 2] : Perm (Fin 4))⁻¹ * g * (c[0, 1, 2] : Perm (Fin 4))) i + 2 := by
  rw [d4Two_eq_conj, Subgroup.mem_conj_iff, mem_d4One_iff]

/-- Membership characterization of `d4Three` via conjugation to `d4One`. -/
lemma mem_d4Three_iff (g : Perm (Fin 4)) :
    g ∈ d4Three ↔ ∀ i : Fin 4,
      ((c[0, 1, 2] : Perm (Fin 4)) * g * (c[0, 1, 2] : Perm (Fin 4))⁻¹) (i + 2) =
      ((c[0, 1, 2] : Perm (Fin 4)) * g * (c[0, 1, 2] : Perm (Fin 4))⁻¹) i + 2 := by
  rw [d4Three_eq_conj, Subgroup.mem_conj_iff, inv_inv, mem_d4One_iff]

private def isD4One (g : Perm (Fin 4)) : Bool := decide (∀ i : Fin 4, g (i + 2) = g i + 2)
private def isD4Two (g : Perm (Fin 4)) : Bool :=
  isD4One ((c[0, 1, 2] : Perm (Fin 4))⁻¹ * g * (c[0, 1, 2] : Perm (Fin 4)))
private def isD4Three (g : Perm (Fin 4)) : Bool :=
  isD4One ((c[0, 1, 2] : Perm (Fin 4)) * g * (c[0, 1, 2] : Perm (Fin 4))⁻¹)

private lemma isD4One_eq_true_iff (g : Perm (Fin 4)) : isD4One g = true ↔ g ∈ d4One := by
  simp only [isD4One, mem_d4One_iff, decide_eq_true_eq]
private lemma isD4Two_eq_true_iff (g : Perm (Fin 4)) : isD4Two g = true ↔ g ∈ d4Two := by
  simp only [isD4Two, isD4One, mem_d4Two_iff, decide_eq_true_eq]
private lemma isD4Three_eq_true_iff (g : Perm (Fin 4)) : isD4Three g = true ↔ g ∈ d4Three := by
  simp only [isD4Three, isD4One, mem_d4Three_iff, decide_eq_true_eq]

private def isKleinFour (g : Perm (Fin 4)) : Bool :=
  g == 1 || g == Equiv.swap 0 1 * Equiv.swap 2 3 ||
    g == Equiv.swap 0 2 * Equiv.swap 1 3 || g == Equiv.swap 0 3 * Equiv.swap 1 2

/-- Explicit four-element membership characterization of `kleinFour`. -/
lemma mem_kleinFour_iff (g : Perm (Fin 4)) :
    g ∈ kleinFour ↔
      g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        g = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ g = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  let V : Subgroup (Perm (Fin 4)) :=
    { carrier := {x | x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> decide
      inv_mem' := by rintro x (rfl | rfl | rfl | rfl) <;> decide }
  have hklein : kleinFour = V := le_antisymm ((Subgroup.closure_le _).mpr <| by
      rintro x (rfl | rfl) <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))])
    (by rintro x (rfl | rfl | rfl | rfl)
        exacts [Subgroup.one_mem _, Subgroup.subset_closure (by simp),
          Subgroup.subset_closure (by simp), by
          rw [show Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 =
              (Equiv.swap 0 1 * Equiv.swap 2 3) * (Equiv.swap 0 2 * Equiv.swap 1 3) by decide]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))])
  rw [hklein]; rfl

private lemma isKleinFour_eq_true_iff (g : Perm (Fin 4)) :
    isKleinFour g = true ↔ g ∈ kleinFour := by
  simp [isKleinFour, mem_kleinFour_iff, or_assoc]

/-- `kleinFour` is normal in `Equiv.Perm (Fin 4)`. -/
lemma kleinFour_normal : kleinFour.Normal := by
  have hc : ∀ g n : Perm (Fin 4), isKleinFour n = true → isKleinFour (g * n * g⁻¹) = true := by
    decide
  exact ⟨fun n hn g ↦ (isKleinFour_eq_true_iff _).mp (hc g n ((isKleinFour_eq_true_iff n).mpr hn))⟩

/-- `kleinFour` is contained in `d4One`. -/
lemma kleinFour_le_d4One : kleinFour ≤ d4One := by
  rw [kleinFour, Subgroup.closure_le]
  rintro x (rfl | rfl) <;> exact (mem_d4One_iff _).mpr (by decide)

/-- `kleinFour` is contained in `d4Two`. -/
lemma kleinFour_le_d4Two : kleinFour ≤ d4Two := by
  let _ := kleinFour_normal
  rw [d4Two_eq_conj, ← Subgroup.conj_eq_self_of_normal (c[0, 1, 2] : Perm (Fin 4)) kleinFour]
  exact Subgroup.conj_mono kleinFour_le_d4One

/-- `kleinFour` is contained in `d4Three`. -/
lemma kleinFour_le_d4Three : kleinFour ≤ d4Three := by
  let _ := kleinFour_normal
  rw [d4Three_eq_conj, ← Subgroup.conj_eq_self_of_normal (c[0, 1, 2] : Perm (Fin 4))⁻¹ kleinFour]
  exact Subgroup.conj_mono kleinFour_le_d4One

/-- `d4One` is a maximal subgroup (`IsCoatom`) of `Equiv.Perm (Fin 4)`. -/
lemma d4One_isCoatom : IsCoatom d4One :=
  Subgroup.isCoatom_of_index_prime (Subgroup.permFinFour_dihedral_witness.2.1 ▸ by decide)

private lemma isCoatom_conj {G : Type*} [Group G] (x : G) {H : Subgroup G}
    (hH : IsCoatom H) : IsCoatom (Subgroup.conj x H) := by
  refine ⟨fun htop ↦ hH.1 ?_, fun K hlt ↦ ?_⟩
  · simpa [Subgroup.conj_eq_self_of_normal] using congrArg (Subgroup.conj x⁻¹) htop
  · have hlt' : H < Subgroup.conj x⁻¹ K := lt_of_le_of_ne
      (by simpa using Subgroup.conj_mono (x := x⁻¹) hlt.le)
      fun hEq ↦ hlt.ne (by simpa using congrArg (Subgroup.conj x) hEq)
    simpa using congrArg (Subgroup.conj x) (hH.2 _ hlt')

/-- `d4Two` is a maximal subgroup (`IsCoatom`) of `Equiv.Perm (Fin 4)`. -/
lemma d4Two_isCoatom : IsCoatom d4Two := d4Two_eq_conj ▸ isCoatom_conj c[0, 1, 2] d4One_isCoatom
/-- `d4Three` is a maximal subgroup (`IsCoatom`) of `Equiv.Perm (Fin 4)`. -/
lemma d4Three_isCoatom : IsCoatom d4Three :=
  d4Three_eq_conj ▸ isCoatom_conj (c[0, 1, 2] : Perm (Fin 4))⁻¹ d4One_isCoatom

/-- `d4One` is not normal in `Equiv.Perm (Fin 4)`. -/
lemma d4One_not_normal : ¬ d4One.Normal := Subgroup.permFinFour_dihedral_witness.2.2.2

private lemma not_normal_conj {G : Type*} [Group G] (x : G) {H : Subgroup G}
    (hnot : ¬ H.Normal) : ¬ (Subgroup.conj x H).Normal := fun hN ↦ hnot ⟨fun n hn g ↦ by
  have h1 := hN.conj_mem (x * n * x⁻¹) (Subgroup.conj_mem_conj hn) (x * g * x⁻¹)
  rw [Subgroup.mem_conj_iff] at h1
  rwa [show x⁻¹ * (x * g * x⁻¹ * (x * n * x⁻¹) * (x * g * x⁻¹)⁻¹) * x = g * n * g⁻¹ by group] at h1⟩

/-- `d4Two` is not normal in `Equiv.Perm (Fin 4)`. -/
lemma d4Two_not_normal : ¬ d4Two.Normal :=
  d4Two_eq_conj ▸ not_normal_conj c[0, 1, 2] d4One_not_normal
/-- `d4Three` is not normal in `Equiv.Perm (Fin 4)`. -/
lemma d4Three_not_normal : ¬ d4Three.Normal :=
  d4Three_eq_conj ▸ not_normal_conj (c[0, 1, 2] : Perm (Fin 4))⁻¹ d4One_not_normal

private lemma normalizer_eq_self_of_isCoatom_not_normal {G : Type*} [Group G]
    {H : Subgroup G} (hmax : IsCoatom H) (hnot : ¬ H.Normal) :
    Subgroup.normalizer (H : Set G) = H :=
  (hmax.le_iff.mp Subgroup.le_normalizer).elim
    (fun h ↦ absurd (Subgroup.normalizer_eq_top_iff.mp h) hnot) id

/-- `d4One` is self-normalizing in `Equiv.Perm (Fin 4)`. -/
lemma d4One_normalizer : Subgroup.normalizer (d4One : Set (Perm (Fin 4))) = d4One :=
  normalizer_eq_self_of_isCoatom_not_normal d4One_isCoatom d4One_not_normal
/-- `d4Two` is self-normalizing in `Equiv.Perm (Fin 4)`. -/
lemma d4Two_normalizer : Subgroup.normalizer (d4Two : Set (Perm (Fin 4))) = d4Two :=
  normalizer_eq_self_of_isCoatom_not_normal d4Two_isCoatom d4Two_not_normal
/-- `d4Three` is self-normalizing in `Equiv.Perm (Fin 4)`. -/
lemma d4Three_normalizer : Subgroup.normalizer (d4Three : Set (Perm (Fin 4))) = d4Three :=
  normalizer_eq_self_of_isCoatom_not_normal d4Three_isCoatom d4Three_not_normal

private lemma inf_eq_klein_of_bool {H₁ H₂ : Subgroup (Perm (Fin 4))} {f₁ f₂ : Perm (Fin 4) → Bool}
    (hf1 : ∀ g, f₁ g = true ↔ g ∈ H₁) (hf2 : ∀ g, f₂ g = true ↔ g ∈ H₂)
    (hb : ∀ g, (f₁ g && f₂ g) = isKleinFour g) : H₁ ⊓ H₂ = kleinFour := by
  ext g; simp only [Subgroup.mem_inf, ← hf1, ← hf2, ← isKleinFour_eq_true_iff, ← Bool.and_eq_true,
    hb g]

/-- `d4One ⊓ d4Two = kleinFour`. -/
lemma d4One_inf_d4Two : d4One ⊓ d4Two = kleinFour :=
  inf_eq_klein_of_bool isD4One_eq_true_iff isD4Two_eq_true_iff (by decide)
/-- `d4Two ⊓ d4Three = kleinFour`. -/
lemma d4Two_inf_d4Three : d4Two ⊓ d4Three = kleinFour :=
  inf_eq_klein_of_bool isD4Two_eq_true_iff isD4Three_eq_true_iff (by decide)
/-- `d4One ⊓ d4Three = kleinFour`. -/
lemma d4One_inf_d4Three : d4One ⊓ d4Three = kleinFour :=
  inf_eq_klein_of_bool isD4One_eq_true_iff isD4Three_eq_true_iff (by decide)

/-- `d4One ⊔ d4Two = ⊤`. -/
lemma d4One_sup_d4Two : d4One ⊔ d4Two = ⊤ :=
  d4One_isCoatom.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦
    absurd ((mem_d4One_iff _).mp ((le_sup_right.trans hEq.symm.le)
      (Subgroup.subset_closure (by simp) : Equiv.swap 0 1 ∈ d4Two)) 0) (by decide))

/-! #### The $L$-Subgroups $\mu$ and $\eta$ on $S_4$ over `SevenLattice` -/

private def example1MuFun (x : Perm (Fin 4)) : SevenLattice := if isKleinFour x then .u else .d

private def example1EtaFun (x : Perm (Fin 4)) : SevenLattice :=
  if x = 1 then .u else if isKleinFour x then .d else if isD4One x then .a
  else if isD4Two x then .b else if isD4Three x then .c else .f

private lemma example1EtaFun_level_a_iff (x : Perm (Fin 4)) :
    SevenLattice.a ≤ example1EtaFun x ↔ x ∈ d4One := by
  have h : ∀ g, decide (SevenLattice.a ≤ example1EtaFun g) = isD4One g := by decide
  rw [← isD4One_eq_true_iff, ← h x, decide_eq_true_eq]
private lemma example1EtaFun_level_b_iff (x : Perm (Fin 4)) :
    SevenLattice.b ≤ example1EtaFun x ↔ x ∈ d4Two := by
  have h : ∀ g, decide (SevenLattice.b ≤ example1EtaFun g) = isD4Two g := by decide
  rw [← isD4Two_eq_true_iff, ← h x, decide_eq_true_eq]
private lemma example1EtaFun_level_c_iff (x : Perm (Fin 4)) :
    SevenLattice.c ≤ example1EtaFun x ↔ x ∈ d4Three := by
  have h : ∀ g, decide (SevenLattice.c ≤ example1EtaFun g) = isD4Three g := by decide
  rw [← isD4Three_eq_true_iff, ← h x, decide_eq_true_eq]
private lemma example1EtaFun_level_d_iff (x : Perm (Fin 4)) :
    SevenLattice.d ≤ example1EtaFun x ↔ x ∈ kleinFour := by
  have h : ∀ g, decide (SevenLattice.d ≤ example1EtaFun g) = isKleinFour g := by decide
  rw [← isKleinFour_eq_true_iff, ← h x, decide_eq_true_eq]

private lemma example1EtaFun_level_eq (t : SevenLattice) :
    ∃ K : Subgroup (Perm (Fin 4)), (K : Set (Perm (Fin 4))) = LSubset.level example1EtaFun t :=
  match t with
  | .l | .f => ⟨⊤, Set.ext fun x ↦ by
      simp only [SetLike.mem_coe, Subgroup.mem_top, LSubset.mem_level_iff, example1EtaFun, true_iff]
      split_ifs <;> decide⟩
  | .a => ⟨d4One, Set.ext fun x ↦ (example1EtaFun_level_a_iff x).symm⟩
  | .b => ⟨d4Two, Set.ext fun x ↦ (example1EtaFun_level_b_iff x).symm⟩
  | .c => ⟨d4Three, Set.ext fun x ↦ (example1EtaFun_level_c_iff x).symm⟩
  | .d => ⟨kleinFour, Set.ext fun x ↦ (example1EtaFun_level_d_iff x).symm⟩
  | .u => ⟨⊥, Set.ext fun x ↦ by
      simp only [SetLike.mem_coe, Subgroup.mem_bot, LSubset.mem_level_iff, example1EtaFun]
      by_cases h1 : x = 1; · subst h1; simp
      · simp only [h1, ↓reduceIte, false_iff]; split_ifs <;> decide⟩

private lemma example1Mu_isLSubgroup : IsLSubgroup example1MuFun := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;> simp only [example1MuFun]
  · cases hx : isKleinFour x <;> cases hy : isKleinFour y <;> try
      (simp only [Bool.false_eq_true, ↓reduceIte]; cases isKleinFour (x * y) <;> decide)
    rw [(isKleinFour_eq_true_iff _).mpr (kleinFour.mul_mem
      ((isKleinFour_eq_true_iff _).mp hx) ((isKleinFour_eq_true_iff _).mp hy))]
    simp only [↓reduceIte]; decide
  · rw [show isKleinFour x⁻¹ = isKleinFour x from
      Bool.eq_iff_iff.mpr (by simp only [isKleinFour_eq_true_iff, Subgroup.inv_mem_iff])]

private lemma example1Eta_isLSubgroup : IsLSubgroup example1EtaFun :=
  isLSubgroup_iff_forall_nonempty_level.mpr fun t _ ↦ example1EtaFun_level_eq t

/-- The parent $L$-subgroup $\mu$ on `Equiv.Perm (Fin 4)` over `SevenLattice`. -/
def example1Mu : LSubgroup (Perm (Fin 4)) SevenLattice where
  memGrade := example1MuFun; min_le_mul' := example1Mu_isLSubgroup.1
  apply_inv' := example1Mu_isLSubgroup.2

/-- The pronormal non-normal $L$-subgroup $\eta$ of `example1Mu` over `SevenLattice`. -/
def example1Eta : LSubgroup (Perm (Fin 4)) SevenLattice where
  memGrade := example1EtaFun; min_le_mul' := example1Eta_isLSubgroup.1
  apply_inv' := example1Eta_isLSubgroup.2

/-- Pointwise evaluation of `example1Mu` on `kleinFour` and its complement. -/
theorem example1Mu_apply (x : Perm (Fin 4)) :
    (x ∈ kleinFour → example1Mu x = .u) ∧ (x ∉ kleinFour → example1Mu x = .d) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> change example1MuFun x = _ <;> simp only [example1MuFun]
  · simp [(isKleinFour_eq_true_iff x).mpr hx]
  · simp [Bool.eq_false_iff.mpr fun h ↦ hx ((isKleinFour_eq_true_iff x).mp h)]

/-- Pointwise piecewise characterization of `example1Eta`. -/
theorem example1Eta_apply (x : Perm (Fin 4)) :
    (x = 1 → example1Eta x = .u) ∧ (x ∈ kleinFour → x ≠ 1 → example1Eta x = .d) ∧
      (x ∈ d4One → x ∉ kleinFour → example1Eta x = .a) ∧
      (x ∈ d4Two → x ∉ kleinFour → example1Eta x = .b) ∧
      (x ∈ d4Three → x ∉ kleinFour → example1Eta x = .c) ∧
      (x ∉ d4One → x ∉ d4Two → x ∉ d4Three → example1Eta x = .f) := by
  have hk : x ∉ kleinFour → isKleinFour x = false :=
    fun hv ↦ Bool.eq_false_iff.mpr fun h ↦ hv ((isKleinFour_eq_true_iff x).mp h)
  have hd1 : x ∉ d4One → isD4One x = false :=
    fun h ↦ Bool.eq_false_iff.mpr fun ht ↦ h ((isD4One_eq_true_iff x).mp ht)
  have hd2 : x ∉ d4Two → isD4Two x = false :=
    fun h ↦ Bool.eq_false_iff.mpr fun ht ↦ h ((isD4Two_eq_true_iff x).mp ht)
  have hd3 : x ∉ d4Three → isD4Three x = false :=
    fun h ↦ Bool.eq_false_iff.mpr fun ht ↦ h ((isD4Three_eq_true_iff x).mp ht)
  refine ⟨fun h ↦ by subst h; simp [example1Eta, example1EtaFun],
    fun hv h1 ↦ by simp [example1Eta, example1EtaFun, h1, (isKleinFour_eq_true_iff x).mpr hv],
    fun hx hv ↦ by simp [example1Eta, example1EtaFun,
      (show x ≠ 1 from fun h ↦ hv (h ▸ kleinFour.one_mem)), hk hv, (isD4One_eq_true_iff x).mpr hx],
    fun hx hv ↦ by simp [example1Eta, example1EtaFun,
      (show x ≠ 1 from fun h ↦ hv (h ▸ kleinFour.one_mem)), hk hv,
      hd1 fun h ↦ hv (d4One_inf_d4Two ▸ ⟨h, hx⟩), (isD4Two_eq_true_iff x).mpr hx],
    fun hx hv ↦ by simp [example1Eta, example1EtaFun,
      (show x ≠ 1 from fun h ↦ hv (h ▸ kleinFour.one_mem)), hk hv,
      hd1 fun h ↦ hv (d4One_inf_d4Three ▸ ⟨h, hx⟩), hd2 fun h ↦ hv (d4Two_inf_d4Three ▸ ⟨h, hx⟩),
      (isD4Three_eq_true_iff x).mpr hx],
    fun h1 h2 h3 ↦ by simp [example1Eta, example1EtaFun,
      (show x ≠ 1 from fun h ↦ h1 (h ▸ d4One.one_mem)), hk fun h ↦ h1 (kleinFour_le_d4One h),
      hd1 h1, hd2 h2, hd3 h3]⟩

/-- `example1Eta` is contained in `example1Mu`. -/
theorem example1Eta_le_mu : example1Eta ≤ example1Mu := fun x ↦ by
  change example1EtaFun x ≤ example1MuFun x; simp only [example1EtaFun, example1MuFun]
  by_cases h1 : x = 1
  · subst h1; simp [(isKleinFour_eq_true_iff 1).mpr kleinFour.one_mem]
  · simp only [h1, ↓reduceIte]; split_ifs <;> decide

/-- Explicit piecewise formula for `example1Eta.conjPt .d c[0, 1, 2]`. -/
theorem example1Eta_conj_c012 (x : Perm (Fin 4)) :
    (x ∈ kleinFour → example1Eta.conjPt .d c[0, 1, 2] x = .d) ∧
      (x ∈ d4Three → x ∉ kleinFour → example1Eta.conjPt .d c[0, 1, 2] x = .a) ∧
      (x ∈ d4One → x ∉ kleinFour → example1Eta.conjPt .d c[0, 1, 2] x = .b) ∧
      (x ∈ d4Two → x ∉ kleinFour → example1Eta.conjPt .d c[0, 1, 2] x = .c) ∧
      (x ∉ d4One → x ∉ d4Two → x ∉ d4Three → example1Eta.conjPt .d c[0, 1, 2] x = .f) := by
  let _ := kleinFour_normal
  have h1 : ∀ y : Perm (Fin 4),
      ((c[0, 1, 2] : Perm (Fin 4)) * y * (c[0, 1, 2] : Perm (Fin 4))⁻¹ = 1 ↔ y = 1) := fun y ↦
    ⟨fun h ↦ by calc y = c[0, 1, 2]⁻¹ * (c[0, 1, 2] * y * c[0, 1, 2]⁻¹) * c[0, 1, 2] := by group
      _ = 1 := by rw [h]; group, fun h ↦ by subst h; group⟩
  have hv : (c[0, 1, 2] : Perm (Fin 4)) * x * c[0, 1, 2]⁻¹ ∈ kleinFour ↔ x ∈ kleinFour := by
    have hc := Subgroup.mem_conj_iff (x := (c[0, 1, 2] : Perm (Fin 4))⁻¹)
      (g := x) (H := kleinFour)
    rw [Subgroup.conj_eq_self_of_normal, inv_inv] at hc; exact hc.symm
  have hb : ∀ g : Perm (Fin 4),
      (isD4One (c[0, 1, 2] * g * (c[0, 1, 2] : Perm (Fin 4))⁻¹) = isD4Three g ∧
       isD4Two (c[0, 1, 2] * g * (c[0, 1, 2] : Perm (Fin 4))⁻¹) = isD4One g ∧
       isD4Three (c[0, 1, 2] * g * (c[0, 1, 2] : Perm (Fin 4))⁻¹) = isD4Two g) := by decide
  have hd1 : (c[0, 1, 2] : Perm (Fin 4)) * x * c[0, 1, 2]⁻¹ ∈ d4One ↔ x ∈ d4Three := by
    rw [← isD4One_eq_true_iff, ← isD4Three_eq_true_iff, (hb x).1]
  have hd2 : (c[0, 1, 2] : Perm (Fin 4)) * x * c[0, 1, 2]⁻¹ ∈ d4Two ↔ x ∈ d4One := by
    rw [← isD4Two_eq_true_iff, ← isD4One_eq_true_iff, (hb x).2.1]
  have hd3 : (c[0, 1, 2] : Perm (Fin 4)) * x * c[0, 1, 2]⁻¹ ∈ d4Three ↔ x ∈ d4Two := by
    rw [← isD4Three_eq_true_iff, ← isD4Two_eq_true_iff, (hb x).2.2]
  refine ⟨fun hx ↦ ?_, fun hx hxv ↦ ?_, fun hx hxv ↦ ?_, fun hx hxv ↦ ?_, fun h1x h2x h3x ↦ ?_⟩
  · rw [LSubgroup.conjPt_apply]; by_cases hx1 : x = 1
    · subst hx1; rw [(h1 1).mpr rfl, (example1Eta_apply 1).1 rfl]; decide
    · rw [(example1Eta_apply _).2.1 (hv.mpr hx) (fun h ↦ hx1 ((h1 x).mp h))]; decide
  · rw [LSubgroup.conjPt_apply, (example1Eta_apply _).2.2.1 (hd1.mpr hx) (hv.not.mpr hxv)]; decide
  · rw [LSubgroup.conjPt_apply, (example1Eta_apply _).2.2.2.1 (hd2.mpr hx) (hv.not.mpr hxv)]
    decide
  · rw [LSubgroup.conjPt_apply, (example1Eta_apply _).2.2.2.2.1 (hd3.mpr hx) (hv.not.mpr hxv)]
    decide
  · rw [LSubgroup.conjPt_apply, (example1Eta_apply _).2.2.2.2.2 (hd1.not.mpr h3x)
      (hd2.not.mpr h1x) (hd3.not.mpr h2x)]; decide

/-- The $L$-subgroup join `example1Eta ⊔ example1Eta.conjPt .d c[0, 1, 2]` takes `.u` at `1`
and `.d` everywhere else, hence contains the $L$-point `.d_{c[0, 1, 2]}`. -/
theorem example1Eta_sup_conj_c012 :
    (example1Eta ⊔ example1Eta.conjPt .d c[0, 1, 2]) 1 = .u ∧
      (∀ x : Perm (Fin 4), x ≠ 1 → (example1Eta ⊔ example1Eta.conjPt .d c[0, 1, 2]) x = .d) ∧
      SevenLattice.d ≤ (example1Eta ⊔ example1Eta.conjPt .d c[0, 1, 2]) c[0, 1, 2] := by
  let Ufun : Perm (Fin 4) → SevenLattice := fun x ↦ if x == 1 then .u else .d
  have hU_isLSub : IsLSubgroup Ufun := ⟨fun x y ↦ by
    simp only [Ufun]; cases hx : (x == 1) <;> cases hy : (y == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases (x * y == 1) <;> decide
    · rw [beq_iff_eq] at hy; subst hy
      simp only [mul_one, hx, Bool.false_eq_true, ↓reduceIte]; decide
    · rw [beq_iff_eq] at hx; subst hx
      simp only [one_mul, hy, Bool.false_eq_true, ↓reduceIte]; decide
    · rw [beq_iff_eq] at hx hy; subst hx hy; decide,
    fun x ↦ by simp only [Ufun, show (x⁻¹ == 1) = (x == 1) from Bool.eq_iff_iff.mpr (by simp)]⟩
  let U := LSubgroup.ofIsLSubgroup hU_isLSub
  let θ := example1Eta ⊔ example1Eta.conjPt .d c[0, 1, 2]
  have hθ_le : θ ≤ U := sup_le (fun x ↦ by
    rw [LSubgroup.coe_ofIsLSubgroup]; dsimp only [Ufun]; by_cases hx1 : x = 1
    · subst hx1; simp [(example1Eta_apply 1).1 rfl]
    · simp only [beq_false_of_ne hx1, Bool.false_eq_true, ↓reduceIte]
      by_cases hxv : x ∈ kleinFour
      · rw [(example1Eta_apply x).2.1 hxv hx1]
      · exact ((example1Mu_apply x).2 hxv) ▸ example1Eta_le_mu x)
    (fun x ↦ by
      rw [LSubgroup.coe_ofIsLSubgroup]; dsimp only [Ufun]
      have hle := LSubgroup.conjPt_apply_le_left example1Eta .d c[0, 1, 2] x
      cases (x == 1) <;> [exact hle; exact hle.trans (by decide)])
  have hu1 : (SevenLattice.u : SevenLattice) ≤ θ 1 :=
    (example1Eta_apply 1).1 rfl ▸ (le_sup_left : example1Eta ≤ θ) 1
  have hd1 : (SevenLattice.d : SevenLattice) ≤ θ 1 := le_trans (by decide) hu1
  have hkv : ∀ {g : Perm (Fin 4)}, g ∈ kleinFour → g ∈ θ.levelSubgroup .d hd1 := fun {g} hg ↦ by
    by_cases hg1 : g = 1
    · subst hg1; exact hd1
    · exact le_trans (by rw [← (example1Eta_apply g).2.1 hg hg1])
        ((le_sup_left : example1Eta ≤ θ) g)
  have hd1_le : d4One ≤ θ.levelSubgroup .d hd1 := fun g hg ↦ by
    by_cases hgv : g ∈ kleinFour; · exact hkv hgv
    · exact le_trans (by decide : (SevenLattice.d : SevenLattice) ≤ .a ⊔ .b) (sup_le
        (le_trans (by rw [← (example1Eta_apply g).2.2.1 hg hgv])
          ((le_sup_left : example1Eta ≤ θ) g))
        (le_trans (by rw [← (example1Eta_conj_c012 g).2.2.1 hg hgv])
          ((le_sup_right : example1Eta.conjPt .d c[0, 1, 2] ≤ θ) g)))
  have hd2_le : d4Two ≤ θ.levelSubgroup .d hd1 := fun g hg ↦ by
    by_cases hgv : g ∈ kleinFour; · exact hkv hgv
    · exact le_trans (by decide : (SevenLattice.d : SevenLattice) ≤ .b ⊔ .c) (sup_le
        (le_trans (by rw [← (example1Eta_apply g).2.2.2.1 hg hgv])
          ((le_sup_left : example1Eta ≤ θ) g))
        (le_trans (by rw [← (example1Eta_conj_c012 g).2.2.2.1 hg hgv])
          ((le_sup_right : example1Eta.conjPt .d c[0, 1, 2] ≤ θ) g)))
  have htop_le : ⊤ ≤ θ.levelSubgroup .d hd1 := d4One_sup_d4Two ▸ sup_le hd1_le hd2_le
  have h1 : θ 1 = .u := le_antisymm (by
    have hlex := hθ_le 1; rw [LSubgroup.coe_ofIsLSubgroup] at hlex; simpa [Ufun] using hlex) hu1
  have hne1 : ∀ x : Perm (Fin 4), x ≠ 1 → θ x = .d := fun x hx1 ↦ le_antisymm (by
    have hlex := hθ_le x; rw [LSubgroup.coe_ofIsLSubgroup] at hlex; dsimp only [Ufun] at hlex
    simpa [beq_false_of_ne hx1] using hlex) (htop_le (Subgroup.mem_top x))
  exact ⟨h1, hne1, by rw [hne1 c[0, 1, 2] (by decide)]⟩

private lemma example1Eta_conjPt_kleinFour_eq {p : Perm (Fin 4)} (hp : p ∈ kleinFour) :
    example1Eta.conjPt .u p = example1Eta := by
  ext x; rw [LSubgroup.conjPt_apply, ← SevenLattice.top_eq, top_inf_eq]
  have h1 : p * x * p⁻¹ = 1 ↔ x = 1 :=
    ⟨fun h ↦ by calc x = p⁻¹ * (p * x * p⁻¹) * p := by group
      _ = 1 := by rw [h]; group, fun h ↦ by subst h; group⟩
  have hmem : ∀ {H : Subgroup (Perm (Fin 4))}, p ∈ H → (p * x * p⁻¹ ∈ H ↔ x ∈ H) :=
    fun {H} hpH ↦ ⟨fun h ↦ by
      simpa [mul_assoc] using H.mul_mem' (H.mul_mem' (H.inv_mem' hpH) h) hpH,
      fun h ↦ H.mul_mem' (H.mul_mem' hpH h) (H.inv_mem' hpH)⟩
  have hv := hmem hp; have hd1 := hmem (kleinFour_le_d4One hp)
  have hd2 := hmem (kleinFour_le_d4Two hp); have hd3 := hmem (kleinFour_le_d4Three hp)
  by_cases hx1 : x = 1
  · rw [(example1Eta_apply _).1 (h1.mpr hx1), (example1Eta_apply x).1 hx1]
  · by_cases hxv : x ∈ kleinFour
    · rw [(example1Eta_apply _).2.1 (hv.mpr hxv) (h1.not.mpr hx1),
        (example1Eta_apply x).2.1 hxv hx1]
    · by_cases hxd1 : x ∈ d4One
      · rw [(example1Eta_apply _).2.2.1 (hd1.mpr hxd1) (hv.not.mpr hxv),
          (example1Eta_apply x).2.2.1 hxd1 hxv]
      · by_cases hxd2 : x ∈ d4Two
        · rw [(example1Eta_apply _).2.2.2.1 (hd2.mpr hxd2) (hv.not.mpr hxv),
            (example1Eta_apply x).2.2.2.1 hxd2 hxv]
        · by_cases hxd3 : x ∈ d4Three
          · rw [(example1Eta_apply _).2.2.2.2.1 (hd3.mpr hxd3) (hv.not.mpr hxv),
              (example1Eta_apply x).2.2.2.2.1 hxd3 hxv]
          · rw [(example1Eta_apply _).2.2.2.2.2 (hd1.not.mpr hxd1) (hd2.not.mpr hxd2)
              (hd3.not.mpr hxd3), (example1Eta_apply x).2.2.2.2.2 hxd1 hxd2 hxd3]

/-- Behavior of `example1Eta` under conjugation by `u_p` for `p = Equiv.swap 0 1 * Equiv.swap 2 3`.
-/
theorem example1Eta_u_swap :
    let p : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    example1Eta.conjPt .u p = example1Eta ∧ example1Eta ⊔ example1Eta.conjPt .u p = example1Eta ∧
      ¬ (SevenLattice.u ≤ (example1Eta ⊔ example1Eta.conjPt .u p) p) ∧
      SevenLattice.u ≤ (example1Eta ⊔ example1Eta.conjPt .u p) 1 ∧
      example1Eta.conjPt .u 1 = example1Eta.conjPt .u p := by
  intro p
  have hp_klein : p ∈ kleinFour := (mem_kleinFour_iff p).mpr (Or.inr (Or.inl rfl))
  have hc : example1Eta.conjPt .u p = example1Eta := example1Eta_conjPt_kleinFour_eq hp_klein
  have hs : example1Eta ⊔ example1Eta.conjPt .u p = example1Eta := by rw [hc, sup_idem]
  refine ⟨hc, hs, ?_, by rw [hs, (example1Eta_apply 1).1 rfl],
    by rw [hc, ← SevenLattice.top_eq, LSubgroup.conjPt_top_one]⟩
  rw [hs, (example1Eta_apply p).2.1 hp_klein (by decide)]; decide

private lemma example1Eta_conjPt_self_le_sup {H : Subgroup (Perm (Fin 4))}
    (hH_coatom : IsCoatom H) (hH_norm : Subgroup.normalizer (H : Set (Perm (Fin 4))) = H)
    {lvl : SevenLattice} (hlvlH : ∀ g ∈ H, lvl ≤ example1Eta g) (x : Perm (Fin 4)) :
    lvl ≤ (example1Eta ⊔ example1Eta.conjPt lvl x) x := by
  by_cases hxH : x ∈ H
  · exact (hlvlH x hxH).trans
      ((le_sup_left : example1Eta ≤ example1Eta ⊔ example1Eta.conjPt lvl x) x)
  · let θ := example1Eta ⊔ example1Eta.conjPt lvl x
    have hlvl1 : lvl ≤ θ 1 := (hlvlH 1 H.one_mem).trans ((le_sup_left : example1Eta ≤ θ) 1)
    have hH_le : H ≤ θ.levelSubgroup lvl hlvl1 := fun g hg ↦
      (hlvlH g hg).trans ((le_sup_left : example1Eta ≤ θ) g)
    have hconjH_le : Subgroup.conj x⁻¹ H ≤ θ.levelSubgroup lvl hlvl1 := fun g hg ↦ by
      rw [Subgroup.mem_conj_iff, inv_inv] at hg
      exact (by rw [LSubgroup.conjPt_apply]; exact le_inf le_rfl (hlvlH _ hg) :
        lvl ≤ example1Eta.conjPt lvl x g).trans ((le_sup_right : example1Eta.conjPt lvl x ≤ θ) g)
    have hnot_le : ¬ Subgroup.conj x⁻¹ H ≤ H := fun hle ↦ by
      rcases hH_coatom.le_iff.mp (by simpa using Subgroup.conj_mono (x := x) hle) with hTop | hEq
      · exact hH_coatom.1 (by
          simpa [Subgroup.conj_eq_self_of_normal] using congrArg (Subgroup.conj x⁻¹) hTop)
      · exact hxH (hH_norm ▸ Subgroup.mem_normalizer_iff_conj_eq.mpr hEq)
    have htop : H ⊔ Subgroup.conj x⁻¹ H = ⊤ := hH_coatom.2 _
      (lt_of_le_of_ne le_sup_left fun hEq ↦ hnot_le (le_sup_right.trans hEq.symm.le))
    exact (htop ▸ sup_le hH_le hconjH_le) (Subgroup.mem_top x)

/-- `example1Eta` is a pronormal $L$-subgroup of `example1Mu` over `SevenLattice`. -/
theorem example1Eta_isPronormalIn_mu : example1Eta.IsPronormalIn example1Mu := by
  refine ⟨example1Eta_le_mu, fun lvl x ha ↦ ?_⟩; cases lvl
  · exact ⟨.l, x, (SevenLattice.bot_eq ▸ bot_le), rfl⟩
  · refine ⟨.f, x, le_trans ?_ ((le_sup_left : example1Eta ≤ example1Eta ⊔ example1Eta.conjPt .f x)
      x), rfl⟩
    change SevenLattice.f ≤ example1EtaFun x; simp only [example1EtaFun]; split_ifs <;> decide
  · exact ⟨.a, x, example1Eta_conjPt_self_le_sup d4One_isCoatom d4One_normalizer
      (fun g hg ↦ (example1EtaFun_level_a_iff g).mpr hg) x, rfl⟩
  · exact ⟨.b, x, example1Eta_conjPt_self_le_sup d4Two_isCoatom d4Two_normalizer
      (fun g hg ↦ (example1EtaFun_level_b_iff g).mpr hg) x, rfl⟩
  · exact ⟨.c, x, example1Eta_conjPt_self_le_sup d4Three_isCoatom d4Three_normalizer
      (fun g hg ↦ (example1EtaFun_level_c_iff g).mpr hg) x, rfl⟩
  · refine ⟨.d, x, ?_, rfl⟩; by_cases hxv : x ∈ kleinFour
    · exact ((example1EtaFun_level_d_iff x).mpr hxv).trans
        ((le_sup_left : example1Eta ≤ example1Eta ⊔ example1Eta.conjPt .d x) x)
    · exact le_trans (by decide : (SevenLattice.d : SevenLattice) ≤ .a ⊔ .b) (sup_le
        ((example1Eta_conjPt_self_le_sup d4One_isCoatom d4One_normalizer
          (fun g hg ↦ (example1EtaFun_level_a_iff g).mpr hg) x).trans
          ((sup_le_sup_left (LSubgroup.conjPt_le_conjPt le_rfl (by decide) x) _) x))
        ((example1Eta_conjPt_self_le_sup d4Two_isCoatom d4Two_normalizer
          (fun g hg ↦ (example1EtaFun_level_b_iff g).mpr hg) x).trans
          ((sup_le_sup_left (LSubgroup.conjPt_le_conjPt le_rfl (by decide) x) _) x)))
  · refine ⟨.u, 1, ((example1Eta_apply 1).1 rfl) ▸
      ((le_sup_left : example1Eta ≤ example1Eta ⊔ example1Eta.conjPt .u x) 1), ?_⟩
    have hxv : x ∈ kleinFour := by
      by_contra hnot; rw [(example1Mu_apply x).2 hnot] at ha; exact Bool.false_ne_true ha
    rw [example1Eta_conjPt_kleinFour_eq hxv, ← SevenLattice.top_eq, LSubgroup.conjPt_top_one]

/-- At level `a`, `example1Eta`'s level subgroup is `d4One` and `example1Mu`'s is `⊤`. -/
theorem example1Eta_levelSubgroup_a :
    example1Eta.levelSubgroup .a (by rw [(example1Eta_apply 1).1 rfl]; decide) = d4One ∧
      example1Mu.levelSubgroup .a (by
        rw [(example1Mu_apply 1).1 kleinFour.one_mem]; decide) = ⊤ := by
  refine ⟨Subgroup.ext fun x ↦ example1EtaFun_level_a_iff x, Subgroup.ext fun x ↦ ?_⟩
  simp only [LSubgroup.mem_levelSubgroup_iff, Subgroup.mem_top, iff_true]
  by_cases hv : x ∈ kleinFour; · rw [(example1Mu_apply x).1 hv]; decide
  · rw [(example1Mu_apply x).2 hv]; decide

/-- `example1Eta` is not a normal $L$-subgroup of `example1Mu` (second example). -/
theorem example1Eta_not_isNormalIn_mu : ¬ example1Eta.IsNormalIn example1Mu := fun hN ↦ by
  have hnorm := hN.levelSubgroup_normal .a (by rw [(example1Eta_apply 1).1 rfl]; decide)
  obtain ⟨hEtaA, hMuA⟩ := example1Eta_levelSubgroup_a; rw [hEtaA, hMuA] at hnorm
  exact d4One_not_normal ⟨fun x hx y ↦ (Subgroup.normal_subgroupOf_iff le_top).mp hnorm x y hx
    trivial⟩

end Example1Subgroups

/-! ### 3. Joint Intended-Domain Witnesses over Completely Distributive Lattices -/

section JointWitnesses

open Equiv Equiv.Perm
open scoped unitInterval commutatorElement

private noncomputable def chain4Fun {G L : Type*} [Group G] (K3 K2 K1 : Subgroup G)
    (v0 v1 v2 v3 : L) (x : G) : L :=
  @ite L (x ∈ K3) (Classical.propDecidable _) v3 (@ite L (x ∈ K2) (Classical.propDecidable _) v2
    (@ite L (x ∈ K1) (Classical.propDecidable _) v1 v0))

private lemma chain4Fun_eq_v3 {G L : Type*} [Group G] {K3 K2 K1 : Subgroup G}
    {v0 v1 v2 v3 : L} {x : G} (hx : x ∈ K3) : chain4Fun K3 K2 K1 v0 v1 v2 v3 x = v3 := by
  dsimp [chain4Fun]; split_ifs; rfl
private lemma chain4Fun_eq_v2 {G L : Type*} [Group G] {K3 K2 K1 : Subgroup G}
    {v0 v1 v2 v3 : L} {x : G} (hx3 : x ∉ K3) (hx2 : x ∈ K2) :
    chain4Fun K3 K2 K1 v0 v1 v2 v3 x = v2 := by dsimp [chain4Fun]; split_ifs; rfl
private lemma chain4Fun_eq_v1 {G L : Type*} [Group G] {K3 K2 K1 : Subgroup G}
    (h32 : K3 ≤ K2) {v0 v1 v2 v3 : L} {x : G} (hx2 : x ∉ K2) (hx1 : x ∈ K1) :
    chain4Fun K3 K2 K1 v0 v1 v2 v3 x = v1 := by
  dsimp [chain4Fun]; split_ifs <;> [exact absurd (h32 ‹_›) hx2; rfl]
private lemma chain4Fun_eq_v0 {G L : Type*} [Group G] {K3 K2 K1 : Subgroup G}
    (h32 : K3 ≤ K2) (h21 : K2 ≤ K1) {v0 v1 v2 v3 : L} {x : G} (hx1 : x ∉ K1) :
    chain4Fun K3 K2 K1 v0 v1 v2 v3 x = v0 := by
  dsimp [chain4Fun]; split_ifs; exacts [absurd (h21 (h32 ‹_›)) hx1, absurd (h21 ‹_›) hx1, rfl]
private lemma chain4Fun_le_v3 {G L : Type*} [Group G] [Preorder L] {K3 K2 K1 : Subgroup G}
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (x : G) :
    chain4Fun K3 K2 K1 v0 v1 v2 v3 x ≤ v3 := by
  dsimp [chain4Fun]; split_ifs; exacts [le_rfl, h23, h12.trans h23, h01.trans (h12.trans h23)]
private lemma chain4Fun_le_v2 {G L : Type*} [Group G] [Preorder L] {K3 K2 K1 : Subgroup G}
    (h32 : K3 ≤ K2) (h21 : K2 ≤ K1) {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2)
    {x : G} (hx3 : x ∉ K3) : chain4Fun K3 K2 K1 v0 v1 v2 v3 x ≤ v2 := by
  by_cases h2 : x ∈ K2; · rw [chain4Fun_eq_v2 hx3 h2]
  · by_cases h1 : x ∈ K1; · rw [chain4Fun_eq_v1 h32 h2 h1]; exact h12
    · rw [chain4Fun_eq_v0 h32 h21 h1]; exact h01.trans h12
private lemma chain4Fun_le_v1 {G L : Type*} [Group G] [Preorder L] {K3 K2 K1 : Subgroup G}
    (h32 : K3 ≤ K2) (h21 : K2 ≤ K1) {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) {x : G} (hx2 : x ∉ K2) :
    chain4Fun K3 K2 K1 v0 v1 v2 v3 x ≤ v1 := by
  by_cases h1 : x ∈ K1; · rw [chain4Fun_eq_v1 h32 hx2 h1]
  · rw [chain4Fun_eq_v0 h32 h21 h1]; exact h01
private lemma chain4Fun_ge_v0 {G L : Type*} [Group G] [Preorder L] {K3 K2 K1 : Subgroup G}
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (x : G) :
    v0 ≤ chain4Fun K3 K2 K1 v0 v1 v2 v3 x := by
  dsimp [chain4Fun]; split_ifs; exacts [h01.trans (h12.trans h23), h01.trans h12, h01, le_rfl]

private lemma chain4_isLSubgroup {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    IsLSubgroup (chain4Fun K3 K2 K1 v0 v1 v2 v3) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxy3 : x * y ∈ K3
    · rw [chain4Fun_eq_v3 hxy3]; exact inf_le_left.trans (chain4Fun_le_v3 h01 h12 h23 x)
    · by_cases hxy2 : x * y ∈ K2
      · rw [chain4Fun_eq_v2 hxy3 hxy2]; by_cases hx3 : x ∈ K3
        · exact inf_le_right.trans (chain4Fun_le_v2 h32 h21 h01 h12 fun h ↦ hxy3 (K3.mul_mem hx3 h))
        · exact inf_le_left.trans (chain4Fun_le_v2 h32 h21 h01 h12 hx3)
      · by_cases hxy1 : x * y ∈ K1
        · rw [chain4Fun_eq_v1 h32 hxy2 hxy1]; by_cases hx2 : x ∈ K2
          · exact inf_le_right.trans (chain4Fun_le_v1 h32 h21 h01 fun h ↦ hxy2 (K2.mul_mem hx2 h))
          · exact inf_le_left.trans (chain4Fun_le_v1 h32 h21 h01 hx2)
        · rw [chain4Fun_eq_v0 h32 h21 hxy1]; by_cases hx1 : x ∈ K1
          · exact inf_le_right.trans (chain4Fun_eq_v0 h32 h21 fun h ↦ hxy1 (K1.mul_mem hx1 h)).le
          · exact inf_le_left.trans (chain4Fun_eq_v0 h32 h21 hx1).le
  · dsimp [chain4Fun]; rw [K3.inv_mem_iff, K2.inv_mem_iff, K1.inv_mem_iff]

private noncomputable def chain4 {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) : LSubgroup G L :=
  LSubgroup.ofIsLSubgroup (chain4_isLSubgroup h32 h21 h01 h12 h23)
private lemma chain4_apply {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (x : G) :
    chain4 h32 h21 h01 h12 h23 x = chain4Fun K3 K2 K1 v0 v1 v2 v3 x :=
  LSubgroup.coe_ofIsLSubgroup _ x
private lemma chain4_hasSupProperty {G L : Type*} [Group G] [CompleteLinearOrder L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    LSubset.HasSupProperty (chain4 h32 h21 h01 h12 h23 : G → L) := by
  rw [LSubset.hasSupProperty_iff]; intro A ⟨x₀, hx₀⟩
  by_cases h3 : ∃ x ∈ A, x ∈ K3
  · obtain ⟨x, hxA, hx3⟩ := h3; exact ⟨x, hxA, fun y _ ↦ by
      rw [chain4_apply, chain4_apply, chain4Fun_eq_v3 hx3]; exact chain4Fun_le_v3 h01 h12 h23 y⟩
  · push Not at h3; by_cases h2 : ∃ x ∈ A, x ∈ K2
    · obtain ⟨x, hxA, hx2⟩ := h2; exact ⟨x, hxA, fun y hyA ↦ by
        rw [chain4_apply, chain4_apply, chain4Fun_eq_v2 (h3 x hxA) hx2]
        exact chain4Fun_le_v2 h32 h21 h01 h12 (h3 y hyA)⟩
    · push Not at h2; by_cases h1 : ∃ x ∈ A, x ∈ K1
      · obtain ⟨x, hxA, hx1⟩ := h1; exact ⟨x, hxA, fun y hyA ↦ by
          rw [chain4_apply, chain4_apply, chain4Fun_eq_v1 h32 (h2 x hxA) hx1]
          exact chain4Fun_le_v1 h32 h21 h01 (h2 y hyA)⟩
      · push Not at h1; exact ⟨x₀, hx₀, fun y hyA ↦ by
          rw [chain4_apply, chain4_apply, chain4Fun_eq_v0 h32 h21 (h1 x₀ hx₀),
            chain4Fun_eq_v0 h32 h21 (h1 y hyA)]⟩
private lemma chain4_normal {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    (h3n : K3.Normal) (h2n : K2.Normal) (h1n : K1.Normal)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    (chain4 h32 h21 h01 h12 h23).IsNormalIn ⊤ := by
  refine ⟨le_top, fun x g ↦ inf_le_left.trans ?_⟩; rw [chain4_apply, chain4_apply]
  have hc : ∀ {K : Subgroup G}, K.Normal → (g * x * g⁻¹ ∈ K ↔ x ∈ K) := fun hK ↦
    ⟨fun h ↦ by simpa [mul_assoc] using hK.conj_mem _ h g⁻¹, fun h ↦ hK.conj_mem _ h g⟩
  dsimp [chain4Fun]; rw [hc h3n, hc h2n, hc h1n]
private lemma chain4_tail {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3)
    {w : G} (hw : w ∉ K1) : LSubset.tail (chain4 h32 h21 h01 h12 h23 : G → L) = v0 :=
  le_antisymm ((LSubset.tail_le _ w).trans (by rw [chain4_apply, chain4Fun_eq_v0 h32 h21 hw]))
    (LSubset.le_tail_iff.mpr fun x ↦ by rw [chain4_apply]; exact chain4Fun_ge_v0 h01 h12 h23 x)
private lemma chain4_tip {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 : Subgroup G} (h32 : K3 ≤ K2) (h21 : K2 ≤ K1)
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    LSubset.tip (chain4 h32 h21 h01 h12 h23 : G → L) = v3 := by
  rw [(chain4 h32 h21 h01 h12 h23).tip_eq_apply_one, chain4_apply, chain4Fun_eq_v3 K3.one_mem]

private def kBot : Subgroup (Perm (Fin 4) × Perm (Fin 2)) := ⊥
private def kV4 : Subgroup (Perm (Fin 4) × Perm (Fin 2)) := kleinFour.prod ⊥
private def kD1 : Subgroup (Perm (Fin 4) × Perm (Fin 2)) := d4One.prod ⊥
private def kA4 : Subgroup (Perm (Fin 4) × Perm (Fin 2)) :=
  (MonoidHom.ker (Perm.sign : Perm (Fin 4) →* ℤˣ)).prod ⊥
private def kS4 : Subgroup (Perm (Fin 4) × Perm (Fin 2)) := (⊤ : Subgroup (Perm (Fin 4))).prod ⊥
private lemma kBot_le_kV4 : kBot ≤ kV4 := bot_le
private lemma kV4_le_kD1 : kV4 ≤ kD1 := Subgroup.prod_mono kleinFour_le_d4One le_rfl
private lemma kD1_le_kS4 : kD1 ≤ kS4 := Subgroup.prod_mono le_top le_rfl
private lemma kV4_le_kS4 : kV4 ≤ kS4 := kV4_le_kD1.trans kD1_le_kS4
private lemma kV4_le_kA4 : kV4 ≤ kA4 := Subgroup.prod_mono (by
  change kleinFour ≤ MonoidHom.ker (Perm.sign : Perm (Fin 4) →* ℤˣ)
  rw [kleinFour, Subgroup.closure_le]
  rintro x (rfl | rfl) <;> simp only [SetLike.mem_coe, MonoidHom.mem_ker] <;> decide) le_rfl
private lemma kA4_le_kS4 : kA4 ≤ kS4 := Subgroup.prod_mono le_top le_rfl
private lemma prod_normal {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (h1 : H₁.Normal) (h2 : H₂.Normal) :
    (H₁.prod H₂).Normal := ⟨fun _ ⟨hx1, hx2⟩ g ↦ ⟨h1.conj_mem _ hx1 g.1, h2.conj_mem _ hx2 g.2⟩⟩

private lemma chain4_le_of_le {G L : Type*} [Group G] [CompleteLattice L]
    {K3 K2 K1 K1' : Subgroup G} {h32 : K3 ≤ K2} {h21 : K2 ≤ K1} {h21' : K2 ≤ K1'} (hK : K1 ≤ K1')
    {v0 v1 v2 v3 w0 w1 w2 w3 : L} {hv01 : v0 ≤ v1} {hv12 : v1 ≤ v2} {hv23 : v2 ≤ v3}
    {hw01 : w0 ≤ w1} {hw12 : w1 ≤ w2} {hw23 : w2 ≤ w3}
    (h0 : v0 ≤ w0) (h1 : v1 ≤ w1) (h2 : v2 ≤ w2) (h3 : v3 ≤ w3) :
    chain4 h32 h21 hv01 hv12 hv23 ≤ chain4 h32 h21' hw01 hw12 hw23 := fun x ↦ by
  rw [chain4_apply, chain4_apply]; by_cases hx3 : x ∈ K3
  · rw [chain4Fun_eq_v3 hx3, chain4Fun_eq_v3 hx3]; exact h3
  · by_cases hx2 : x ∈ K2
    · rw [chain4Fun_eq_v2 hx3 hx2, chain4Fun_eq_v2 hx3 hx2]; exact h2
    · by_cases hx1 : x ∈ K1
      · rw [chain4Fun_eq_v1 h32 hx2 hx1, chain4Fun_eq_v1 h32 hx2 (hK hx1)]; exact h1
      · rw [chain4Fun_eq_v0 h32 h21 hx1]
        exact h0.trans (chain4Fun_ge_v0 hw01 hw12 hw23 x)

private lemma s4Prod_chain4_le {L : Type*} [CompleteLattice L]
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    chain4 kBot_le_kV4 kV4_le_kD1 h01 h12 h23 ≤
      chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23 :=
  chain4_le_of_le kD1_le_kS4 le_rfl le_rfl le_rfl le_rfl

private lemma s4Prod_chain4_isPronormalIn {L : Type*} [CompleteLinearOrder L]
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    (chain4 kBot_le_kV4 kV4_le_kD1 h01 h12 h23).IsPronormalIn
      (chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23) := by
  let η := chain4 kBot_le_kV4 kV4_le_kD1 h01 h12 h23
  let μ := chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23
  refine ⟨s4Prod_chain4_le h01 h12 h23, fun a x ha ↦ ?_⟩
  have h1_eq : η (1, 1) = v3 := by
    dsimp only [η]; rw [chain4_apply, chain4Fun_eq_v3 (x := (1, 1)) kBot.one_mem]
  have hv1_le : ∀ w ∈ kD1, v1 ≤ η w := fun w hw ↦ by
    dsimp only [η]; rw [chain4_apply]; by_cases hw1 : w ∈ kBot
    · rw [chain4Fun_eq_v3 hw1]; exact h12.trans h23
    · by_cases hw2 : w ∈ kV4
      · rw [chain4Fun_eq_v2 hw1 hw2]; exact h12
      · rw [chain4Fun_eq_v1 kBot_le_kV4 hw2 hw]
  by_cases ha_0 : a ≤ v0
  · refine ⟨a, x, ha_0.trans (le_trans ?_ ((le_sup_left : η ≤ η ⊔ η.conjPt a x) x)), rfl⟩
    dsimp only [η]; rw [chain4_apply]; exact chain4Fun_ge_v0 h01 h12 h23 x
  · push Not at ha_0; by_cases ha_1 : a ≤ v1
    · have hxS4 : x ∈ kS4 := by
        by_contra hnot
        exact not_lt_of_ge (ha.trans (le_of_eq (by
          rw [chain4_apply, chain4Fun_eq_v0 kBot_le_kV4 kV4_le_kS4 hnot]))) ha_0
      have hx2 : x.2 = 1 := Subgroup.mem_bot.mp hxS4.2
      let θ := η ⊔ η.conjPt a x
      have ha1 : a ≤ θ 1 := (ha_1.trans (h12.trans h23)).trans
        (h1_eq ▸ (le_sup_left : η ≤ θ) (1, 1))
      let H₁ := Subgroup.comap (MonoidHom.inl (Perm (Fin 4)) (Perm (Fin 2))) (θ.levelSubgroup a ha1)
      have hd1 : d4One ≤ H₁ := fun g hg ↦
        (ha_1.trans (hv1_le (g, 1) ⟨hg, Subgroup.one_mem _⟩)).trans ((le_sup_left : η ≤ θ) (g, 1))
      have hconj : Subgroup.conj x.1⁻¹ d4One ≤ H₁ := fun g hg ↦ by
        rw [Subgroup.mem_conj_iff, inv_inv] at hg
        have hcg : x * (g, 1) * x⁻¹ ∈ kD1 := ⟨hg, by
          change x.2 * 1 * x.2⁻¹ ∈ (⊥ : Subgroup (Perm (Fin 2))); rw [hx2]; simp⟩
        exact (by rw [LSubgroup.conjPt_apply]; exact le_inf le_rfl (ha_1.trans (hv1_le _ hcg)) :
          a ≤ η.conjPt a x (g, 1)).trans ((le_sup_right : η.conjPt a x ≤ θ) (g, 1))
      refine ⟨a, x, ?_, rfl⟩
      have hx_eq : (x.1, (1 : Perm (Fin 2))) = x := Prod.ext rfl hx2.symm
      by_cases hxD : x.1 ∈ d4One
      · have hmem : a ≤ θ (x.1, 1) := hd1 hxD; simpa [θ, hx_eq] using hmem
      · have hnot_le : ¬ Subgroup.conj x.1⁻¹ d4One ≤ d4One := fun hle ↦ by
          rcases d4One_isCoatom.le_iff.mp (by simpa using Subgroup.conj_mono (x := x.1) hle)
            with hTop | hEq
          · exact d4One_isCoatom.1 (by
              simpa [Subgroup.conj_eq_self_of_normal] using congrArg (Subgroup.conj x.1⁻¹) hTop)
          · exact hxD (d4One_normalizer ▸ Subgroup.mem_normalizer_iff_conj_eq.mpr hEq)
        have htop : d4One ⊔ Subgroup.conj x.1⁻¹ d4One = ⊤ := d4One_isCoatom.2 _
          (lt_of_le_of_ne le_sup_left fun h ↦ hnot_le (le_sup_right.trans h.symm.le))
        have hmem : a ≤ θ (x.1, 1) := (htop ▸ sup_le hd1 hconj) (Subgroup.mem_top x.1)
        simpa [θ, hx_eq] using hmem
    · push Not at ha_1
      have hxV4 : x ∈ kV4 := by
        by_contra hnot
        have hμ_le : μ x ≤ v1 := by
          change chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23 x ≤ v1
          rw [chain4_apply]; exact chain4Fun_le_v1 kBot_le_kV4 kV4_le_kS4 h01 hnot
        exact not_lt_of_ge (ha.trans hμ_le) ha_1
      have hμ_le_v3 : μ x ≤ v3 := by
        change chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23 x ≤ v3
        rw [chain4_apply]; exact chain4Fun_le_v3 h01 h12 h23 x
      refine ⟨a, 1, (ha.trans (hμ_le_v3.trans h1_eq.ge)).trans
          ((le_sup_left : η ≤ η ⊔ η.conjPt a x) (1, 1)), ?_⟩
      ext g; rw [LSubgroup.conjPt_apply, LSubgroup.conjPt_apply, one_mul, inv_one, mul_one]
      congr 1; rw [chain4_apply, chain4_apply]
      have hmem : ∀ {H : Subgroup (Perm (Fin 4) × Perm (Fin 2))},
          x ∈ H → (x * g * x⁻¹ ∈ H ↔ g ∈ H) := fun {H} hxH ↦
        ⟨fun h ↦ by simpa [mul_assoc] using H.mul_mem' (H.mul_mem' (H.inv_mem' hxH) h) hxH,
         fun h ↦ H.mul_mem' (H.mul_mem' hxH h) (H.inv_mem' hxH)⟩
      have hbot : x * g * x⁻¹ ∈ kBot ↔ g ∈ kBot := ⟨fun h ↦ by
        rw [kBot, Subgroup.mem_bot] at h ⊢
        calc g = x⁻¹ * (x * g * x⁻¹) * x := by group
          _ = 1 := by rw [h]; group, fun h ↦ by rw [kBot, Subgroup.mem_bot] at h ⊢; subst h; group⟩
      by_cases hgB : g ∈ kBot
      · rw [chain4Fun_eq_v3 (hbot.mpr hgB), chain4Fun_eq_v3 hgB]
      · by_cases hgV : g ∈ kV4
        · rw [chain4Fun_eq_v2 (mt hbot.mp hgB) ((hmem hxV4).mpr hgV), chain4Fun_eq_v2 hgB hgV]
        · by_cases hgD : g ∈ kD1
          · rw [chain4Fun_eq_v1 kBot_le_kV4 (mt (hmem hxV4).mp hgV) ((hmem (kV4_le_kD1 hxV4)).mpr
              hgD), chain4Fun_eq_v1 kBot_le_kV4 hgV hgD]
          · rw [chain4Fun_eq_v0 kBot_le_kV4 kV4_le_kD1 (mt (hmem (kV4_le_kD1 hxV4)).mp hgD),
              chain4Fun_eq_v0 kBot_le_kV4 kV4_le_kD1 hgD]

private lemma s4Prod_chain4_values {L : Type*} [CompleteLattice L]
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    let η := chain4 kBot_le_kV4 kV4_le_kD1 h01 h12 h23
    η (1, 1) = v3 ∧ η (Equiv.swap 0 1 * Equiv.swap 2 3, 1) = v2 ∧
      η (Equiv.swap 1 3, 1) = v1 ∧ η (1, Equiv.swap 0 1) = v0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [chain4_apply, chain4Fun_eq_v3 (x := (1, 1)) kBot.one_mem]
  · rw [chain4_apply]; apply chain4Fun_eq_v2
    · intro h; exact absurd (congrArg Prod.fst (Subgroup.mem_bot.mp h)) (by decide)
    · exact ⟨(mem_kleinFour_iff _).mpr (Or.inr (Or.inl rfl)), Subgroup.one_mem _⟩
  · rw [chain4_apply]; apply chain4Fun_eq_v1 kBot_le_kV4
    · intro h; rw [kV4, Subgroup.mem_prod, mem_kleinFour_iff] at h; exact absurd h.1 (by decide)
    · exact ⟨Subgroup.subset_closure (by simp), Subgroup.one_mem _⟩
  · rw [chain4_apply]; apply chain4Fun_eq_v0 kBot_le_kV4 kV4_le_kD1
    intro h; exact absurd (Subgroup.mem_bot.mp h.2) (by decide)

private lemma s4Prod_chain4_not_isNormalIn {L : Type*} [CompleteLattice L]
    {v0 v1 v2 v3 : L} (h01 : v0 ≤ v1) (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) (hlt : ¬ v1 ≤ v0) :
    ¬ (chain4 kBot_le_kV4 kV4_le_kD1 h01 h12 h23).IsNormalIn
        (chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23) := fun hN ↦ by
  have hx := (s4Prod_chain4_values h01 h12 h23).2.2.1
  have hμg : chain4 kBot_le_kV4 kV4_le_kS4 h01 h12 h23 (Equiv.swap 0 1, 1) = v1 := by
    rw [chain4_apply]; apply chain4Fun_eq_v1 kBot_le_kV4
    · intro h; rw [kV4, Subgroup.mem_prod, mem_kleinFour_iff] at h; exact absurd h.1 (by decide)
    · exact ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
  have hle := hN.2 (Equiv.swap 1 3, 1) (Equiv.swap 0 1, 1)
  rw [hx, hμg, inf_idem, chain4_apply, chain4Fun_eq_v0 kBot_le_kV4 kV4_le_kD1
    (fun h ↦ absurd ((mem_d4One_iff _).mp h.1 0) (by decide))] at hle
  exact hlt hle

/-! #### 3A. Four-Valued Non-Abelian Pronormal Witness over `unitInterval` -/

/-- Scoped order proof enabling `CompleteLinearOrder unitInterval`. -/
scoped instance instFactZeroLeOne : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Grade `1 / 4` in `unitInterval`. -/
@[expose] noncomputable def qQuarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
/-- Grade `1 / 3` in `unitInterval`. -/
@[expose] noncomputable def qThird : I := ⟨1 / 3, by norm_num, by norm_num⟩
/-- Grade `1 / 2` in `unitInterval`. -/
@[expose] noncomputable def qHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
/-- Grade `3 / 4` in `unitInterval`. -/
@[expose] noncomputable def qThreeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

private lemma qQuarter_le_qThird : qQuarter ≤ qThird := by change (1 / 4 : ℝ) ≤ 1 / 3; norm_num
private lemma qThird_le_qHalf : qThird ≤ qHalf := by change (1 / 3 : ℝ) ≤ 1 / 2; norm_num
private lemma qQuarter_le_qHalf : qQuarter ≤ qHalf := qQuarter_le_qThird.trans qThird_le_qHalf
private lemma q12_le_q34 : qHalf ≤ qThreeQuarters := by change (1 / 2 : ℝ) ≤ 3 / 4; norm_num
private lemma q34_le_1 : qThreeQuarters ≤ (1 : I) := by change (3 / 4 : ℝ) ≤ 1; norm_num
private lemma q13_le_q34 : qThird ≤ qThreeQuarters := qThird_le_qHalf.trans q12_le_q34
private lemma q14_le_q34 : qQuarter ≤ qThreeQuarters := qQuarter_le_qHalf.trans q12_le_q34
private lemma qHalf_le_one : qHalf ≤ (1 : I) := q12_le_q34.trans q34_le_1

/-- Four-valued parent $L$-subgroup `unitMu` on `Perm (Fin 4) × Perm (Fin 2)` over `unitInterval`.
-/
noncomputable def unitMu : LSubgroup (Perm (Fin 4) × Perm (Fin 2)) I :=
  chain4 kBot_le_kV4 kV4_le_kS4 qQuarter_le_qHalf q12_le_q34 q34_le_1

/-- Four-valued pronormal non-normal $L$-subgroup `unitEta ≤ unitMu` over `unitInterval`. -/
noncomputable def unitEta : LSubgroup (Perm (Fin 4) × Perm (Fin 2)) I :=
  chain4 kBot_le_kV4 kV4_le_kD1 qQuarter_le_qHalf q12_le_q34 q34_le_1

/-- Four-valued normal $L$-subgroup `unitTheta` of `unitMu` over `unitInterval`. -/
noncomputable def unitTheta : LSubgroup (Perm (Fin 4) × Perm (Fin 2)) I :=
  chain4 kBot_le_kV4 kV4_le_kA4 qQuarter_le_qHalf q12_le_q34 q34_le_1

/-- Pointwise evaluation of `unitMu`. -/
lemma unitMu_apply (x : Perm (Fin 4) × Perm (Fin 2)) :
    unitMu x = @ite I (x = 1) (Classical.propDecidable _) (1 : I)
      (@ite I (x.1 ∈ kleinFour ∧ x.2 = 1) (Classical.propDecidable _) qThreeQuarters
        (@ite I (x.2 = 1) (Classical.propDecidable _) qHalf qQuarter)) := by
  classical simp [unitMu, chain4_apply, chain4Fun, kBot, kV4, kS4]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- Pointwise evaluation of `unitEta`. -/
lemma unitEta_apply (x : Perm (Fin 4) × Perm (Fin 2)) :
    unitEta x = @ite I (x = 1) (Classical.propDecidable _) (1 : I)
      (@ite I (x.1 ∈ kleinFour ∧ x.2 = 1) (Classical.propDecidable _) qThreeQuarters
        (@ite I (x.1 ∈ d4One ∧ x.2 = 1) (Classical.propDecidable _) qHalf qQuarter)) := by
  classical simp [unitEta, chain4_apply, chain4Fun, kBot, kV4, kD1]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- Pointwise evaluation of `unitTheta`. -/
lemma unitTheta_apply (x : Perm (Fin 4) × Perm (Fin 2)) :
    unitTheta x = @ite I (x = 1) (Classical.propDecidable _) (1 : I)
      (@ite I (x.1 ∈ kleinFour ∧ x.2 = 1) (Classical.propDecidable _) qThreeQuarters
        (@ite I (Perm.sign x.1 = 1 ∧ x.2 = 1) (Classical.propDecidable _) qHalf qQuarter)) := by
  classical simp [unitTheta, chain4_apply, chain4Fun, kBot, kV4, kA4]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- `unitEta` is a pronormal $L$-subgroup of `unitMu` over `unitInterval`. -/
theorem unitEta_isPronormalIn_unitMu : unitEta.IsPronormalIn unitMu :=
  s4Prod_chain4_isPronormalIn qQuarter_le_qHalf q12_le_q34 q34_le_1

/-- `unitTheta` is a normal $L$-subgroup of `unitMu` over `unitInterval`. -/
theorem unitTheta_isNormalIn_unitMu : unitTheta.IsNormalIn unitMu :=
  ⟨chain4_le_of_le kA4_le_kS4 le_rfl le_rfl le_rfl le_rfl, fun x g ↦
    (inf_le_inf_left _ le_top).trans ((chain4_normal kBot_le_kV4 kV4_le_kA4 Subgroup.normal_bot
      (prod_normal kleinFour_normal Subgroup.normal_bot)
      (prod_normal (MonoidHom.normal_ker _) Subgroup.normal_bot)
      qQuarter_le_qHalf q12_le_q34 q34_le_1).2 x g)⟩

/-- Joint intended-domain witness on `Perm (Fin 4) × Perm (Fin 2)` over `unitInterval`
(`CompletelyDistribLattice I`): `unitEta` takes four distinct values, `unitMu` satisfies the
sup-property, `unitEta` is pronormal and non-normal in `unitMu`, `unitTheta` is normal in
`unitMu`, and the surjective projection image, normalizer, and set product with `unitTheta`
all preserve pronormality. -/
theorem unit_pronormal_joint_witness :
    let _ : CompletelyDistribLattice I := inferInstance
    LSubset.HasSupProperty (unitMu : _ → I) ∧ unitEta (1, 1) = (1 : I) ∧
      unitEta (Equiv.swap 0 1 * Equiv.swap 2 3, 1) = qThreeQuarters ∧
      unitEta (Equiv.swap 1 3, 1) = qHalf ∧ unitEta (1, Equiv.swap 0 1) = qQuarter ∧
      unitEta.IsPronormalIn unitMu ∧ ¬ unitEta.IsNormalIn unitMu ∧ unitTheta.IsNormalIn unitMu ∧
      (unitEta.map (MonoidHom.fst _ _)).IsPronormalIn (unitMu.map (MonoidHom.fst _ _)) ∧
      (LSubgroup.normalizer unitEta unitMu).IsPronormalIn unitMu ∧
      (LSubgroup.setProdNormal unitTheta_isNormalIn_unitMu
        unitEta_isPronormalIn_unitMu.le).IsPronormalIn unitMu := by
  have hsup := chain4_hasSupProperty kBot_le_kV4 kV4_le_kS4 qQuarter_le_qHalf
    q12_le_q34 q34_le_1
  have hv := s4Prod_chain4_values qQuarter_le_qHalf q12_le_q34 q34_le_1
  exact ⟨hsup, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, unitEta_isPronormalIn_unitMu,
    s4Prod_chain4_not_isNormalIn qQuarter_le_qHalf q12_le_q34 q34_le_1
      (fun h ↦ absurd (Subtype.coe_le_coe.mp h) (by norm_num [qHalf, qQuarter])),
    unitTheta_isNormalIn_unitMu, unitEta_isPronormalIn_unitMu.map Prod.fst_surjective hsup,
    unitEta_isPronormalIn_unitMu.normalizer (by rw [unitEta, unitMu, chain4_tip, chain4_tip]),
    LSubgroup.IsNormalIn.setProdNormal_isPronormalIn unitTheta_isNormalIn_unitMu
      unitEta_isPronormalIn_unitMu (by rw [unitTheta, unitEta, chain4_tip, chain4_tip])⟩

/-! #### 3B. Four-Valued Class-2 Nilpotent Witness over `unitInterval` -/

private def lBot : Subgroup (DihedralGroup 4 × Perm (Fin 2)) := ⊥
private def lZ : Subgroup (DihedralGroup 4 × Perm (Fin 2)) := (Subgroup.zpowers (.r 2)).prod ⊥
private def lS0 : Subgroup (DihedralGroup 4 × Perm (Fin 2)) := (Subgroup.zpowers (.sr 0)).prod ⊥
private def lD4 : Subgroup (DihedralGroup 4 × Perm (Fin 2)) := (⊤ : Subgroup _).prod ⊥
private lemma lBot_le_lZ : lBot ≤ lZ := bot_le
private lemma lZ_le_lD4 : lZ ≤ lD4 := Subgroup.prod_mono le_top le_rfl
private lemma lBot_le_lS0 : lBot ≤ lS0 := bot_le
private lemma lS0_le_lD4 : lS0 ≤ lD4 := Subgroup.prod_mono le_top le_rfl

private lemma zpowers_involution_mem_iff {a : DihedralGroup 4} (ha : a * a = 1)
    (u : DihedralGroup 4) : u ∈ Subgroup.zpowers a ↔ u = 1 ∨ u = a := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, ?_⟩
  · dsimp only at hm; rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · left; rw [← hm, zpow_mul, zpow_two, ha, one_zpow]
    · right; rw [← hm, zpow_add, zpow_mul, zpow_two, ha, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl) <;> [exact Subgroup.one_mem _; exact Subgroup.mem_zpowers _]

private lemma zpowers_r2_normal :
    (Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)).Normal := by
  have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide
  refine ⟨fun n hn g ↦ ?_⟩; rcases (zpowers_involution_mem_iff hr2 n).mp hn with rfl | rfl
  · simp
  · rw [show g * DihedralGroup.r 2 * g⁻¹ = DihedralGroup.r 2 by
      cases g <;> rename_i i <;> fin_cases i <;> decide]; exact Subgroup.mem_zpowers _

/-- Four-valued class-$2$ nilpotent $L$-subgroup `unitNilMu` on `DihedralGroup 4 × Perm (Fin 2)`
over `unitInterval`. -/
noncomputable def unitNilMu : LSubgroup (DihedralGroup 4 × Perm (Fin 2)) I :=
  chain4 lBot_le_lZ lZ_le_lD4 qQuarter_le_qHalf q12_le_q34 q34_le_1

/-- Four-valued subnormal non-normal $L$-subgroup `unitNilEta ≤ unitNilMu` over `unitInterval`. -/
noncomputable def unitNilEta : LSubgroup (DihedralGroup 4 × Perm (Fin 2)) I :=
  chain4 lBot_le_lS0 lS0_le_lD4 qQuarter_le_qThird qThird_le_qHalf qHalf_le_one

/-- Four-valued normal $L$-subgroup `unitNilTheta ≤ unitNilMu` over `unitInterval`. -/
noncomputable def unitNilTheta : LSubgroup (DihedralGroup 4 × Perm (Fin 2)) I :=
  chain4 lBot_le_lZ lZ_le_lD4 qQuarter_le_qThird q13_le_q34 q34_le_1

/-- Pointwise evaluation of `unitNilMu`. -/
lemma unitNilMu_apply (x : DihedralGroup 4 × Perm (Fin 2)) :
    unitNilMu x = @ite I (x = 1) (Classical.propDecidable _) (1 : I)
      (@ite I (x.1 ∈ Subgroup.zpowers (DihedralGroup.r 2) ∧ x.2 = 1) (Classical.propDecidable _)
        qThreeQuarters (@ite I (x.2 = 1) (Classical.propDecidable _) qHalf qQuarter)) := by
  classical simp [unitNilMu, chain4_apply, chain4Fun, lBot, lZ, lD4]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- Pointwise evaluation of `unitNilEta`. -/
lemma unitNilEta_apply (x : DihedralGroup 4 × Perm (Fin 2)) :
    unitNilEta x = @ite I (x = 1) (Classical.propDecidable _) (1 : I)
      (@ite I (x.1 ∈ Subgroup.zpowers (DihedralGroup.sr 0) ∧ x.2 = 1) (Classical.propDecidable _)
        qHalf (@ite I (x.2 = 1) (Classical.propDecidable _) qThird qQuarter)) := by
  classical simp [unitNilEta, chain4_apply, chain4Fun, lBot, lS0, lD4]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- Pointwise evaluation of `unitNilTheta`. -/
lemma unitNilTheta_apply (x : DihedralGroup 4 × Perm (Fin 2)) :
    unitNilTheta x = @ite I (x = 1) (Classical.propDecidable _) (1 : I)
      (@ite I (x.1 ∈ Subgroup.zpowers (DihedralGroup.r 2) ∧ x.2 = 1) (Classical.propDecidable _)
        qThreeQuarters (@ite I (x.2 = 1) (Classical.propDecidable _) qThird qQuarter)) := by
  classical simp [unitNilTheta, chain4_apply, chain4Fun, lBot, lZ, lD4]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- Exact class-$2$ nilpotency of `unitNilMu` over `unitInterval`. -/
theorem unitNilMu_isNilpotent :
    let _ : CompletelyDistribLattice I := inferInstance
    unitNilMu.IsNilpotent ∧
      LSubgroup.descendingCentralChain unitNilMu 1 ≠ unitNilMu.trivialSubgroup ∧
      LSubgroup.descendingCentralChain unitNilMu 2 = unitNilMu.trivialSubgroup := by
  have hw_notD4 : ((1 : DihedralGroup 4), Equiv.swap (0 : Fin 2) 1) ∉ lD4 := fun h ↦
    absurd (Subgroup.mem_bot.mp h.2) (by decide)
  have hunit1 : unitNilMu 1 = 1 := by rw [unitNilMu, chain4_apply, chain4Fun_eq_v3 lBot.one_mem]
  have htip : LSubset.tip (unitNilMu : _ → I) = 1 := by rw [unitNilMu, chain4_tip]
  have htail : LSubset.tail (unitNilMu : _ → I) = qQuarter := by
    rw [unitNilMu, chain4_tail _ _ _ _ _ hw_notD4]
  let z1Bound := chain4 lBot_le_lZ lZ_le_lD4 (le_rfl : qQuarter ≤ qQuarter) q14_le_q34 q34_le_1
  have hz1_ge : ∀ w, qQuarter ≤ z1Bound w := fun w ↦ by
    dsimp only [z1Bound]; rw [chain4_apply]
    exact chain4Fun_ge_v0 le_rfl q14_le_q34 q34_le_1 w
  have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide
  have hcomm_D4 : ∀ u v : DihedralGroup 4, ⁅u, v⁆ = 1 ∨ ⁅u, v⁆ = DihedralGroup.r 2 := fun u v ↦ by
    cases u <;> cases v <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> decide
  have hz1_le : LSubgroup.descendingCentralChain unitNilMu 1 ≤ z1Bound := by
    rw [LSubgroup.descendingCentralChain_succ, LSubgroup.descendingCentralChain_zero,
      LSubgroup.commutator_le]
    intro x
    refine LSubgroup.commSet_le (fun y z hyz ↦ ?_) (fun _ ↦ by rw [htail, inf_idem]; exact hz1_ge x)
    by_cases hx1 : x = 1
    · subst hx1; exact (inf_le_inf (unitNilMu.apply_le_one y) (unitNilMu.apply_le_one z)).trans (by
        dsimp only [z1Bound]; rw [hunit1, inf_idem, chain4_apply, chain4Fun_eq_v3 lBot.one_mem])
    · by_cases hxZ : x ∈ lZ
      · have hy_le : unitNilMu y ≤ qThreeQuarters := by
          rw [unitNilMu, chain4_apply]
          exact chain4Fun_le_v2 lBot_le_lZ lZ_le_lD4 qQuarter_le_qHalf q12_le_q34
            fun h ↦ hx1 (by rw [Subgroup.mem_bot.mp h] at hyz; simpa using hyz.symm)
        have hzx : qThreeQuarters ≤ z1Bound x := by
          dsimp only [z1Bound]; rw [chain4_apply]; by_cases h1 : x ∈ lBot
          · rw [chain4Fun_eq_v3 h1]; exact q34_le_1
          · rw [chain4Fun_eq_v2 h1 hxZ]
        exact inf_le_left.trans (hy_le.trans hzx)
      · have hnot : ¬ (y.2 = 1 ∧ z.2 = 1) := fun ⟨hy2, hz2⟩ ↦ hxZ <| by
          rw [← hyz]; refine ⟨(zpowers_involution_mem_iff hr2 _).mpr (hcomm_D4 y.1 z.1), ?_⟩
          change ⁅y.2, z.2⁆ ∈ (⊥ : Subgroup (Perm (Fin 2)))
          rw [hy2, hz2, commutatorElement_one_right]; exact Subgroup.one_mem _
        refine le_trans (by
          by_cases hy2 : y.2 = 1
          · exact inf_le_right.trans (by rw [unitNilMu, chain4_apply,
              chain4Fun_eq_v0 lBot_le_lZ lZ_le_lD4 (fun h ↦ hnot ⟨hy2, Subgroup.mem_bot.mp h.2⟩)])
          · exact inf_le_left.trans (by rw [unitNilMu, chain4_apply,
              chain4Fun_eq_v0 lBot_le_lZ lZ_le_lD4 (fun h ↦ hy2 (Subgroup.mem_bot.mp h.2))]))
          (hz1_ge x)
  have hz2_le : LSubgroup.descendingCentralChain unitNilMu 2 ≤ unitNilMu.trivialSubgroup := by
    refine (LSubgroup.commutator_mono hz1_le le_rfl).trans (LSubgroup.commutator_le.mpr fun x ↦ ?_)
    refine LSubgroup.commSet_le (fun y z hyz ↦ ?_) (fun _ ↦ by
      rw [htail]; exact inf_le_right.trans (by
        by_cases hx1 : x = 1
        · subst hx1; rw [unitNilMu.trivialSubgroup_one, hunit1]
          exact q14_le_q34.trans q34_le_1
        · rw [unitNilMu.trivialSubgroup_apply_of_ne_one hx1, htail]))
    by_cases hx1 : x = 1
    · subst hx1; have h1 : z1Bound 1 = 1 := by
        dsimp only [z1Bound]; rw [chain4_apply, chain4Fun_eq_v3 lBot.one_mem]
      exact (inf_le_inf (z1Bound.apply_le_one y) (unitNilMu.apply_le_one z)).trans
        (by rw [h1, hunit1, inf_idem, unitNilMu.trivialSubgroup_one, hunit1])
    · rw [unitNilMu.trivialSubgroup_apply_of_ne_one hx1, htail]; by_cases hyZ : y ∈ lZ
      · have hz2 : z.2 ≠ 1 := fun hz2 ↦ hx1 <| by
          rw [← hyz]; refine Prod.ext ?_ (by
            change ⁅y.2, z.2⁆ = 1; rw [Subgroup.mem_bot.mp hyZ.2, hz2, commutatorElement_one_left])
          change ⁅y.1, z.1⁆ = 1; rcases (zpowers_involution_mem_iff hr2 y.1).mp hyZ.1 with hy1 | hy1
          · rw [hy1, commutatorElement_one_left]
          · rw [hy1]; cases z.1 <;> rename_i j <;> fin_cases j <;> decide
        exact inf_le_right.trans (by rw [unitNilMu, chain4_apply,
          chain4Fun_eq_v0 lBot_le_lZ lZ_le_lD4 (fun h ↦ hz2 (Subgroup.mem_bot.mp h.2))])
      · exact inf_le_left.trans (by
          dsimp only [z1Bound]; rw [chain4_apply]; exact chain4Fun_le_v1 lBot_le_lZ lZ_le_lD4 le_rfl
            hyZ)
  have hz2_eq : LSubgroup.descendingCentralChain unitNilMu 2 = unitNilMu.trivialSubgroup :=
    le_antisymm hz2_le (LSubgroup.trivialSubgroup_le_descendingCentralChain _ 2)
  have hz1_ne : LSubgroup.descendingCentralChain unitNilMu 1 ≠ unitNilMu.trivialSubgroup := by
    intro heq
    let r1 : DihedralGroup 4 × Perm (Fin 2) := (DihedralGroup.r 1, 1)
    let sr0 : DihedralGroup 4 × Perm (Fin 2) := (DihedralGroup.sr 0, 1)
    have hμ_val : ∀ w : DihedralGroup 4, w ∉ Subgroup.zpowers (DihedralGroup.r 2) →
        unitNilMu (w, 1) = qHalf := fun w hw ↦ by
      rw [unitNilMu, chain4_apply]; apply chain4Fun_eq_v1 lBot_le_lZ; · exact fun h ↦ hw h.1
      · exact ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
    have hr1 := hμ_val (DihedralGroup.r 1)
      fun h ↦ absurd ((zpowers_involution_mem_iff hr2 _).mp h) (by decide)
    have hsr0 := hμ_val (DihedralGroup.sr 0)
      fun h ↦ absurd ((zpowers_involution_mem_iff hr2 _).mp h) (by decide)
    have hle : qHalf ≤ LSubgroup.descendingCentralChain unitNilMu 1 ⁅r1, sr0⁆ := by
      rw [LSubgroup.descendingCentralChain_succ, LSubgroup.descendingCentralChain_zero]
      exact (by rw [hr1, hsr0, inf_idem] : qHalf ≤ unitNilMu r1 ⊓ unitNilMu sr0).trans
        ((LSubgroup.le_commSet rfl).trans (LSubgroup.commSet_le_commutator _ _ ⁅r1, sr0⁆))
    rw [heq, unitNilMu.trivialSubgroup_apply_of_ne_one (fun h ↦ absurd (congrArg Prod.fst h)
      (by decide)), htail] at hle
    exact absurd (Subtype.coe_le_coe.mp hle) (by norm_num [qHalf, qQuarter])
  refine ⟨?_, hz1_ne, hz2_eq⟩
  rw [LSubgroup.isNilpotent_iff]
  exact ⟨fun h ↦ absurd (congrArg Subtype.val (htip.symm.trans (h.trans htail)))
    (by norm_num [qQuarter]), 2, hz2_eq⟩

/-- Joint intended-domain witness for nilpotent $L$-groups over `unitInterval`
(`CompletelyDistribLattice I`): `unitNilMu` is class-$2$ nilpotent, `unitNilEta` is four-valued
subnormal non-normal (hence not pronormal), and `unitNilTheta` is four-valued normal (hence
subnormal and pronormal). -/
theorem unit_nilpotent_joint_witness :
    let _ : CompletelyDistribLattice I := inferInstance
    unitNilMu.IsNilpotent ∧ unitNilEta (1, 1) = (1 : I) ∧
      unitNilEta (DihedralGroup.sr 0, 1) = qHalf ∧ unitNilEta (DihedralGroup.r 1, 1) = qThird ∧
      unitNilEta (1, Equiv.swap 0 1) = qQuarter ∧
      unitNilEta.IsSubnormalIn unitNilMu ∧ ¬ unitNilEta.IsNormalIn unitNilMu ∧
      ¬ unitNilEta.IsPronormalIn unitNilMu ∧
      unitNilTheta.IsNormalIn unitNilMu ∧ unitNilTheta.IsSubnormalIn unitNilMu ∧
      unitNilTheta.IsPronormalIn unitNilMu := by
  have hnil := unitNilMu_isNilpotent.1
  have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide
  have hsr : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 0 = 1 := by decide
  have hημ : unitNilEta ≤ unitNilMu := fun x ↦ by
    rw [unitNilEta, chain4_apply, unitNilMu, chain4_apply]; by_cases h1 : x ∈ lBot
    · rw [chain4Fun_eq_v3 h1, chain4Fun_eq_v3 h1]
    · by_cases h2 : x ∈ lS0
      · rw [chain4Fun_eq_v2 h1 h2]; by_cases hZ : x ∈ lZ
        · rw [chain4Fun_eq_v2 h1 hZ]; exact q12_le_q34
        · rw [chain4Fun_eq_v1 lBot_le_lZ hZ (lS0_le_lD4 h2)]
      · by_cases h3 : x ∈ lD4
        · rw [chain4Fun_eq_v1 lBot_le_lS0 h2 h3]; by_cases hZ : x ∈ lZ
          · rw [chain4Fun_eq_v2 h1 hZ]; exact q13_le_q34
          · rw [chain4Fun_eq_v1 lBot_le_lZ hZ h3]; exact qThird_le_qHalf
        · rw [chain4Fun_eq_v0 lBot_le_lS0 lS0_le_lD4 h3, chain4Fun_eq_v0 lBot_le_lZ lZ_le_lD4 h3]
  have hθμ : unitNilTheta ≤ unitNilMu :=
    chain4_le_of_le le_rfl le_rfl qThird_le_qHalf le_rfl le_rfl
  have hw_notD4 : ((1 : DihedralGroup 4), Equiv.swap (0 : Fin 2) 1) ∉ lD4 := fun h ↦
    absurd (Subgroup.mem_bot.mp h.2) (by decide)
  have htip_η : LSubset.tip (unitNilEta : _ → I) = LSubset.tip unitNilMu := by
    rw [unitNilEta, unitNilMu, chain4_tip, chain4_tip]
  have htail_η : LSubset.tail (unitNilEta : _ → I) = LSubset.tail unitNilMu := by
    rw [unitNilEta, unitNilMu, chain4_tail _ _ _ _ _ hw_notD4, chain4_tail _ _ _ _ _ hw_notD4]
  have hv1 : unitNilEta (1, 1) = (1 : I) := by
    rw [unitNilEta, chain4_apply, chain4Fun_eq_v3 (x := (1, 1)) lBot.one_mem]
  have hv2 : unitNilEta (DihedralGroup.sr 0, 1) = qHalf := by
    rw [unitNilEta, chain4_apply]; apply chain4Fun_eq_v2
    · exact fun h ↦ absurd (congrArg Prod.fst (Subgroup.mem_bot.mp h)) (by decide)
    · exact ⟨Subgroup.mem_zpowers _, Subgroup.one_mem _⟩
  have hv3 : unitNilEta (DihedralGroup.r 1, 1) = qThird := by
    rw [unitNilEta, chain4_apply]; apply chain4Fun_eq_v1 lBot_le_lS0
    · exact fun h ↦ absurd ((zpowers_involution_mem_iff hsr _).mp h.1) (by decide)
    · exact ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
  have hv4 : unitNilEta (1, Equiv.swap 0 1) = qQuarter := by
    rw [unitNilEta, chain4_apply, chain4Fun_eq_v0 lBot_le_lS0 lS0_le_lD4 hw_notD4]
  have hnot_norm : ¬ unitNilEta.IsNormalIn unitNilMu := fun hN ↦ by
    have hμg : unitNilMu (DihedralGroup.r 1, 1) = qHalf := by
      rw [unitNilMu, chain4_apply]; apply chain4Fun_eq_v1 lBot_le_lZ
      · exact fun h ↦ absurd ((zpowers_involution_mem_iff hr2 _).mp h.1) (by decide)
      · exact ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
    have hle := hN.2 (DihedralGroup.sr 0, 1) (DihedralGroup.r 1, 1)
    have heq : unitNilEta ((DihedralGroup.r 1, 1) * (DihedralGroup.sr 0, 1) *
        (DihedralGroup.r 1, 1)⁻¹) = qThird := by
      rw [unitNilEta, chain4_apply]; apply chain4Fun_eq_v1 lBot_le_lS0
      · exact fun h ↦ absurd ((zpowers_involution_mem_iff hsr _).mp h.1) (by decide)
      · exact ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
    rw [hv2, hμg, inf_idem, heq] at hle
    exact absurd (Subtype.coe_le_coe.mp hle) (by norm_num [qHalf, qThird])
  have hnorm_θ : unitNilTheta.IsNormalIn unitNilMu := ⟨hθμ, fun x g ↦
    (inf_le_inf_left _ le_top).trans ((chain4_normal lBot_le_lZ lZ_le_lD4 Subgroup.normal_bot
      (prod_normal zpowers_r2_normal Subgroup.normal_bot)
      (prod_normal Subgroup.normal_top Subgroup.normal_bot)
      qQuarter_le_qThird q13_le_q34 q34_le_1).2 x g)⟩
  exact ⟨hnil, hv1, hv2, hv3, hv4, LSubgroup.IsSubnormalIn.of_isNilpotent hnil hημ htip_η htail_η,
    hnot_norm, fun hp ↦ hnot_norm ((LSubgroup.IsPronormalIn.isNormalIn_iff_of_isNilpotent
      hnil hημ htip_η htail_η).mpr hp), hnorm_θ, hnorm_θ.isSubnormalIn, hnorm_θ.isPronormalIn⟩

/-! #### 3C. Maximal Witness over `Bool` and Upper Well-Ordered Level-Cut Witness over `Fin 4` -/

/-- Characteristic $L$-subgroup of `d4One` over `Bool`. -/
@[expose] noncomputable def boolMaximalEta : LSubgroup (Perm (Fin 4)) Bool :=
  LSubgroup.ofSubgroup d4One

/-- Joint witness over `Bool` (`CompletelyDistribLattice Bool`): `boolMaximalEta` is maximal in
`⊤`, hence pronormal in `⊤`, and is not normal in `⊤`. -/
theorem bool_maximal_witness :
    let _ : CompletelyDistribLattice Bool := inferInstance
    boolMaximalEta.IsMaximalIn ⊤ ∧
      boolMaximalEta.IsPronormalIn ⊤ ∧ ¬ boolMaximalEta.IsNormalIn ⊤ := by
  have hnot_s01 : Equiv.swap (0 : Fin 4) 1 ∉ d4One := fun h ↦
    absurd ((mem_d4One_iff _).mp h 0) (by decide)
  have hmax : boolMaximalEta.IsMaximalIn ⊤ := by
    refine ⟨⟨le_top, ⟨1, Equiv.swap 0 1, by
      rw [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_mem d4One.one_mem,
        LSubgroup.ofSubgroup_apply_of_notMem hnot_s01]; decide⟩, fun hEq ↦ ?_⟩, fun θ hle _ ↦ ?_⟩
    · have h1 := congrArg (fun ν : LSubgroup (Perm (Fin 4)) Bool ↦ ν (Equiv.swap 0 1)) hEq
      rw [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_notMem hnot_s01, LSubgroup.top_apply] at h1
      exact Bool.false_ne_true h1
    · by_cases htop : ∀ g : Perm (Fin 4), θ g = true
      · right; ext g; exact htop g
      · push Not at htop; obtain ⟨g₀, hg₀⟩ := htop
        have htrue : (true : Bool) ≤ θ 1 := by
          have h1 := hle 1
          rwa [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_mem d4One.one_mem] at h1
        have hco : d4One ≤ θ.levelSubgroup true htrue := fun x hx ↦ by
          have h1 := hle x; rwa [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_mem hx] at h1
        rcases eq_or_lt_of_le hco with hEq | hlt
        · left; ext x; by_cases hx : x ∈ d4One
          · have h1 := hle x; rw [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_mem hx] at h1
            rw [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_mem hx]; exact le_antisymm le_top h1
          · cases htx : θ x
            · rw [boolMaximalEta, LSubgroup.ofSubgroup_apply_of_notMem hx]; rfl
            · exact absurd (hEq ▸ LSubgroup.mem_levelSubgroup_iff.mpr (le_of_eq htx.symm)) hx
        · exfalso
          have hg₀' : g₀ ∈ θ.levelSubgroup true htrue :=
            (d4One_isCoatom.2 _ hlt).symm ▸ Subgroup.mem_top g₀
          rw [LSubgroup.mem_levelSubgroup_iff] at hg₀'
          exact hg₀ (eq_top_iff.mpr hg₀')
  exact ⟨hmax, hmax.isPronormalIn, LSubgroup.permFinFour_dihedral_ofSubgroup_pronormal_not_normal.2⟩

/-- Four-valued parent $L$-subgroup `fin4Mu` on `Perm (Fin 4) × Perm (Fin 2)` over `Fin 4`. -/
noncomputable def fin4Mu : LSubgroup (Perm (Fin 4) × Perm (Fin 2)) (Fin 4) :=
  chain4 kBot_le_kV4 kV4_le_kS4
    (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)

/-- Four-valued pronormal non-normal $L$-subgroup `fin4Eta ≤ fin4Mu` over `Fin 4`. -/
noncomputable def fin4Eta : LSubgroup (Perm (Fin 4) × Perm (Fin 2)) (Fin 4) :=
  chain4 kBot_le_kV4 kV4_le_kD1
    (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3)

/-- Pointwise evaluation of `fin4Mu`. -/
lemma fin4Mu_apply (x : Perm (Fin 4) × Perm (Fin 2)) :
    fin4Mu x = @ite (Fin 4) (x = 1) (Classical.propDecidable _) 3
      (@ite (Fin 4) (x.1 ∈ kleinFour ∧ x.2 = 1) (Classical.propDecidable _) 2
        (@ite (Fin 4) (x.2 = 1) (Classical.propDecidable _) 1 0)) := by
  classical simp [fin4Mu, chain4_apply, chain4Fun, kBot, kV4, kS4]
  split_ifs <;> simp_all [Subgroup.mem_prod]

/-- Pointwise evaluation of `fin4Eta`. -/
lemma fin4Eta_apply (x : Perm (Fin 4) × Perm (Fin 2)) :
    fin4Eta x = @ite (Fin 4) (x = 1) (Classical.propDecidable _) 3
      (@ite (Fin 4) (x.1 ∈ kleinFour ∧ x.2 = 1) (Classical.propDecidable _) 2
        (@ite (Fin 4) (x.1 ∈ d4One ∧ x.2 = 1) (Classical.propDecidable _) 1 0)) := by
  classical simp [fin4Eta, chain4_apply, chain4Fun, kBot, kV4, kD1]
  split_ifs <;> simp_all [Subgroup.mem_prod]

private lemma fin4Eta_one : fin4Eta 1 = (3 : Fin 4) := by
  rw [fin4Eta, chain4_apply, chain4Fun_eq_v3 (x := 1) kBot.one_mem]
private lemma fin4Mu_one : fin4Mu 1 = (3 : Fin 4) := by
  rw [fin4Mu, chain4_apply, chain4Fun_eq_v3 (x := 1) kBot.one_mem]

/-- Upper well-ordered level-cut witness over `Fin 4` (`CompletelyDistribLattice (Fin 4)`):
`fin4Eta` is four-valued pronormal non-normal in `fin4Mu`, `Fin 4` satisfies the upper
well-ordering condition, every level subgroup `fin4Eta.levelSubgroup t _` is pronormal in
`fin4Mu.levelSubgroup t _`, and at level `1` the cut subgroup is non-normal. -/
theorem fin4_level_witness :
    let _ : CompletelyDistribLattice (Fin 4) := inferInstance
    (∀ S : Set (Fin 4), S.Nonempty → sSup S ∈ S) ∧ fin4Eta (1, 1) = (3 : Fin 4) ∧
      fin4Eta (Equiv.swap 0 1 * Equiv.swap 2 3, 1) = (2 : Fin 4) ∧
      fin4Eta (Equiv.swap 1 3, 1) = (1 : Fin 4) ∧ fin4Eta (1, Equiv.swap 0 1) = (0 : Fin 4) ∧
      fin4Eta.IsPronormalIn fin4Mu ∧ ¬ fin4Eta.IsNormalIn fin4Mu ∧
      (∀ (t : Fin 4) (ht : t ≤ fin4Eta 1),
        (fin4Eta.levelSubgroup t ht).IsPronormalIn
          (fin4Mu.levelSubgroup t (ht.trans (by rw [fin4Eta_one, fin4Mu_one])))) ∧
      ¬ ((fin4Eta.levelSubgroup (1 : Fin 4) (by rw [fin4Eta_one]; decide)).subgroupOf
        (fin4Mu.levelSubgroup (1 : Fin 4) (by rw [fin4Mu_one]; decide))).Normal := by
  have huwo : ∀ S : Set (Fin 4), S.Nonempty → sSup S ∈ S := fun S ⟨x₀, hx₀⟩ ↦ by
    classical
    let F : Finset (Fin 4) := Finset.univ.filter (· ∈ S)
    have hF : F.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    have hm : F.max' hF ∈ S := (Finset.mem_filter.mp (F.max'_mem hF)).2
    have hle : ∀ y ∈ S, y ≤ F.max' hF := fun y hy ↦
      Finset.le_max' F y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
    exact (le_antisymm (sSup_le hle) (le_sSup hm)).symm ▸ hm
  let h01 : (0 : Fin 4) ≤ 1 := by decide
  let h12 : (1 : Fin 4) ≤ 2 := by decide
  let h23 : (2 : Fin 4) ≤ 3 := by decide
  have hprn : fin4Eta.IsPronormalIn fin4Mu := s4Prod_chain4_isPronormalIn h01 h12 h23
  have hv := s4Prod_chain4_values h01 h12 h23
  refine ⟨huwo, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hprn,
    s4Prod_chain4_not_isNormalIn h01 h12 h23 (by decide),
    fun t ht ↦ hprn.levelSubgroup huwo t ht, fun hN ↦ ?_⟩
  have hv3 : fin4Eta (Equiv.swap 1 3, 1) = (1 : Fin 4) := hv.2.2.1
  have hconj := (Subgroup.normal_subgroupOf_iff (fun z hz ↦ by
    rw [LSubgroup.mem_levelSubgroup_iff] at hz ⊢
    exact hz.trans (s4Prod_chain4_le h01 h12 h23 z))).mp hN (Equiv.swap 1 3, 1) (Equiv.swap 0 1, 1)
    (by rw [LSubgroup.mem_levelSubgroup_iff, hv3])
    (by rw [LSubgroup.mem_levelSubgroup_iff, fin4Mu, chain4_apply]; rw [chain4Fun_eq_v1 kBot_le_kV4]
        · intro h; rw [kV4, Subgroup.mem_prod, mem_kleinFour_iff] at h; exact absurd h.1 (by decide)
        · exact ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩)
  rw [LSubgroup.mem_levelSubgroup_iff, fin4Eta, chain4_apply] at hconj
  rw [chain4Fun_eq_v0 kBot_le_kV4 kV4_le_kD1
    (fun h ↦ absurd ((mem_d4One_iff _).mp h.1 0) (by decide))] at hconj
  exact absurd hconj (by decide)

end JointWitnesses

end Papers.arxiv_2506_21652
