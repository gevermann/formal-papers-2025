module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Hozzová, Nikolaj Bjørner, "Synthesiz3
   This: an SMT-Based Approach for Synthesis with Uncomputable Symbols", arXiv:2504.16536,
   https://arxiv.org/abs/2504.16536. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16536.ExistentialProjection
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synthesizing Unique Functions in EUF, LRA, and EUF + LRA (Section 5, Part 1)

This module formalizes Sections 5.1, 5.2, and the calculus, soundness, finite saturation, and
printed-rule counterexample of Section 5.3 of Hozzová and Bjørner (arXiv:2504.16536):

* **Section 5.1 (EUF unique realizers)**: soundness of E-graph justification extraction
  (`euf_unique_realizer_sound`) and **Example 10** (`example_10_euf_unique_realizer_missed`,
  lines 867–870: `Σ = {a, b}`, `L = {y ≄ b, a ≄ b}` has unique realizer `a` yet `rep_c(y) = ⊥`).
* **Section 5.2 (LRA dual tableau normal form)**: `DualTableau`, `VarBounds`, feasibility,
  fixed variables, and all three LRA variable reductions (`lra_reduction_tight_bounds`,
  `lra_reduction_fixed_infeasible`, `DualTableau.pivot` / `lra_reduction_pivot`, lines 872–900).
* **Section 5.3 (EUF + LRA unique-solution calculus)**:
  * Computable EUF + LRA term language `CompTerm` and ordered-field models `EUFLRAModel` (covering
    both `ℝ` and `Hyperreal` `ℝ*`).
  * The 5-rule calculus `EufLraDerives` (`Rep`, `Fixed`, `Cong`, `Gauss`, plus derived `Sum` rule)
    with the intended Gaussian-elimination direction (lines 899, 947–957).
  * **Counterexample to the printed swapped `Gauss` rule** (lines 930–936):
    `proposition_4_printed_gauss_counterexample` proves that under the literal printed rule
    (`E, T', B ⊢ t ↝ t'` concluding `E, T, B ⊢ ∑ aᵢ tᵢ ↝ t'`), `T = {y = c₁ + c₂}` cannot derive
    any computable solution for `y`.
  * **Soundness** over both `ℝ` (`eufLraDerives_sound_real`) and `Hyperreal`
    (`eufLraDerives_sound_hyperreal`, transferring `IsFixed` via `Hyperreal.ofSeq`).
  * **Finite saturation** (`eufLraDerives_finite_saturation`): every derivation has an equivalent
    derivation of bounded Gauss-rank depth (`≤ Fintype.card V - finrank ℝ W`) and congruence
    depth (`≤ Fintype.card V`).

Completeness (over both `Hyperreal` `ℝ*` and standard `ℝ`) and the full equivalence of
**Proposition 4** (`prop:euf-lra-unique`) are proved in
`Papers.arxiv_2504_16536.UniqueFunctionsComplete`.

## Main definitions

* `Papers.arxiv_2504_16536.DualTableau` and `Papers.arxiv_2504_16536.VarBounds`
* `Papers.arxiv_2504_16536.CompTerm`
* `Papers.arxiv_2504_16536.EUFGraph`
* `Papers.arxiv_2504_16536.EUFLRAModel`
* `Papers.arxiv_2504_16536.EufLraDerives`
* `Papers.arxiv_2504_16536.PrintedGaussDerives`

## Main results

* `Papers.arxiv_2504_16536.euf_unique_realizer_sound`
* `Papers.arxiv_2504_16536.example_10_euf_unique_realizer_missed`
* `Papers.arxiv_2504_16536.lra_reduction_tight_bounds`,
  `Papers.arxiv_2504_16536.lra_reduction_fixed_infeasible`,
  `Papers.arxiv_2504_16536.lra_reduction_pivot`
* `Papers.arxiv_2504_16536.proposition_4_printed_gauss_counterexample`
* `Papers.arxiv_2504_16536.eufLraDerives_sound_real` and
  `Papers.arxiv_2504_16536.eufLraDerives_sound_hyperreal`
* `Papers.arxiv_2504_16536.eufLraDerives_finite_saturation`

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Section 5.1: EUF Unique Realizers and Example 10 (lines 853–870) -/

/-- **Section 5.1 (EUF Justification Extraction Soundness, lines 856–863)**:
in an EUF E-graph `E` built from a satisfiable literal conjunction `ls`, if `y` is equivalent in
`E` to a term `t` with computable representative `r = rep_c(y)`, then the justification
`J := E.justify y t` is consistent (satisfied by any model of `ls`), entails `y ≃ r` in every
model, and yields the valid `∃MBPR` `⟨J[r/y], r⟩` for `conjLiterals J`. -/
theorem euf_unique_realizer_sound {L_c : Language.{u, v}}
    (ls : List (Literal L_c Unit))
    (M : CompModel.{u, v, u} L_c) (a : M.carrier) (hMa : M.ModelsAt (conjLiterals ls) a)
    (E : EGraph (literalSubterms ls) (subtermClosed_literalSubterms ls))
    (hassert : ∀ ℓ ∈ E.asserted, ℓ ∈ ls)
    (r : L_c.Term Empty) (hr_mem : r.relabel Empty.elim ∈ literalSubterms ls)
    (hrel : E.rel ⟨Term.var (), var_mem_literalSubterms ls⟩ ⟨r.relabel Empty.elim, hr_mem⟩) :
    let J := E.justify ⟨Term.var (), var_mem_literalSubterms ls⟩
      ⟨r.relabel Empty.elim, hr_mem⟩ hrel
    (∀ N : CompModel.{u, v, u} L_c, ∀ b : N.carrier,
      N.ModelsAt (conjLiterals J) b → b = N.evalTerm r) ∧
    IsEMBPR (allModels.{u, v, u} L_c) (conjLiterals J) (substYComp (conjLiterals J) r) r := by
  intro J
  have hreal_r : ∀ (N : CompModel.{u, v, u} L_c) (b : N.carrier),
      (r.relabel Empty.elim).realize (fun _ : Unit => b) = N.evalTerm r := by
    intro N b
    rw [CompModel.evalTerm_eq, Term.realize_relabel]
    congr 1; funext e; exact Empty.elim e
  have hentail : ∀ (N : CompModel.{u, v, u} L_c) (b : N.carrier),
      N.ModelsAt (conjLiterals J) b → b = N.evalTerm r := by
    intro N b hNb
    have hEq := E.justify_sound ⟨Term.var (), var_mem_literalSubterms ls⟩
      ⟨r.relabel Empty.elim, hr_mem⟩ hrel N b hNb
    simpa [hreal_r N b] using hEq
  refine ⟨hentail, ?_⟩
  rw [isEMBPR_iff]
  refine ⟨isQF_substYComp (isQF_conjLiterals J) r, ?_,
    fun N _ hN => (modelsSentence_substYComp_iff N _ r).mp hN⟩
  rw [isSatSentence_iff]
  have hMJ : M.ModelsAt (conjLiterals J) a := by
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hMa ⊢
    intro ℓ hℓ
    exact hMa ℓ (hassert ℓ (E.justify_subset _ _ hrel ℓ hℓ))
  have ha_eq : a = M.evalTerm r := hentail M a hMJ
  refine ⟨M, mem_allModels M, (modelsSentence_substYComp_iff M _ r).mpr ?_⟩
  rwa [← ha_eq]

/-- Signature `{a, b}` (two constants) for Example 10 (lines 867–870). -/
@[expose]
def ex10Lang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- **Example 10 (lines 867–870)**:
for `Σ = {a, b}` and `L := { y ≄ b, a ≄ b }`:
1. `a` is the UNIQUE computable realizer for `y` modulo `L`: `⟨L[a/y], a⟩` is an `∃MBPR`, and
   every closed computable term `r : ex10Lang.Term Empty` with `L[r/y]` satisfiable equals `a`.
2. Yet for the congruence closure of `L`'s equalities, every computable representative function
   `rep` (Definition 6) satisfies `rep(y) = none` (`rep_c(y) = ⊥`). -/
theorem example_10_euf_unique_realizer_missed :
    let aT : ex10Lang.Term Empty := Term.func (l := 0) false Fin.elim0
    let bT : ex10Lang.Term Empty := Term.func (l := 0) true Fin.elim0
    let aU : ex10Lang.Term Unit := aT.relabel Empty.elim
    let bU : ex10Lang.Term Unit := bT.relabel Empty.elim
    let ls : List (Literal ex10Lang Unit) := [Literal.neq (Term.var ()) bU, Literal.neq aU bU]
    IsEMBPR (allModels.{0, 0, 0} ex10Lang) (conjLiterals ls)
      (substYComp (conjLiterals ls) aT) aT ∧
    (∀ r : ex10Lang.Term Empty,
      IsSatSentence (allModels.{0, 0, 0} ex10Lang) (substYComp (conjLiterals ls) r) → r = aT) ∧
    (∀ rep : literalSubterms ls → Option (ex10Lang.Term Empty),
      IsComputableRep (literalSubterms ls) (subtermClosed_literalSubterms ls)
        (congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
          (literalEqPairs ls)) rep →
      rep ⟨Term.var (), var_mem_literalSubterms ls⟩ = none) := by
  intro aT bT aU bU ls
  have hreal_aU : ∀ (N : CompModel.{0, 0, 0} ex10Lang) (x : N.carrier),
      aU.realize (fun _ => x) = N.evalTerm aT := by
    intro N x; rw [CompModel.evalTerm_eq]; simp only [aU, Term.realize_relabel]
    congr 1; funext e; exact Empty.elim e
  have hreal_bU : ∀ (N : CompModel.{0, 0, 0} ex10Lang) (x : N.carrier),
      bU.realize (fun _ => x) = N.evalTerm bT := by
    intro N x; rw [CompModel.evalTerm_eq]; simp only [bU, Term.realize_relabel]
    congr 1; funext e; exact Empty.elim e
  have hls_iff : ∀ (N : CompModel.{0, 0, 0} ex10Lang) (x : N.carrier),
      N.ModelsAt (conjLiterals ls) x ↔
        x ≠ N.evalTerm bT ∧ N.evalTerm aT ≠ N.evalTerm bT := by
    intro N x
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Literal.realize_neq_iff, hreal_aU N x, hreal_bU N x]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1a: `a` yields an `∃MBPR`.
    rw [isEMBPR_iff]
    refine ⟨isQF_substYComp (isQF_conjLiterals ls) aT, ?_,
      fun N _ hN => (modelsSentence_substYComp_iff N _ aT).mp hN⟩
    rw [isSatSentence_iff]
    let M : CompModel.{0, 0, 0} ex10Lang :=
      { carrier := Bool, nonempty := ⟨false⟩
        struc :=
          { funMap := fun {n} fn _ => match n, fn with | 0, b => b
            RelMap := fun r => PEmpty.elim r } }
    refine ⟨M, mem_allModels M, (modelsSentence_substYComp_iff M _ aT).mpr ?_⟩
    rw [hls_iff, CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    exact ⟨by change false ≠ true; decide, by change false ≠ true; decide⟩
  · -- Part 1b: every satisfiable realizer equals `a`.
    intro r hsat
    rw [isSatSentence_iff] at hsat
    obtain ⟨N, _, hNr⟩ := hsat
    have hNat := (hls_iff N (N.evalTerm r)).mp ((modelsSentence_substYComp_iff N _ r).mp hNr)
    cases r with
    | var e => exact Empty.elim e
    | func fn ts =>
        cases ‹ℕ› with
        | zero =>
            have hts : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
            subst hts
            cases fn with
            | false => rfl
            | true => exact absurd rfl hNat.1
        | succ _ => exact PEmpty.elim fn
  · -- Part 2: `rep(y) = none` because `literalEqPairs ls = ∅`.
    intro rep hrep
    by_contra hne
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨n, f, ts, hts, _, hrt, _, _⟩ := hrep.witness ⟨Term.var (), _⟩ c hc
    have hEmpty : ∀ x y : literalSubterms ls,
        congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
          (literalEqPairs ls) x y → x = y := by
      refine congClosureSetoid_le _ _ _ (Setoid.ker id) (isCongruenceRel_ker_id _ _) ?_
      intro p hp
      have hmem : Literal.eq p.1.1 p.2.1 ∈ ls := (mem_literalEqPairs_iff ls p).mp hp
      simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · cases h1
      · cases h2
    have hEq := congrArg Subtype.val (hEmpty _ _ hrt)
    cases hEq

/-! ### Section 5.2: LRA Dual Tableau Normal Form and Variable Reductions (lines 872–900) -/

/-- **LRA Dual Tableau `T` (lines 876–882)**:
disjoint sets of basic (`basic`, `ℬ`) and non-basic (`nonbasic`, `𝒩`) variables over a finite
variable set `V`, together with solved rows `x_b = ∑_{i ∈ 𝒩} a_{bi} x_i` for each `b ∈ ℬ`. -/
structure DualTableau (V : Type*) [DecidableEq V] where
  /-- Basic variables `ℬ`. -/
  basic : Finset V
  /-- Non-basic variables `𝒩`. -/
  nonbasic : Finset V
  /-- `ℬ` and `𝒩` are disjoint. -/
  disjoint : Disjoint basic nonbasic
  /-- Row coefficients `a_{bi}` for `b ∈ ℬ`, `i ∈ 𝒩`. -/
  coeff : V → V → ℝ

/-- Valuation `x : V → ℝ` satisfies the dual tableau `T` (line 891). -/
def DualTableau.Satisfies {V : Type*} [DecidableEq V] (T : DualTableau V) (x : V → ℝ) : Prop :=
  ∀ b ∈ T.basic, x b = ∑ i ∈ T.nonbasic, T.coeff b i * x i

theorem DualTableau.satisfies_iff {V : Type*} [DecidableEq V] (T : DualTableau V) (x : V → ℝ) :
    T.Satisfies x ↔ ∀ b ∈ T.basic, x b = ∑ i ∈ T.nonbasic, T.coeff b i * x i := by
  rfl

/-- **Variable Bounds `B` (lines 883–885)**:
lower bounds `lo(x) ∈ {-∞} ∪ ℝ` (`WithBot ℝ`) and upper bounds `hi(x) ∈ {+∞} ∪ ℝ` (`WithTop ℝ`)
on every variable `x ∈ V`. -/
structure VarBounds (V : Type*) where
  /-- Lower bound `lo(v) ∈ {-∞} ∪ ℝ`. -/
  lo : V → WithBot ℝ
  /-- Upper bound `hi(v) ∈ {+∞} ∪ ℝ`. -/
  hi : V → WithTop ℝ

/-- Valuation `x : V → ℝ` satisfies the bounds `B` (`lo(v) ≤ x(v) ≤ hi(v)` for all `v`). -/
def VarBounds.Satisfies {V : Type*} (B : VarBounds V) (x : V → ℝ) : Prop :=
  ∀ v : V, B.lo v ≤ (x v : WithBot ℝ) ∧ (x v : WithTop ℝ) ≤ B.hi v

theorem VarBounds.satisfies_iff {V : Type*} (B : VarBounds V) (x : V → ℝ) :
    B.Satisfies x ↔ ∀ v : V, B.lo v ≤ (x v : WithBot ℝ) ∧ (x v : WithTop ℝ) ≤ B.hi v := by
  rfl

/-- A variable `v` is fixed to `c : ℝ` by a linear subspace `W` and bounds `B` (line 898). -/
def IsFixed {V : Type*} (W : Submodule ℝ (V → ℝ)) (B : VarBounds V) (v : V) (c : ℝ) : Prop :=
  ∀ x : V → ℝ, x ∈ W → B.Satisfies x → x v = c

theorem isFixed_iff {V : Type*} (W : Submodule ℝ (V → ℝ)) (B : VarBounds V) (v : V) (c : ℝ) :
    IsFixed W B v c ↔ ∀ x : V → ℝ, x ∈ W → B.Satisfies x → x v = c := by
  rfl

/-- Solution subspace of a dual tableau `T`. -/
def DualTableau.toSubmodule {V : Type*} [DecidableEq V] (T : DualTableau V) :
    Submodule ℝ (V → ℝ) where
  carrier := {x | T.Satisfies x}
  add_mem' {x y} hx hy b hb := by
    simp only [Pi.add_apply, hx b hb, hy b hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  zero_mem' b _ := by simp
  smul_mem' r {x} hx b hb := by
    simp only [Pi.smul_apply, smul_eq_mul, hx b hb, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)

theorem DualTableau.mem_toSubmodule_iff {V : Type*} [DecidableEq V]
    (T : DualTableau V) (x : V → ℝ) :
    x ∈ T.toSubmodule ↔ T.Satisfies x := by
  rfl

/-- **LRA Reduction 1 (tight bounds `lo(v) = hi(v) = c`, line 897)**:
if `B.lo v = c` and `B.hi v = c`, then `v` is fixed at `c` for any tableau `T`. -/
theorem lra_reduction_tight_bounds {V : Type*} [DecidableEq V]
    (T : DualTableau V) (B : VarBounds V) (v : V) (c : ℝ)
    (hlo : B.lo v = (c : WithBot ℝ)) (hhi : B.hi v = (c : WithTop ℝ)) :
    IsFixed T.toSubmodule B v c := by
  intro x _ hB
  obtain ⟨h1, h2⟩ := hB v
  rw [hlo, WithBot.coe_le_coe] at h1
  rw [hhi, WithTop.coe_le_coe] at h2
  exact le_antisymm h2 h1

/-- **LRA Reduction 2 (infeasibility of `x_v > val(v) ∨ x_v < val(v)`, line 898)**:
`(x_v > val(v) ∨ x_v < val(v)) ∧ T ∧ B` is infeasible if and only if `v` is fixed at `val(v)`. -/
theorem lra_reduction_fixed_infeasible {V : Type*} [DecidableEq V]
    (T : DualTableau V) (B : VarBounds V) (val : V → ℝ) (v : V) :
    (∀ x : V → ℝ, T.Satisfies x → B.Satisfies x → ¬ (x v > val v ∨ x v < val v)) ↔
      IsFixed T.toSubmodule B v (val v) := by
  constructor
  · intro h x hx hB
    have hnot := h x hx hB
    push Not at hnot
    exact le_antisymm hnot.1 hnot.2
  · intro hfix x hx hB hne
    have hEq := hfix x hx hB
    rcases hne with hgt | hlt
    · exact (ne_of_gt hgt) hEq
    · exact (ne_of_lt hlt) hEq

/-- **Dual Tableau Pivot Operation (line 899)**:
pivoting a non-basic variable `n ∈ 𝒩` into the basis using basic row `b ∈ ℬ` with pivot
coefficient `a := T.coeff b n ≠ 0`. -/
noncomputable def DualTableau.pivot {V : Type*} [DecidableEq V] (T : DualTableau V)
    (b n : V) (hb : b ∈ T.basic) (hn : n ∈ T.nonbasic) (_ha : T.coeff b n ≠ 0) :
    DualTableau V where
  basic := insert n (T.basic.erase b)
  nonbasic := insert b (T.nonbasic.erase n)
  disjoint := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_insert.mp hv1 with rfl | hv1'
    · rcases Finset.mem_insert.mp hv2 with hnb | hv2'
      · exact Finset.disjoint_left.mp T.disjoint hb (hnb ▸ hn)
      · exact (Finset.mem_erase.mp hv2').1 rfl
    · rcases Finset.mem_insert.mp hv2 with rfl | hv2'
      · exact (Finset.mem_erase.mp hv1').1 rfl
      · exact Finset.disjoint_left.mp T.disjoint
          (Finset.mem_erase.mp hv1').2 (Finset.mem_erase.mp hv2').2
  coeff r j :=
    let a := T.coeff b n
    if r = n then
      if j = b then a⁻¹ else -(T.coeff b j / a)
    else
      if j = b then T.coeff r n / a else T.coeff r j - T.coeff r n * (T.coeff b j / a)

/-- **LRA Reduction 3 (Pivot Equivalence, line 899)**:
pivoting `n ∈ 𝒩` with basic row `b ∈ ℬ` (`T.coeff b n ≠ 0`) preserves the exact solution set of
`T` and places `n` into solved form `x_n = (1/a) x_b - ∑_{j ∈ 𝒩 \ {n}} (a_{bj}/a) x_j`. -/
theorem lra_reduction_pivot {V : Type*} [DecidableEq V] (T : DualTableau V)
    (b n : V) (hb : b ∈ T.basic) (hn : n ∈ T.nonbasic) (ha : T.coeff b n ≠ 0) (x : V → ℝ) :
    (T.pivot b n hb hn ha).Satisfies x ↔ T.Satisfies x := by
  have hbn : b ≠ n := fun h => Finset.disjoint_left.mp T.disjoint hb (h ▸ hn)
  have hnb : n ≠ b := hbn.symm
  have hb_notin : b ∉ T.nonbasic.erase n := fun h =>
    Finset.disjoint_left.mp T.disjoint hb (Finset.mem_erase.mp h).2
  have hrow_n :
      (x n = ∑ i ∈ insert b (T.nonbasic.erase n),
        (T.pivot b n hb hn ha).coeff n i * x i) ↔
      (x b = ∑ i ∈ T.nonbasic, T.coeff b i * x i) := by
    rw [Finset.sum_insert hb_notin, ← Finset.add_sum_erase _ _ hn]
    simp only [DualTableau.pivot, ↓reduceIte]
    have hsum : ∑ i ∈ T.nonbasic.erase n,
        (if i = b then (T.coeff b n)⁻¹ else -(T.coeff b i / T.coeff b n)) * x i =
        -(∑ i ∈ T.nonbasic.erase n, T.coeff b i * x i) / T.coeff b n := by
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hib : i ≠ b := fun h => hb_notin (h ▸ hi)
      simp only [hib, ↓reduceIte]
      ring
    rw [hsum]
    constructor
    · intro h
      have hmul := congrArg (· * T.coeff b n) h
      have h1 : x n * T.coeff b n =
          x b - ∑ i ∈ T.nonbasic.erase n, T.coeff b i * x i := by
        have := hmul
        field_simp [ha] at this ⊢
        linarith
      linarith
    · intro h
      field_simp [ha]
      linarith
  have hrow_other : ∀ r ∈ T.basic.erase b,
      x b = ∑ i ∈ T.nonbasic, T.coeff b i * x i →
      ((x r = ∑ i ∈ insert b (T.nonbasic.erase n),
          (T.pivot b n hb hn ha).coeff r i * x i) ↔
        (x r = ∑ i ∈ T.nonbasic, T.coeff r i * x i)) := by
    intro r hr hxb
    have hrn : r ≠ n := fun h =>
      Finset.disjoint_left.mp T.disjoint (Finset.mem_erase.mp hr).2 (h ▸ hn)
    have hxn : x n = (x b - ∑ i ∈ T.nonbasic.erase n, T.coeff b i * x i) / T.coeff b n := by
      rw [← Finset.add_sum_erase _ _ hn] at hxb
      field_simp [ha]
      linarith
    rw [Finset.sum_insert hb_notin, ← Finset.add_sum_erase _ _ hn]
    simp only [DualTableau.pivot, hrn, ↓reduceIte]
    have hsum : ∑ i ∈ T.nonbasic.erase n,
        (if i = b then T.coeff r n / T.coeff b n
         else T.coeff r i - T.coeff r n * (T.coeff b i / T.coeff b n)) * x i =
        (∑ i ∈ T.nonbasic.erase n, T.coeff r i * x i) -
          (T.coeff r n / T.coeff b n) * (∑ i ∈ T.nonbasic.erase n, T.coeff b i * x i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hib : i ≠ b := fun h => hb_notin (h ▸ hi)
      simp only [hib, ↓reduceIte]
      ring
    rw [hsum, hxn]
    have hEq : T.coeff r n / T.coeff b n * x b +
        ((∑ i ∈ T.nonbasic.erase n, T.coeff r i * x i) -
          T.coeff r n / T.coeff b n * ∑ i ∈ T.nonbasic.erase n, T.coeff b i * x i) =
        T.coeff r n * ((x b - ∑ i ∈ T.nonbasic.erase n, T.coeff b i * x i) / T.coeff b n) +
          ∑ i ∈ T.nonbasic.erase n, T.coeff r i * x i := by
      field_simp [ha]
      ring
    rw [hEq]
  constructor
  · intro hpiv r hr
    have hxb : x b = ∑ i ∈ T.nonbasic, T.coeff b i * x i :=
      hrow_n.mp (hpiv n (Finset.mem_insert_self n _))
    by_cases hrb : r = b
    · subst hrb; exact hxb
    · have hr' : r ∈ T.basic.erase b := Finset.mem_erase.mpr ⟨hrb, hr⟩
      exact (hrow_other r hr' hxb).mp (hpiv r (Finset.mem_insert_of_mem hr'))
  · intro hT r hr
    have hxb := hT b hb
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hrow_n.mpr hxb
    · exact (hrow_other r hr' hxb).mpr (hT r (Finset.mem_erase.mp hr').2)

/-! ### Section 5.3: EUF + LRA Term Language, Models, and Unique-Solution Calculus -/

/-- A computable EUF + LRA term (`T_c`) over computable function symbols `F` (with arities `ar`),
real constants, linear combinations, and function applications. -/
inductive CompTerm (F : Type*) (ar : F → ℕ) where
  /-- Constant real value `c`. -/
  | const (c : ℝ) : CompTerm F ar
  /-- Sum of two computable terms. -/
  | add (s t : CompTerm F ar) : CompTerm F ar
  /-- Scalar multiplication by a real coefficient `a`. -/
  | smul (a : ℝ) (t : CompTerm F ar) : CompTerm F ar
  /-- Computable function application `f(t₁, …, tₙ)`. -/
  | app (f : F) (args : Fin (ar f) → CompTerm F ar) : CompTerm F ar

/-- Linear combination `∑ v, a v • s v` built as a computable term (for a finite index type `V`). -/
noncomputable def CompTerm.linComb {F V : Type*} {ar : F → ℕ} [Fintype V]
    (a : V → ℝ) (s : V → CompTerm F ar) : CompTerm F ar :=
  Finset.univ.toList.foldr (fun v acc => CompTerm.add (CompTerm.smul (a v) (s v)) acc)
    (CompTerm.const 0)

/-- Evaluation of a computable EUF + LRA term in any ring `K` equipped with a ring homomorphism
`embed : ℝ →+* K` and interpretations `interp f : (Fin (ar f) → K) → K`. -/
def CompTerm.eval {F K : Type*} {ar : F → ℕ} [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K) : CompTerm F ar → K
  | .const c => embed c
  | .add s t => s.eval embed interp + t.eval embed interp
  | .smul a t => embed a * t.eval embed interp
  | .app f args => interp f (fun i => (args i).eval embed interp)

@[simp]
theorem CompTerm.eval_const {F K : Type*} {ar : F → ℕ} [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K) (c : ℝ) :
    (CompTerm.const (ar := ar) c).eval embed interp = embed c := by rfl

@[simp]
theorem CompTerm.eval_add {F K : Type*} {ar : F → ℕ} [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K) (s t : CompTerm F ar) :
    (CompTerm.add s t).eval embed interp = s.eval embed interp + t.eval embed interp := by rfl

@[simp]
theorem CompTerm.eval_smul {F K : Type*} {ar : F → ℕ} [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K) (a : ℝ) (t : CompTerm F ar) :
    (CompTerm.smul a t).eval embed interp = embed a * t.eval embed interp := by rfl

@[simp]
theorem CompTerm.eval_app {F K : Type*} {ar : F → ℕ} [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K)
    (f : F) (args : Fin (ar f) → CompTerm F ar) :
    (CompTerm.app f args).eval embed interp =
      interp f (fun i => (args i).eval embed interp) := by rfl

private theorem CompTerm.eval_foldr_add {F V K : Type*} {ar : F → ℕ} [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K)
    (a : V → ℝ) (s : V → CompTerm F ar) (l : List V) :
    (l.foldr (fun v acc => CompTerm.add (CompTerm.smul (a v) (s v)) acc)
      (CompTerm.const 0)).eval embed interp =
      (l.map (fun v => embed (a v) * (s v).eval embed interp)).sum := by
  induction l with
  | nil => simp
  | cons v rest ih => simp [ih]

theorem CompTerm.eval_linComb {F V K : Type*} {ar : F → ℕ} [Fintype V] [CommRing K]
    (embed : ℝ →+* K) (interp : ∀ f : F, (Fin (ar f) → K) → K)
    (a : V → ℝ) (s : V → CompTerm F ar) :
    (CompTerm.linComb a s).eval embed interp =
      ∑ v : V, embed (a v) * (s v).eval embed interp := by
  rw [CompTerm.linComb, CompTerm.eval_foldr_add, Finset.sum_eq_multiset_sum,
    ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

/-- Finite E-graph structure over term nodes `V` and computable functions `F` (`ar`), recording:
* congruence-preserving equivalence relation `eqRel`,
* computable function-application equations `E ⊢ t = f(args)`,
* a sound computable representative function `rep : V → Option (CompTerm F ar)`. -/
structure EUFGraph (F : Type*) (ar : F → ℕ) (V : Type*) where
  /-- E-graph equivalence relation on nodes `V`. -/
  eqRel : Setoid V
  /-- Recorded computable function applications `(f, t, args)` representing `E ⊢ t = f(args)`. -/
  apps : Set (Σ f : F, V × (Fin (ar f) → V))
  /-- Congruence closure of `eqRel` on `apps`. -/
  cong : ∀ (f : F) (t₁ t₂ : V) (a₁ a₂ : Fin (ar f) → V),
    ⟨f, t₁, a₁⟩ ∈ apps → ⟨f, t₂, a₂⟩ ∈ apps →
    (∀ i, eqRel (a₁ i) (a₂ i)) → eqRel t₁ t₂
  /-- Computable representative map `rep_c` on `V`. -/
  rep : V → Option (CompTerm F ar)
  /-- Soundness of `rep`: any `rep v = some s` is inductively witnessed by `apps` and `eqRel`. -/
  rep_sound : ∀ {K : Type} [CommRing K] (embed : ℝ →+* K)
      (interp : ∀ f : F, (Fin (ar f) → K) → K) (val : V → K),
      (∀ u w, eqRel u w → val u = val w) →
      (∀ f t args, ⟨f, t, args⟩ ∈ apps → val t = interp f (fun i => val (args i))) →
      ∀ v s, rep v = some s → val v = s.eval embed interp

/-- An ordered-field model `(val, interp)` of a combined EUF + LRA state `(E, W, B)` over a
linearly ordered field `K` with an order-preserving ring homomorphism `embed : ℝ →+*o K`
(instantiated at `ℝ` via `OrderRingHom.id ℝ` and at `Hyperreal` via `Hyperreal.coeRingHom`). -/
structure EUFLRAModel {F V : Type*} {ar : F → ℕ} [Fintype V]
    (E : EUFGraph F ar V) (W : Submodule ℝ (V → ℝ)) (B : VarBounds V)
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (embed : ℝ →+*o K) where
  /-- Assignment of term nodes `V` into `K`. -/
  val : V → K
  /-- Interpretation of computable function symbols `F` on `K`. -/
  interp : ∀ f : F, (Fin (ar f) → K) → K
  /-- Satisfies all equalities of `E`. -/
  satEq : ∀ u v, E.eqRel u v → val u = val v
  /-- Satisfies all function-application equations `t = f(args)` of `E`. -/
  satApp : ∀ f t args, ⟨f, t, args⟩ ∈ E.apps → val t = interp f (fun i => val (args i))
  /-- Satisfies all linear equations vanishing on `W` (`T`). -/
  satLin : ∀ c : V → ℝ, (∀ x ∈ W, ∑ v, c v * x v = 0) →
    ∑ v, embed (c v) * val v = 0
  /-- Satisfies all lower bounds of `B`. -/
  satLo : ∀ (v : V) (r : ℝ), B.lo v = (r : WithBot ℝ) → embed r ≤ val v
  /-- Satisfies all upper bounds of `B`. -/
  satHi : ∀ (v : V) (r : ℝ), B.hi v = (r : WithTop ℝ) → val v ≤ embed r

/-- **EUF + LRA Unique-Solution Calculus (Section 5.3, lines 909–937, intended `Gauss` rule)**:
`EufLraDerives E W B v s` means `E, W, B ⊢ v ↝ s` with computable term `s ∈ CompTerm F ar`,
using:
* `rep`: `rep_c(v) = some s ⊢ v ↝ s`;
* `fixed`: `v` fixed at `c` by `(W, B) ⊢ v ↝ const c`;
* `cong`: `E ⊢ v = f(args)` (`f ∈ c`) and `∀ i, args i ↝ s i ⊢ v ↝ f(s)`;
* `gauss`: `W` entails `v = ∑_{w ≠ v} a w * w`, and dropping `v` (`W ⊔ span{e_v}`) derives
  `w ↝ s w` for every `w` with `a w ≠ 0`, concluding `v ↝ ∑ a w * s w`. -/
inductive EufLraDerives {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (B : VarBounds V) :
    Submodule ℝ (V → ℝ) → V → CompTerm F ar → Prop
  | rep {W : Submodule ℝ (V → ℝ)} {v : V} {s : CompTerm F ar}
      (hrep : E.rep v = some s) :
      EufLraDerives E B W v s
  | fixed {W : Submodule ℝ (V → ℝ)} {v : V} {c : ℝ}
      (hfix : IsFixed W B v c) :
      EufLraDerives E B W v (CompTerm.const c)
  | cong {W : Submodule ℝ (V → ℝ)} {v t : V} (f : F)
      (args : Fin (ar f) → V) (s : Fin (ar f) → CompTerm F ar)
      (heq : E.eqRel v t) (happ : ⟨f, t, args⟩ ∈ E.apps)
      (hargs : ∀ i, EufLraDerives E B W (args i) (s i)) :
      EufLraDerives E B W v (CompTerm.app f s)
  | gauss {W : Submodule ℝ (V → ℝ)} {v : V}
      (a : V → ℝ) (s : V → CompTerm F ar)
      (ha_self : a v = 0)
      (hrow : ∀ x ∈ W, x v = ∑ w, a w * x w)
      (hargs : ∀ w, a w ≠ 0 →
        EufLraDerives E B (W ⊔ Submodule.span ℝ {Pi.single v (1 : ℝ)}) w (s w)) :
      EufLraDerives E B W v (CompTerm.linComb a s)

/-- Monotonicity of `EufLraDerives` in the linear constraint subspace `W`: tightening `W`
(`W₁ ≤ W₂`, adding linear equations) preserves all derivations. -/
theorem eufLraDerives_mono {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    {E : EUFGraph F ar V} {W₁ W₂ : Submodule ℝ (V → ℝ)} {B : VarBounds V}
    {v : V} {s : CompTerm F ar} (hW : W₁ ≤ W₂) (h : EufLraDerives E B W₂ v s) :
    EufLraDerives E B W₁ v s := by
  induction h generalizing W₁ with
  | rep hrep => exact EufLraDerives.rep hrep
  | fixed hfix => exact EufLraDerives.fixed (fun x hx hB => hfix x (hW hx) hB)
  | cong f args s heq happ _ ih => exact EufLraDerives.cong f args s heq happ (fun i => ih i hW)
  | gauss a s ha_self hrow _ ih =>
      exact EufLraDerives.gauss a s ha_self (fun x hx => hrow x (hW hx))
        (fun w hw => ih w hw (sup_le_sup_right hW _))

/-! ### Counterexample to the Literal Printed Swapped `Gauss` Rule (lines 930–936) -/

/-- The literal printed calculus on lines 909–937 of `main.tex`, where the `Gauss` rule swaps `t`
and `∑ aᵢ tᵢ` between premise (`E, T', B ⊢ t ↝ t'`) and conclusion
(`E, T, B ⊢ ∑ aᵢ tᵢ ↝ t'`). Formalized on general linear combinations `c : V → ℝ`. -/
inductive PrintedGaussDerives {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (B : VarBounds V) :
    Submodule ℝ (V → ℝ) → (V → ℝ) → CompTerm F ar → Prop
  | sum {W : Submodule ℝ (V → ℝ)} (a : V → ℝ) (s : V → CompTerm F ar)
      (hargs : ∀ v, a v ≠ 0 → PrintedGaussDerives E B W (Pi.single v 1) (s v)) :
      PrintedGaussDerives E B W a (CompTerm.linComb a s)
  | rep {W : Submodule ℝ (V → ℝ)} {v : V} {s : CompTerm F ar}
      (hrep : E.rep v = some s) :
      PrintedGaussDerives E B W (Pi.single v 1) s
  | fixed {W : Submodule ℝ (V → ℝ)} {v : V} {c : ℝ}
      (hfix : IsFixed W B v c) :
      PrintedGaussDerives E B W (Pi.single v 1) (CompTerm.const c)
  | cong {W : Submodule ℝ (V → ℝ)} {v t : V} (f : F)
      (args : Fin (ar f) → V) (s : Fin (ar f) → CompTerm F ar)
      (heq : E.eqRel v t) (happ : ⟨f, t, args⟩ ∈ E.apps)
      (hargs : ∀ i, PrintedGaussDerives E B W (Pi.single (args i) 1) (s i)) :
      PrintedGaussDerives E B W (Pi.single v 1) (CompTerm.app f s)
  | gaussPrinted {W : Submodule ℝ (V → ℝ)} {v : V}
      (a : V → ℝ) (t' : CompTerm F ar)
      (ha_self : a v = 0)
      (hrow : ∀ x ∈ W, x v = ∑ w, a w * x w)
      (hprem : PrintedGaussDerives E B (W ⊔ Submodule.span ℝ {Pi.single v (1 : ℝ)})
        (Pi.single v 1) t') :
      PrintedGaussDerives E B W a t'

/-- **Counterexample to the literal printed swapped `Gauss` rule (`main.tex:930–936`)**:
with two computable constants `c₁, c₂` (`Fin 2`, arity `0`), variables `V = Fin 3` (`0 := y`,
`1 := c₁`, `2 := c₂`), `E` recording `rep(c₁) = f₀()`, `rep(c₂) = f₁()`, `rep(y) = none`,
`T := { y = c₁ + c₂ }`, and unbounded `B`:
1. `y` is uniquely determined by the computable term `c₁ + c₂` in every model of `(E, T, B)`, and
   the intended calculus `EufLraDerives` derives `y ↝ c₁ + c₂`.
2. Yet under `PrintedGaussDerives` (the literal printed swapped `Gauss` rule), NO computable term
   `t'` is derivable for `y` (`Pi.single 0 1`)! -/
theorem proposition_4_printed_gauss_counterexample :
    let ar : Fin 2 → ℕ := fun _ => 0
    let c1T : CompTerm (Fin 2) ar := CompTerm.app 0 Fin.elim0
    let c2T : CompTerm (Fin 2) ar := CompTerm.app 1 Fin.elim0
    let E : EUFGraph (Fin 2) ar (Fin 3) :=
      { eqRel := Setoid.ker id
        apps := {⟨0, 1, Fin.elim0⟩, ⟨1, 2, Fin.elim0⟩}
        cong := by
          rintro f t₁ t₂ a₁ a₂ (h1 | h1) (h2 | h2) _ <;>
            cases h1 <;> cases h2 <;> rfl
        rep := fun | 0 => none | 1 => some c1T | 2 => some c2T
        rep_sound := by
          intro K _ embed interp val _ happ v s hrep
          fin_cases v
          · cases hrep
          · cases hrep
            exact (happ 0 1 Fin.elim0 (Or.inl rfl)).trans
              (congrArg (interp 0) (funext fun i => Fin.elim0 i))
          · cases hrep
            exact (happ 1 2 Fin.elim0 (Or.inr rfl)).trans
              (congrArg (interp 1) (funext fun i => Fin.elim0 i)) }
    let W : Submodule ℝ (Fin 3 → ℝ) :=
      { carrier := {x | x 0 = x 1 + x 2}
        add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢; linarith
        zero_mem' := by simp
        smul_mem' := fun r x hx => by
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]; ring }
    let B : VarBounds (Fin 3) := { lo := fun _ => ⊥, hi := fun _ => ⊤ }
    (∃ s : CompTerm (Fin 2) ar, EufLraDerives E B W 0 s) ∧
    (∀ s : CompTerm (Fin 2) ar, ¬ PrintedGaussDerives E B W (Pi.single 0 1) s) := by
  intro ar c1T c2T E W B
  refine ⟨?_, ?_⟩
  · let a : Fin 3 → ℝ := fun | 0 => 0 | 1 => 1 | 2 => 1
    let s : Fin 3 → CompTerm (Fin 2) ar := fun | 0 => c1T | 1 => c1T | 2 => c2T
    refine ⟨CompTerm.linComb a s, EufLraDerives.gauss a s rfl ?_ ?_⟩
    · intro x hx
      have hW : x 0 = x 1 + x 2 := hx
      simp only [Fin.sum_univ_three, a]
      linarith
    · intro w hw
      fin_cases w
      · exact absurd rfl hw
      · exact EufLraDerives.rep rfl
      · exact EufLraDerives.rep rfl
  · have hinv : ∀ {W' : Submodule ℝ (Fin 3 → ℝ)} {a : Fin 3 → ℝ} {s : CompTerm (Fin 2) ar},
        PrintedGaussDerives E B W' a s → W ≤ W' → a ≠ Pi.single 0 1 := by
      intro W' a s hder
      induction hder with
      | sum a' s' _ ih =>
          intro hWW' hEq
          subst hEq
          have h0 : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) 0 ≠ 0 := by simp
          exact ih 0 h0 hWW' rfl
      | rep hrep =>
          rename_i v _
          intro _ hEq
          have hv : v = 0 := by
            by_contra hne
            have h0 := congrFun hEq 0
            simp [Pi.single_eq_of_ne (Ne.symm hne)] at h0
          subst hv; cases hrep
      | @fixed W'' v c hfix =>
          intro hWW' _
          have hc0 : (0 : ℝ) = c := hfix 0 W''.zero_mem (fun _ => ⟨bot_le, le_top⟩)
          let x1 : Fin 3 → ℝ := ![1, 1, 0]
          let x2 : Fin 3 → ℝ := ![1, 0, 1]
          have hx1 : x1 ∈ W'' := hWW' (by change (1 : ℝ) = 1 + 0; norm_num)
          have hx2 : x2 ∈ W'' := hWW' (by change (1 : ℝ) = 0 + 1; norm_num)
          fin_cases v
          · have h1 : (1 : ℝ) = c := hfix x1 hx1 (fun _ => ⟨bot_le, le_top⟩); linarith
          · have h1 : (1 : ℝ) = c := hfix x1 hx1 (fun _ => ⟨bot_le, le_top⟩); linarith
          · have h2 : (1 : ℝ) = c := hfix x2 hx2 (fun _ => ⟨bot_le, le_top⟩); linarith
      | @cong W'' v t f args _ heq happ _ _ =>
          intro _ hEq
          have hvt : v = t := heq
          subst hvt
          have hv0 : v = 0 := by
            by_contra hne
            have h0 := congrFun hEq 0
            simp [Pi.single_eq_of_ne (Ne.symm hne)] at h0
          subst hv0
          rcases happ with h1 | h2
          · cases h1
          · cases h2
      | @gaussPrinted W'' v a' _ ha_self hrow _ ih =>
          intro hWW' hEq
          subst hEq
          have hv_ne0 : v ≠ 0 := by
            intro hv; subst hv
            exact ih (le_trans hWW' le_sup_left) rfl
          let x1 : Fin 3 → ℝ := ![1, 1, 0]
          let x2 : Fin 3 → ℝ := ![1, 0, 1]
          have hx1 : x1 ∈ W'' := hWW' (by change (1 : ℝ) = 1 + 0; norm_num)
          have hx2 : x2 ∈ W'' := hWW' (by change (1 : ℝ) = 0 + 1; norm_num)
          fin_cases v
          · exact hv_ne0 rfl
          · have h := hrow x2 hx2
            simp [x2, Fin.sum_univ_three] at h
          · have h := hrow x1 hx1
            simp [x1, Fin.sum_univ_three] at h
    intro s hder
    exact hinv hder le_rfl rfl

/-! ### Soundness of `EufLraDerives` over `ℝ` and `Hyperreal` -/

private theorem mem_submodule_of_forall_orth {V : Type*} [Fintype V]
    (W : Submodule ℝ (V → ℝ)) (x : V → ℝ)
    (horth : ∀ c : V → ℝ, (∀ w ∈ W, ∑ v, c v * w v = 0) → ∑ v, c v * x v = 0) :
    x ∈ W := by
  classical
  by_contra hx
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  -- Project `x` onto `W'` along `W ⊕ W' = ⊤`.
  have hmem : x ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp hmem
  have hy0 : y ≠ 0 := by
    intro h0; subst h0; rw [add_zero] at hwy; exact hx (hwy ▸ hw)
  -- Build a linear functional `L : (V → ℝ) →ₗ[ℝ] ℝ` vanishing on `W` with `L y = 1`.
  have hproj_ker : LinearMap.ker (W.mkQ) = W := Submodule.ker_mkQ W
  have hqy : W.mkQ y ≠ 0 := by
    intro h0
    have hyW : y ∈ W := by rwa [← hproj_ker, LinearMap.mem_ker]
    have hybot : y ∈ W ⊓ W' := ⟨hyW, hy⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hybot
    exact hy0 hybot
  -- Extend the injective linear map `ℝ →ₗ[ℝ] (V → ℝ) ⧸ W` sending `1 ↦ W.mkQ y`.
  let ι : ℝ →ₗ[ℝ] ((V → ℝ) ⧸ W) := LinearMap.toSpanSingleton ℝ _ (W.mkQ y)
  have hι_ker : LinearMap.ker ι = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro r hr
    simp only [ι, LinearMap.toSpanSingleton_apply, smul_eq_zero] at hr
    exact hr.resolve_right hqy
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι hι_ker
  let L : (V → ℝ) →ₗ[ℝ] ℝ := g.comp W.mkQ
  let c : V → ℝ := fun v => L (Pi.single v 1)
  have hL_eq : ∀ z : V → ℝ, L z = ∑ v, c v * z v := by
    intro z
    conv_lhs => rw [pi_eq_sum_univ' z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
  have hc_orth : ∀ u ∈ W, ∑ v, c v * u v = 0 := by
    intro u hu
    rw [← hL_eq u]
    simp only [L, LinearMap.comp_apply, (Submodule.mkQ_apply W u),
      (Submodule.Quotient.mk_eq_zero W).mpr hu, map_zero]
  have hLx : L x = 1 := by
    rw [← hwy, map_add]
    have hLw : L w = 0 := by
      simp only [L, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]
    have hLy : L y = 1 := by
      have h1 := LinearMap.congr_fun hg 1
      simpa [L, ι, LinearMap.comp_apply] using h1
    rw [hLw, hLy, zero_add]
  have h0 := horth c hc_orth
  rw [← hL_eq x, hLx] at h0
  exact one_ne_zero h0

/-- Transfer of `IsFixed W B v c` from `ℝ` to `Hyperreal` (`ℝ*`) via `Hyperreal.ofSeq` and
`Filter.Eventually` on `hyperfilter ℕ`. -/
theorem isFixed_transfer_hyperreal {V : Type*} [Fintype V]
    {W : Submodule ℝ (V → ℝ)} {B : VarBounds V} {v : V} {c : ℝ}
    (hfix : IsFixed W B v c)
    (val : V → Hyperreal)
    (hsatLin : ∀ d : V → ℝ, (∀ x ∈ W, ∑ w, d w * x w = 0) →
      ∑ w, Hyperreal.coeRingHom (d w) * val w = 0)
    (hsatLo : ∀ (w : V) (r : ℝ), B.lo w = (r : WithBot ℝ) → Hyperreal.coeRingHom r ≤ val w)
    (hsatHi : ∀ (w : V) (r : ℝ), B.hi w = (r : WithTop ℝ) → val w ≤ Hyperreal.coeRingHom r) :
    val v = Hyperreal.coeRingHom c := by
  classical
  have hsurj : ∀ w : V, ∃ seq : ℕ → ℝ, Hyperreal.ofSeq seq = val w :=
    fun w => Hyperreal.ofSeq_surjective (val w)
  choose f hf using hsurj
  let Worth : Submodule ℝ (V → ℝ) :=
    { carrier := {d | ∀ x ∈ W, ∑ w, d w * x w = 0}
      add_mem' := fun {d₁ d₂} h₁ h₂ x hx => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [h₁ x hx, h₂ x hx, add_zero]
      zero_mem' := fun x _ => by simp
      smul_mem' := fun r {d} hd x hx => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [hd x hx, mul_zero] }
  let basis := Module.finBasis ℝ Worth
  have hev_lin : ∀ j, ∀ᶠ n in Filter.hyperfilter ℕ, ∑ w : V, (basis j).1 w * f w n = 0 := by
    intro j
    have h0 := hsatLin (basis j).1 (basis j).2
    have hseq : Hyperreal.ofSeq (fun n => ∑ w : V, (basis j).1 w * f w n) =
        Hyperreal.ofSeq (fun _ => (0 : ℝ)) := by
      have hsum : ∀ (s : Finset V),
          Hyperreal.ofSeq (fun n => ∑ w ∈ s, (basis j).1 w * f w n) =
            ∑ w ∈ s, Hyperreal.coeRingHom ((basis j).1 w) * Hyperreal.ofSeq (f w) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert w s hw ih =>
            simp_rw [Finset.sum_insert hw]
            have hadd : Hyperreal.ofSeq (fun n => (basis j).1 w * f w n +
                ∑ u ∈ s, (basis j).1 u * f u n) =
                Hyperreal.ofSeq (fun n => (basis j).1 w * f w n) +
                Hyperreal.ofSeq (fun n => ∑ u ∈ s, (basis j).1 u * f u n) := rfl
            rw [hadd, ih]
            rfl
      rw [hsum Finset.univ]
      have h0' : ∑ w : V, Hyperreal.coeRingHom ((basis j).1 w) * Hyperreal.ofSeq (f w) = 0 := by
        simpa only [hf] using h0
      exact h0'
    have hle1 := Hyperreal.ofSeq_le_ofSeq.mp (le_of_eq hseq)
    have hle2 := Hyperreal.ofSeq_le_ofSeq.mp (le_of_eq hseq.symm)
    filter_upwards [hle1, hle2] with n h1 h2
    exact le_antisymm h1 h2
  have hev_lo : ∀ w : V, ∀ᶠ n in Filter.hyperfilter ℕ, B.lo w ≤ (f w n : WithBot ℝ) := by
    intro w
    cases hlo : B.lo w with
    | bot => exact Filter.Eventually.of_forall (fun _ => bot_le)
    | coe r =>
        have hle := hsatLo w r hlo
        rw [← hf w] at hle
        have hev := Hyperreal.ofSeq_le_ofSeq.mp hle
        filter_upwards [hev] with n hn
        exact WithBot.coe_le_coe.mpr hn
  have hev_hi : ∀ w : V, ∀ᶠ n in Filter.hyperfilter ℕ, (f w n : WithTop ℝ) ≤ B.hi w := by
    intro w
    cases hhi : B.hi w with
    | top => exact Filter.Eventually.of_forall (fun _ => le_top)
    | coe r =>
        have hle := hsatHi w r hhi
        rw [← hf w] at hle
        have hev := Hyperreal.ofSeq_le_ofSeq.mp hle
        filter_upwards [hev] with n hn
        exact WithTop.coe_le_coe.mpr hn
  have hev_all_lin : ∀ᶠ n in Filter.hyperfilter ℕ,
      ∀ j, ∑ w : V, (basis j).1 w * f w n = 0 :=
    Filter.eventually_all.mpr hev_lin
  have hev_all_B : ∀ᶠ n in Filter.hyperfilter ℕ, B.Satisfies (fun w => f w n) := by
    have h1 := Filter.eventually_all.mpr hev_lo
    have h2 := Filter.eventually_all.mpr hev_hi
    filter_upwards [h1, h2] with n h1n h2n w
    exact ⟨h1n w, h2n w⟩
  have hev_eq : ∀ᶠ n in Filter.hyperfilter ℕ, f v n = c := by
    filter_upwards [hev_all_lin, hev_all_B] with n hlin hB
    apply hfix (fun w => f w n) _ hB
    apply mem_submodule_of_forall_orth
    intro d hd
    have hd_val : ∀ w : V, d w = ∑ j, basis.repr ⟨d, hd⟩ j * (basis j).1 w := by
      intro w
      have h := congrArg (fun u : Worth => u.1 w) (basis.sum_repr ⟨d, hd⟩).symm
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul] using h
    calc
      ∑ w : V, d w * f w n
          = ∑ w : V, (∑ j, basis.repr ⟨d, hd⟩ j * (basis j).1 w) * f w n := by
            refine Finset.sum_congr rfl fun w _ => by rw [hd_val w]
      _ = ∑ j, basis.repr ⟨d, hd⟩ j * ∑ w : V, (basis j).1 w * f w n := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = 0 := by
            simp [hlin]
  rw [← hf v]
  apply le_antisymm
  · exact Hyperreal.ofSeq_le_ofSeq.mpr (hev_eq.mono fun n hn => le_of_eq hn)
  · exact Hyperreal.ofSeq_le_ofSeq.mpr (hev_eq.mono fun n hn => le_of_eq hn.symm)

/-- **Soundness of `EufLraDerives` over `ℝ`**:
if `E, W, B ⊢ v ↝ s`, then in every real model `M : EUFLRAModel E W B (OrderRingHom.id ℝ)`,
`M.val v = s.eval (RingHom.id ℝ) M.interp`. -/
theorem eufLraDerives_sound_real {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    {E : EUFGraph F ar V} {W : Submodule ℝ (V → ℝ)} {B : VarBounds V}
    {v : V} {s : CompTerm F ar} (hder : EufLraDerives E B W v s)
    (M : EUFLRAModel E W B (OrderRingHom.id ℝ)) :
    M.val v = s.eval (RingHom.id ℝ) M.interp := by
  induction hder with
  | rep hrep =>
      exact E.rep_sound (K := ℝ) (RingHom.id ℝ) M.interp M.val M.satEq M.satApp _ _ hrep
  | @fixed W₀ v₀ c hfix =>
      have hW : M.val ∈ W₀ := mem_submodule_of_forall_orth W₀ M.val M.satLin
      have hB : B.Satisfies M.val := fun w => by
        refine ⟨?_, ?_⟩
        · cases hlo : B.lo w with
          | bot => exact bot_le
          | coe r => exact WithBot.coe_le_coe.mpr (M.satLo w r hlo)
        · cases hhi : B.hi w with
          | top => exact le_top
          | coe r => exact WithTop.coe_le_coe.mpr (M.satHi w r hhi)
      exact hfix M.val hW hB
  | cong f args s heq happ _ ih =>
      rw [M.satEq _ _ heq, M.satApp f _ args happ, CompTerm.eval]
      congr 1; funext i; exact ih i M
  | @gauss W₀ v₀ a s ha_self hrow _ ih =>
      let M' : EUFLRAModel E (W₀ ⊔ Submodule.span ℝ {Pi.single v₀ (1 : ℝ)}) B
          (OrderRingHom.id ℝ) :=
        { val := M.val
          interp := M.interp
          satEq := M.satEq
          satApp := M.satApp
          satLin := fun c hc => M.satLin c (fun x hx => hc x (Submodule.mem_sup_left hx))
          satLo := M.satLo
          satHi := M.satHi }
      have hlin := M.satLin (Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ) - a) (fun x hx => by
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        have hsing : ∑ w : V, Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ) w * x w = x v₀ := by
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro w _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ v₀) h
        rw [hsing, hrow x hx, sub_self])
      have hval : M.val v₀ = ∑ w, a w * M.val w := by
        simp only [OrderRingHom.id_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hlin
        have hsing : ∑ w : V, Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ) w * M.val w =
            M.val v₀ := by
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro w _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ v₀) h
        rw [hsing] at hlin
        exact sub_eq_zero.mp hlin
      rw [hval, CompTerm.eval_linComb]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : a w = 0
      · simp [hw]
      · rw [ih w hw M']
        rfl

/-- **Soundness of `EufLraDerives` over `Hyperreal` (`ℝ*`)**:
if `E, W, B ⊢ v ↝ s`, then in every hyperreal model `M : EUFLRAModel E W B Hyperreal.coeRingHom`,
`M.val v = s.eval Hyperreal.coeRingHom.toRingHom M.interp`. -/
theorem eufLraDerives_sound_hyperreal {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    {E : EUFGraph F ar V} {W : Submodule ℝ (V → ℝ)} {B : VarBounds V}
    {v : V} {s : CompTerm F ar} (hder : EufLraDerives E B W v s)
    (M : EUFLRAModel E W B Hyperreal.coeRingHom) :
    M.val v = s.eval Hyperreal.coeRingHom.toRingHom M.interp := by
  induction hder with
  | rep hrep =>
      exact E.rep_sound (K := Hyperreal) Hyperreal.coeRingHom.toRingHom
        M.interp M.val M.satEq M.satApp _ _ hrep
  | fixed hfix =>
      exact isFixed_transfer_hyperreal hfix M.val M.satLin M.satLo M.satHi
  | cong f args s heq happ _ ih =>
      rw [M.satEq _ _ heq, M.satApp f _ args happ, CompTerm.eval]
      congr 1; funext i; exact ih i M
  | @gauss W₀ v₀ a s ha_self hrow _ ih =>
      let M' : EUFLRAModel E (W₀ ⊔ Submodule.span ℝ {Pi.single v₀ (1 : ℝ)}) B
          Hyperreal.coeRingHom :=
        { val := M.val
          interp := M.interp
          satEq := M.satEq
          satApp := M.satApp
          satLin := fun c hc => M.satLin c (fun x hx => hc x (Submodule.mem_sup_left hx))
          satLo := M.satLo
          satHi := M.satHi }
      have hlin := M.satLin (Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ) - a) (fun x hx => by
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        have hsing : ∑ w : V, Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ) w * x w = x v₀ := by
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro w _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ v₀) h
        rw [hsing, hrow x hx, sub_self])
      have hval : M.val v₀ = ∑ w, Hyperreal.coeRingHom (a w) * M.val w := by
        simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib] at hlin
        have hsing : ∑ w : V,
            Hyperreal.coeRingHom (Pi.single (M := fun _ : V => ℝ) v₀ (1 : ℝ) w) * M.val w =
            M.val v₀ := by
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro w _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ v₀) h
        rw [hsing] at hlin
        exact sub_eq_zero.mp hlin
      rw [hval, CompTerm.eval_linComb]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : a w = 0
      · simp [hw]
      · rw [ih w hw M']
        rfl

/-! ### Finite Saturation of `EufLraDerives` (Proposition 4, Part 1, lines 941–950) -/

/-- Rank-and-round bounded derivation predicate for `EufLraDerives`:
`gBound` bounds the number of nested `Gauss` eliminations (strictly bounded by
`Fintype.card V - finrank ℝ W`), and `cBound` bounds the congruence depth at the current `W`
(bounded by `Fintype.card V`). -/
inductive EufLraDerivesBounded {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (B : VarBounds V) :
    ℕ → ℕ → Submodule ℝ (V → ℝ) → V → CompTerm F ar → Prop
  | rep {g c : ℕ} {W : Submodule ℝ (V → ℝ)} {v : V} {s : CompTerm F ar}
      (hrep : E.rep v = some s) :
      EufLraDerivesBounded E B g c W v s
  | fixed {g c : ℕ} {W : Submodule ℝ (V → ℝ)} {v : V} {r : ℝ}
      (hfix : IsFixed W B v r) :
      EufLraDerivesBounded E B g c W v (CompTerm.const r)
  | cong {g c : ℕ} {W : Submodule ℝ (V → ℝ)} {v t : V} (f : F)
      (args : Fin (ar f) → V) (s : Fin (ar f) → CompTerm F ar)
      (heq : E.eqRel v t) (happ : ⟨f, t, args⟩ ∈ E.apps)
      (hargs : ∀ i, EufLraDerivesBounded E B g c W (args i) (s i)) :
      EufLraDerivesBounded E B g (c + 1) W v (CompTerm.app f s)
  | gauss {g c : ℕ} {W : Submodule ℝ (V → ℝ)} {v : V}
      (a : V → ℝ) (s : V → CompTerm F ar)
      (ha_self : a v = 0)
      (hrow : ∀ x ∈ W, x v = ∑ w, a w * x w)
      (hargs : ∀ w, a w ≠ 0 →
        EufLraDerivesBounded E B g (Fintype.card V)
          (W ⊔ Submodule.span ℝ {Pi.single v (1 : ℝ)}) w (s w)) :
      EufLraDerivesBounded E B (g + 1) c W v (CompTerm.linComb a s)

private theorem eufLraDerivesBounded_mono {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    {E : EUFGraph F ar V} {B : VarBounds V} {g₁ g₂ c₁ c₂ : ℕ} {W : Submodule ℝ (V → ℝ)}
    {v : V} {s : CompTerm F ar} (hg : g₁ ≤ g₂) (hc : c₁ ≤ c₂)
    (h : EufLraDerivesBounded E B g₁ c₁ W v s) :
    EufLraDerivesBounded E B g₂ c₂ W v s := by
  induction h generalizing g₂ c₂ with
  | rep hrep => exact EufLraDerivesBounded.rep hrep
  | fixed hfix => exact EufLraDerivesBounded.fixed hfix
  | @cong g' c' _ _ _ f args s heq happ _ ih =>
      obtain ⟨c₂', rfl⟩ : ∃ c₂', c₂ = c₂' + 1 := ⟨c₂ - 1, by omega⟩
      exact EufLraDerivesBounded.cong f args s heq happ (fun i => ih i hg (by omega))
  | @gauss g' c' _ _ a s ha_self hrow _ ih =>
      obtain ⟨g₂', rfl⟩ : ∃ g₂', g₂ = g₂' + 1 := ⟨g₂ - 1, by omega⟩
      exact EufLraDerivesBounded.gauss a s ha_self hrow (fun w hw => ih w hw (by omega) le_rfl)

theorem eufLraDerivesBounded_sound {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    {E : EUFGraph F ar V} {B : VarBounds V} {g c : ℕ} {W : Submodule ℝ (V → ℝ)}
    {v : V} {s : CompTerm F ar} (h : EufLraDerivesBounded E B g c W v s) :
    EufLraDerives E B W v s := by
  induction h with
  | rep hrep => exact EufLraDerives.rep hrep
  | fixed hfix => exact EufLraDerives.fixed hfix
  | cong f args s heq happ _ ih => exact EufLraDerives.cong f args s heq happ ih
  | gauss a s ha_self hrow _ ih => exact EufLraDerives.gauss a s ha_self hrow ih

/-- Strict rank drop in `Gauss`: if `a v = 0` and `∀ x ∈ W, x v = ∑ w, a w * x w`, then
`Pi.single v 1 ∉ W`, so `finrank ℝ W < finrank ℝ (W ⊔ span{e_v}) ≤ Fintype.card V`. -/
theorem gauss_finrank_strict_lt {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule ℝ (V → ℝ)) (v : V) (a : V → ℝ)
    (ha_self : a v = 0) (hrow : ∀ x ∈ W, x v = ∑ w, a w * x w) :
    Module.finrank ℝ W <
      Module.finrank ℝ ↥(W ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v (1 : ℝ)}) := by
  apply Submodule.finrank_lt_finrank_of_lt
  rw [lt_iff_le_and_ne]
  refine ⟨le_sup_left, fun hEq => ?_⟩
  have hmem : Pi.single (M := fun _ : V => ℝ) v (1 : ℝ) ∈ W := by
    rw [hEq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have h1 := hrow (Pi.single v 1) hmem
  simp only [Pi.single_eq_same, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ha_self] at h1
  exact one_ne_zero h1

private theorem finset_chain_stabilizes {V : Type*} [Fintype V]
    (S : ℕ → Finset V) (hmono : ∀ c, S c ⊆ S (c + 1)) :
    ∃ c ≤ Fintype.card V, S c = S (c + 1) := by
  by_contra hno
  push Not at hno
  have hlt : ∀ c ≤ Fintype.card V, (S c).card < (S (c + 1)).card := fun c hc =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono c, hno c hc⟩)
  have hge : ∀ c ≤ Fintype.card V + 1, c ≤ (S c).card := by
    intro c
    induction c with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hlt m (by omega)
        omega
  have hbad := hge (Fintype.card V + 1) le_rfl
  have hle : (S (Fintype.card V + 1)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **Finite Saturation of `EufLraDerives` (Proposition 4, Part 1, lines 941–950)**:
every derivable node `v` has a computable solution derivable within the explicit finite depth
bound `(Fintype.card V - Module.finrank ℝ W)` Gauss steps and `Fintype.card V` congruence rounds! -/
theorem eufLraDerives_finite_saturation {F V : Type*} {ar : F → ℕ} [Fintype V] [DecidableEq V]
    (E : EUFGraph F ar V) (W : Submodule ℝ (V → ℝ)) (B : VarBounds V) :
    ∀ v : V, (∃ s, EufLraDerives E B W v s) ↔
      ∃ s, EufLraDerivesBounded E B (Fintype.card V - Module.finrank ℝ W)
        (Fintype.card V) W v s := by
  classical
  suffices hgen : ∀ (k : ℕ) (W : Submodule ℝ (V → ℝ)),
      Fintype.card V - Module.finrank ℝ W ≤ k →
      ∀ v : V, (∃ s, EufLraDerives E B W v s) →
        ∃ s, EufLraDerivesBounded E B k (Fintype.card V) W v s by
    intro v
    exact ⟨hgen _ W le_rfl v, fun ⟨s, hs⟩ => ⟨s, eufLraDerivesBounded_sound hs⟩⟩
  intro k
  induction k with
  | zero =>
      intro W hW0 v ⟨s, hder⟩
      let S : ℕ → Finset V := fun c =>
        Finset.univ.filter (fun u => ∃ t, EufLraDerivesBounded E B 0 c W u t)
      have hS_mono : ∀ c, S c ⊆ S (c + 1) := by
        intro c u hu
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨t, ht⟩ := hu
        exact ⟨t, eufLraDerivesBounded_mono le_rfl (Nat.le_succ c) ht⟩
      obtain ⟨c₀, hc₀_le, hc₀_eq⟩ := finset_chain_stabilizes S hS_mono
      have hmem : ∀ {W' : Submodule ℝ (V → ℝ)} {u t},
          EufLraDerives E B W' u t → W' = W → u ∈ S c₀ := by
        intro W' u t h
        induction h with
        | rep hrep =>
            intro _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨_, EufLraDerivesBounded.rep hrep⟩
        | fixed hfix =>
            rintro rfl; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨_, EufLraDerivesBounded.fixed hfix⟩
        | @cong W'' v' t' f args s heq happ _ ih =>
            intro hEq
            have hargs : ∀ i, ∃ ti, EufLraDerivesBounded E B 0 c₀ W (args i) ti := fun i => by
              have hi := ih i hEq
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact hi
            choose ts hts using hargs
            have hin1 : v' ∈ S (c₀ + 1) := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨CompTerm.app f ts, EufLraDerivesBounded.cong f args ts heq happ hts⟩
            rwa [← hc₀_eq] at hin1
        | @gauss W'' v' a' _ ha_self hrow _ _ =>
            rintro rfl
            have hlt := gauss_finrank_strict_lt W'' v' a' ha_self hrow
            have hle : Module.finrank ℝ
                ↥(W'' ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v' (1 : ℝ)}) ≤
                Fintype.card V := by
              simpa [Module.finrank_pi] using
                Submodule.finrank_le
                  (W'' ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v' (1 : ℝ)})
            omega
      have hv := hmem hder rfl
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨s', hs'⟩ := hv
      exact ⟨s', eufLraDerivesBounded_mono le_rfl hc₀_le hs'⟩
  | succ k ihk =>
      intro W hWk v ⟨s, hder⟩
      let S : ℕ → Finset V := fun c =>
        Finset.univ.filter (fun u => ∃ t, EufLraDerivesBounded E B (k + 1) c W u t)
      have hS_mono : ∀ c, S c ⊆ S (c + 1) := by
        intro c u hu
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨t, ht⟩ := hu
        exact ⟨t, eufLraDerivesBounded_mono le_rfl (Nat.le_succ c) ht⟩
      obtain ⟨c₀, hc₀_le, hc₀_eq⟩ := finset_chain_stabilizes S hS_mono
      have hmem : ∀ {W' : Submodule ℝ (V → ℝ)} {u t},
          EufLraDerives E B W' u t → W' = W → u ∈ S c₀ := by
        intro W' u t h
        induction h with
        | rep hrep =>
            intro _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨_, EufLraDerivesBounded.rep hrep⟩
        | fixed hfix =>
            rintro rfl; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨_, EufLraDerivesBounded.fixed hfix⟩
        | @cong W'' v' t' f args s heq happ _ ih =>
            intro hEq
            have hargs : ∀ i, ∃ ti, EufLraDerivesBounded E B (k + 1) c₀ W (args i) ti :=
              fun i => by
                have hi := ih i hEq
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact hi
            choose ts hts using hargs
            have hin1 : v' ∈ S (c₀ + 1) := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨CompTerm.app f ts, EufLraDerivesBounded.cong f args ts heq happ hts⟩
            rwa [← hc₀_eq] at hin1
        | @gauss W'' v' a' s' ha_self hrow hargs _ =>
            rintro rfl
            have hlt := gauss_finrank_strict_lt W'' v' a' ha_self hrow
            have hW'_le : Fintype.card V -
                Module.finrank ℝ
                  ↥(W'' ⊔ Submodule.span ℝ {Pi.single (M := fun _ : V => ℝ) v' (1 : ℝ)}) ≤ k := by
              omega
            have hsub : ∀ w, a' w ≠ 0 →
                ∃ tw, EufLraDerivesBounded E B k (Fintype.card V)
                  (W'' ⊔ Submodule.span ℝ {Pi.single v' (1 : ℝ)}) w tw :=
              fun w hw => ihk _ hW'_le w ⟨s' w, hargs w hw⟩
            let s'' : V → CompTerm F ar := fun w =>
              if hw : a' w ≠ 0 then (hsub w hw).choose else CompTerm.const 0
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨CompTerm.linComb a' s'', EufLraDerivesBounded.gauss a' s'' ha_self hrow ?_⟩
            intro w hw
            dsimp only [s'']
            split_ifs
            exact (hsub w hw).choose_spec
      have hv := hmem hder rfl
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨s', hs'⟩ := hv
      exact ⟨s', eufLraDerivesBounded_mono le_rfl hc₀_le hs'⟩

end Papers.arxiv_2504_16536
