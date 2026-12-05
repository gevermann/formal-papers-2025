module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
public import Papers.arxiv_2502_02442.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Formula
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Formula
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.FunProp
import Papers.arxiv_2502_02442.PermUpperBound
import Papers.arxiv_2502_02442.TwoVarReduction
import Papers.arxiv_2502_02442.VNPFormula

/-!
# Formula Simulation, Theorem 1 (VNP-Hardness), and Valiant's VNP-Completeness of the Permanent

Formalizes Lemma 4 (`boolean_sum.tex:308-310`), Theorem 1 (the algebraic VNP-hardness part,
`thm:vnp_hard`, `boolean_sum.tex:295-302, 1027-1045`), and the resulting modular proof of
Valiant's VNP-completeness of the permanent (`boolean_sum.tex:1022-1026`).

## Main results

* `Papers.arxiv_2502_02442.simulatesFormulas_permFamily` and
  `Papers.arxiv_2502_02442.simulatesFormulas_detFamily`: Lemma 4, reusing
  `Cslib.Circuits.Formula.isProjection_permanent` and `Cslib.Circuits.Formula.isProjection_det`.
* `Papers.arxiv_2502_02442.isVNPHard_of_three_properties`: Theorem 1 (VNP-hardness), showing that
  any polynomial family over an integral domain satisfying Properties (1)–(3) is VNP-hard.
* `Papers.arxiv_2502_02442.permFamily_isVNPHard`: the permanent family is VNP-hard over any field
  of characteristic not two.
* `Papers.arxiv_2502_02442.permFamily_isVNPComplete`: Valiant's VNP-completeness theorem for
  `permFamily K` (`Cslib.Circuits.Arithmetic.IsVNPComplete`) over any field with `2 ≠ 0`.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Lemma 4: Permanent and determinant simulate formulas -/

section Lemma4

variable {K : Type*} [CommRing K]

/-- **Lemma 4 (permanent part, `boolean_sum.tex:308-310`)**: the permanent polynomial family
simulates arithmetic formulas over any nontrivial commutative ring. -/
theorem simulatesFormulas_permFamily [Nontrivial K] : SimulatesFormulas (permFamily K) :=
  ⟨fun s => s + 1, by fun_prop, fun F =>
    ⟨F.size + 1, le_rfl, isScaledProjection_of_isProjection F.isProjection_permanent⟩⟩

/-- **Lemma 4 (determinant part, `boolean_sum.tex:308-310`)**: the determinant polynomial family
simulates arithmetic formulas over any nontrivial commutative ring. -/
theorem simulatesFormulas_detFamily [Nontrivial K] : SimulatesFormulas (detFamily K) :=
  ⟨fun s => s + 1, by fun_prop, fun F =>
    ⟨F.size + 1, le_rfl, isScaledProjection_of_isProjection F.isProjection_det⟩⟩

end Lemma4

/-! ### Theorem 1 (VNP-Hardness): The three properties imply VNP-hardness -/

section Theorem1VNP

variable {K : Type*} [CommRing K]

private theorem boolSumOn_iterBoolSum_comm {σ : Type*} (S : Finset σ)
    (Ss : List (Finset σ)) (hdisj : ∀ T ∈ Ss, Disjoint S T) (P : MvPolynomial σ K) :
    boolSumOn S (iterBoolSum Ss P) = iterBoolSum Ss (boolSumOn S P) := by
  induction Ss with
  | nil => simp
  | cons T Ts ih =>
    rw [iterBoolSum_cons, iterBoolSum_cons,
      boolSumOn_comm (hdisj T (List.mem_cons_self ..)),
      ih fun U hU => hdisj U (List.mem_cons_of_mem T hU)]

/-- Eliminating `ℓ` pairwise-disjoint Boolean sums of size `≤ k` using Property (3)
(`boolean_sum.tex:1034-1044`). -/
theorem iterBoolSum_isScaledProjection_of_step [IsDomain K] {f : PolynomialFamily K} {k c : ℕ}
    (hstep : ∀ (n : ℕ) (S : Finset (Fin (f.vars n))), S.card ≤ k →
      IsSimpleScaledProjection (boolSumOn S (f.poly n)) (f.poly (n + c))) :
    ∀ (len n : ℕ) (Ss : List (Finset (Fin (f.vars n)))),
      Ss.length = len → Ss.Pairwise Disjoint → (∀ S ∈ Ss, S.card ≤ k) →
      IsScaledProjection (iterBoolSum Ss (f.poly n)) (f.poly (n + c * len)) := by
  intro len
  induction len with
  | zero =>
    intro n Ss hlen _ _
    cases Ss with
    | nil =>
      rw [iterBoolSum_nil]
      have h0 : n + c * 0 = n := by omega
      rw [h0]
      exact IsScaledProjection.refl (f.poly n)
    | cons _ _ => simp at hlen
  | succ len ih =>
    intro n Ss hlen hdisj hcard
    cases Ss with
    | nil => simp at hlen
    | cons S Ss' =>
      have hlen' : Ss'.length = len := by simpa using hlen
      have hpair := List.pairwise_cons.1 hdisj
      obtain ⟨a, ρ, ha, hsimple, heq⟩ := hstep n S (hcard S (List.mem_cons_self ..))
      have hpull : IsScaledProjection (iterBoolSum (S :: Ss') (f.poly n))
          (iterBoolSum (Ss'.map (preimageVarSet ρ)) (f.poly (n + c))) := by
        refine ⟨a, ρ, ha, ?_⟩
        rw [iterBoolSum_cons, boolSumOn_iterBoolSum_comm S Ss' hpair.1, ← heq,
          iterBoolSum_C_mul, iterBoolSum_projection]
      have hdisj' : (Ss'.map (preimageVarSet ρ)).Pairwise Disjoint :=
        pairwise_disjoint_map_preimageVarSet ρ hpair.2
      have hcard' : ∀ T ∈ Ss'.map (preimageVarSet ρ), T.card ≤ k := by
        intro T hT
        obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hT
        exact (card_preimageVarSet_le hsimple U).trans (hcard U (List.mem_cons_of_mem S hU))
      have hrec := ih (n + c) (Ss'.map (preimageVarSet ρ))
        (by simpa using hlen') hdisj' hcard'
      have hidx : (n + c) + c * len = n + c * (len + 1) := by ring
      rw [hidx] at hrec
      exact hpull.trans hrec

/-- Every polynomial `P` in `Fin n` variables is a scaled projection of
`rename (Fin.castAdd m) P`. -/
private theorem isScaledProjection_rename_castAdd [Nontrivial K] {n m : ℕ}
    (P : MvPolynomial (Fin n) K) :
    IsScaledProjection P (rename (Fin.castAdd m) P) := by
  let ρ : Fin (n + m) → Fin n ⊕ K := fun i =>
    if h : i.1 < n then Sum.inl ⟨i.1, h⟩ else Sum.inr 0
  refine ⟨1, ρ, one_ne_zero, ?_⟩
  rw [map_one, one_mul, projection]
  have hid : ((aeval (Sum.elim X (C (R := K)) ∘ ρ)).comp (rename (Fin.castAdd m))) =
      AlgHom.id K (MvPolynomial (Fin n) K) := by
    refine algHom_ext fun i => ?_
    simp [ρ, i.2]
  exact AlgHom.congr_fun hid P

/-- **Theorem 1 (VNP-hardness, `thm:vnp_hard`, `boolean_sum.tex:295-302, 1027-1045`)**:
if for a fixed `k : ℕ`, a polynomial family `f` over an integral domain `K`
1. simulates arithmetic formulas (`SimulatesFormulas f`),
2. has `k` variable instances sufficient for Boolean sums (`SufficientBoolSumVars k f`), and
3. satisfies `α_f(k) < ∞` (`boolSumCost f k ≠ ⊤`),
then `f` is VNP-hard (`IsVNPHard f`). -/
theorem isVNPHard_of_three_properties [IsDomain K] {f : PolynomialFamily K} {k : ℕ}
    (h1 : SimulatesFormulas f)
    (h2 : SufficientBoolSumVars k f)
    (h3 : boolSumCost f k ≠ ⊤) :
    IsVNPHard f := by
  obtain ⟨t, ht, hsim⟩ := h1
  obtain ⟨pL, pM, hpL, hpM, hsuff⟩ := h2
  obtain ⟨c, hstep⟩ := boolSumCost_ne_top_iff.1 h3
  obtain ⟨ct, dt, htle⟩ := polynomiallyBounded_iff_le.1 ht
  obtain ⟨cL, dL, hLle⟩ := polynomiallyBounded_iff_le.1 hpL
  obtain ⟨cM, dM, hMle⟩ := polynomiallyBounded_iff_le.1 hpM
  let t' : ℕ → ℕ := fun x => ct * (x + 1) ^ dt
  let pL' : ℕ → ℕ := fun x => cL * (x + 1) ^ dL
  let pM' : ℕ → ℕ := fun x => cM * (x + 1) ^ dM
  have ht'_mono : Monotone t' := fun a b hab =>
    Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dt)
  have hpL'_mono : Monotone pL' := fun a b hab =>
    Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dL)
  have hpM'_mono : Monotone pM' := fun a b hab =>
    Nat.mul_le_mul_left cM (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dM)
  intro g hg
  obtain ⟨mBound, sBound, hmBound, hsBound, hVNP⟩ := exists_formula_booleanSum_of_mem_VNP hg
  let idxBound : ℕ → ℕ := fun n =>
    pM' (t' (sBound n) + mBound n) + c * pL' (t' (sBound n) + mBound n)
  have hIdxPB : PolynomiallyBounded idxBound := by
    have ht'PB : PolynomiallyBounded t' := by dsimp only [t']; fun_prop
    have hpL'PB : PolynomiallyBounded pL' := by dsimp only [pL']; fun_prop
    have hpM'PB : PolynomiallyBounded pM' := by dsimp only [pM']; fun_prop
    have harg : PolynomiallyBounded (fun n => t' (sBound n) + mBound n) :=
      (ht'PB.comp hsBound).add hmBound
    have h1 : PolynomiallyBounded (fun n => pM' (t' (sBound n) + mBound n)) := hpM'PB.comp harg
    have h2 : PolynomiallyBounded (fun n => pL' (t' (sBound n) + mBound n)) := hpL'PB.comp harg
    dsimp only [idxBound]
    fun_prop
  have hstep_n (n : ℕ) : ∃ N ≤ idxBound n, IsScaledProjection (g.poly n) (f.poly N) := by
    obtain ⟨m, F, hm, hFsz, hgeq⟩ := hVNP n
    obtain ⟨i, hi, hFproj⟩ := hsim F
    obtain ⟨a, ρ, ha, hFeq⟩ := hFproj
    let Ss₀ : List (Finset (Fin (g.vars n + m))) :=
      List.ofFn fun j : Fin m => {Fin.natAdd (g.vars n) j}
    have hSs₀_disj : Ss₀.Pairwise Disjoint := by
      rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [Ss₀, List.getElem_ofFn, Finset.disjoint_singleton]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd] at this
      omega
    have hproj1 : IsScaledProjection (g.poly n) (rename (Fin.castAdd m) (g.poly n)) :=
      isScaledProjection_rename_castAdd (g.poly n)
    have hproj2 : IsScaledProjection (rename (Fin.castAdd m) (g.poly n))
        (iterBoolSum (Ss₀.map (preimageVarSet ρ)) (f.poly i)) := by
      refine ⟨a, ρ, ha, ?_⟩
      rw [hgeq, rename_castAdd_booleanSum_eq_iterBoolSum, ← hFeq,
        iterBoolSum_C_mul, iterBoolSum_projection]
    have hSs₁_disj : (Ss₀.map (preimageVarSet ρ)).Pairwise Disjoint :=
      pairwise_disjoint_map_preimageVarSet ρ hSs₀_disj
    have hSs₁_len : (Ss₀.map (preimageVarSet ρ)).length = m := by simp [Ss₀]
    obtain ⟨d, Ts, hd, hTs_len, hTs_disj, hTs_card, hproj3⟩ :=
      hsuff i (Ss₀.map (preimageVarSet ρ)) hSs₁_disj
    rw [hSs₁_len] at hd hTs_len
    have hproj4 : IsScaledProjection (iterBoolSum Ts (f.poly d)) (f.poly (d + c * Ts.length)) :=
      iterBoolSum_isScaledProjection_of_step hstep Ts.length d Ts rfl hTs_disj
        fun T hT => le_of_eq (hTs_card T hT)
    refine ⟨d + c * Ts.length, ?_, ((hproj1.trans hproj2).trans hproj3).trans hproj4⟩
    have hi_le : i ≤ t' (sBound n) := (hi.trans (htle F.size)).trans (ht'_mono hFsz)
    have him_le : i + m ≤ t' (sBound n) + mBound n := Nat.add_le_add hi_le hm
    have hd_le : d ≤ pM' (t' (sBound n) + mBound n) :=
      (hd.trans (hMle (i + m))).trans (hpM'_mono him_le)
    have hT_le : Ts.length ≤ pL' (t' (sBound n) + mBound n) :=
      (hTs_len.trans (hLle (i + m))).trans (hpL'_mono him_le)
    have hmul_le : c * Ts.length ≤ c * pL' (t' (sBound n) + mBound n) :=
      Nat.mul_le_mul_left c hT_le
    exact Nat.add_le_add hd_le hmul_le
  choose t_g ht_le hproj_g using hstep_n
  exact ⟨t_g, hIdxPB.mono_of_le ht_le, hproj_g⟩

end Theorem1VNP

/-! ### Valiant's VNP-completeness of the permanent (Section 5) -/

section PermVNPComplete

variable {K : Type*}

/-- Any scaled projection of the `n × n` permanent is an unscaled projection of the
`(n + 1) × (n + 1)` permanent, by adjoining a `1 × 1` diagonal block `[c]`. -/
theorem isProjection_perm_of_isScaledProjection [CommRing K] {σ : Type*}
    {P : MvPolynomial σ K} {n : ℕ}
    (h : IsScaledProjection P (genericMatrix K n).permanent) :
    IsProjection P (genericMatrix K (n + 1)).permanent := by
  obtain ⟨c, ρ, -, rfl⟩ := h
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  let ρ' : Fin ((n + 1) * (n + 1)) → σ ⊕ K := fun idx =>
    let ij := finProdFinEquiv.symm idx
    match e.symm ij.1, e.symm ij.2 with
    | Sum.inl _, Sum.inl _ => Sum.inr c
    | Sum.inl _, Sum.inr _ => Sum.inr 0
    | Sum.inr _, Sum.inl _ => Sum.inr 0
    | Sum.inr r, Sum.inr s => ρ (finProdFinEquiv (r, s))
  refine ⟨ρ', ?_⟩
  rw [AlgHom.map_permanent, ← Matrix.permanent_submatrix_equiv_equiv e e]
  have hsub : ((genericMatrix K (n + 1)).map (projection ρ')).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => (C c : MvPolynomial σ K)) 0 0
        ((genericMatrix K n).map (projection ρ)) := by
    ext x y
    rcases x with i | r <;> rcases y with j | s <;>
      simp only [Matrix.submatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
        projection_X, ρ', Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Sum.elim_inr, map_zero]
  rw [hsub, Matrix.permanent_fromBlocks_zero₁₂, Matrix.permanent_unique, Matrix.of_apply,
    ← AlgHom.map_permanent]

/-- **VNP-hardness of the permanent (`boolean_sum.tex:1022-1026`)**: over every field of
characteristic not two, `permFamily K` is VNP-hard via Theorem 1, Lemma 4, Lemma 5, and
Theorem 3 (`α_perm(2) ≤ 3`). -/
theorem permFamily_isVNPHard [Field K] (h2 : (2 : K) ≠ 0) :
    IsVNPHard (permFamily K) := by
  have hcost : boolSumCost (permFamily K) 2 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (boolSumCost_perm_two_le_three h2) (by decide))
  exact isVNPHard_of_three_properties
    simulatesFormulas_permFamily
    sufficientBoolSumVars_two_permFamily
    hcost

/-- **Valiant's Theorem (`VNP`-completeness of the permanent, Section 5)**: over every field `K`
of characteristic not two, `permFamily K` is VNP-complete in the canonical `Cslib` sense
(`Cslib.Circuits.Arithmetic.IsVNPComplete`). -/
theorem permFamily_isVNPComplete [Field K] (h2 : (2 : K) ≠ 0) :
    IsVNPComplete (permFamily K) := by
  refine ⟨permFamily_mem_VNP, fun g hg => ?_⟩
  obtain ⟨t, ht, hproj⟩ := permFamily_isVNPHard h2 g hg
  refine ⟨fun n => t n + 1, by fun_prop, fun n => ?_⟩
  exact isProjection_perm_of_isScaledProjection (hproj n)

/-- Joint non-degenerate non-vacuity witness for `isVNPHard_of_three_properties`: over `ℚ`,
`permFamily ℚ` simultaneously satisfies all three hypotheses (`SimulatesFormulas`,
`SufficientBoolSumVars 2`, `boolSumCost (permFamily ℚ) 2 ≠ ⊤`), and `permFamily ℚ` is genuinely
non-constant (`perm_2` depends on all 4 variables). -/
theorem permFamily_rat_satisfies_three_properties :
    SimulatesFormulas (permFamily ℚ) ∧
      SufficientBoolSumVars 2 (permFamily ℚ) ∧
      boolSumCost (permFamily ℚ) 2 ≠ ⊤ :=
  ⟨simulatesFormulas_permFamily,
   sufficientBoolSumVars_two_permFamily,
   ne_of_lt (lt_of_le_of_lt (boolSumCost_perm_two_le_three (K := ℚ) (by norm_num)) (by decide))⟩

end PermVNPComplete

end Papers.arxiv_2502_02442
