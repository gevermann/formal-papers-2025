module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.BandVarieties

/-!
# Covering Relations for `LB`, `RB`, `C3s`, `L3s`, and `R3s`, and Finite-Basis Open Problems

This module formalizes the non-Boolean covering relations and open finite-basis problems from §7 of
`arXiv:2503.10816` (*On the structure and theory of McCarthy algebras*): `SL ⋖ LB`, `SL ⋖ RB`,
the `C3s` local-extremum identities and `SL ⋖ C3s` (`t:C3cover`), the five-element subalgebra
construction and `LB ⋖ L3s` / `RB ⋖ R3s` (`t:leftsug`), the corresponding counterexamples and
sharp repairs, and the finite-basis open problems for `C3s`, `L3s`, and `R3s`.

## Main declarations

- **Covers of `SL` (`LB`, `RB`, `C3s`)**:
  `C2.embedL3`, `C2.embedR3`, `slCloseds_lt_lbCloseds`, `slCloseds_lt_rbCloseds`,
  `covBy_slCloseds_lbCloseds`, `covBy_slCloseds_rbCloseds`, `C3s.one_eq_compl_one`,
  `C3s.botAt_compl_topAt_chain`, `C3s.topAt_mul_self`, `C3s.botAt_mul_self`,
  `c3sCloseds_satisfies_identities`, `C3s.toC2Hom`, `slCloseds_lt_c3sCloseds`,
  `not_c3sCloseds_le_lbCloseds_counterexample`, `c3sCloseds_le_of_not_le_uBandCloseds`,
  `c3sCloseds_le_of_slCloseds_lt_of_comm`, `covBy_slCloseds_c3sCloseds`.
- **Covers of `LB` and `RB` (`L3s`, `R3s`) and open problems**:
  `l3sFiveSubstructure`, `L3sFiveSubalgebra`, `l3sFiveSubstructure_carrier_eq`,
  `closure_l3s_generators_eq_l3sFiveSubstructure`, `not_map_compl_fst_l3s_subalgebra`,
  `l3sDiagSubalgebraToL3Hom`, `lbCloseds_lt_l3sCloseds`, `rbCloseds_lt_r3sCloseds`,
  `C2SwapProd`, `not_l3sCloseds_le_lb_sup_c2SwapProd`, `l3sCloseds_le_iff_not_topAt_eq_compl`,
  `l3sCloseds_le_of_lbCloseds_lt`, `covBy_lbCloseds_l3sCloseds`, `covBy_rbCloseds_r3sCloseds`,
  `C3sFiniteBasisProblem`, `L3sFiniteBasisProblem`, `R3sFiniteBasisProblem`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{t:ubands}` & `\label{sec: subvarieties}` (ll. 2960–2974): `C2.embedL3`, `C2.embedR3`,
  `slCloseds_lt_lbCloseds`, `slCloseds_lt_rbCloseds`, `covBy_slCloseds_lbCloseds`,
  `covBy_slCloseds_rbCloseds`.
- `\label{rem:Cs3 idens}`, `\label{t:C3cover}` & ll. 3040–3042 (ll. 2979–3042):
  `C3s.botAt_compl_topAt_chain`, `C3s.topAt_mul_self`, `C3s.botAt_mul_self`, `C3s.toC2Hom`,
  `slCloseds_lt_c3sCloseds`, `c3sCloseds_le_of_not_le_uBandCloseds`,
  `c3sCloseds_le_of_slCloseds_lt_of_comm`, `covBy_slCloseds_c3sCloseds`.
- `\label{t:leftsug}` & ll. 3066–3068 (ll. 3045–3068): `l3sFiveSubstructure`, `L3sFiveSubalgebra`,
  `not_map_compl_fst_l3s_subalgebra`, `l3sDiagSubalgebraToL3Hom`, `lbCloseds_lt_l3sCloseds`,
  `rbCloseds_lt_r3sCloseds`, `l3sCloseds_le_of_lbCloseds_lt`, `covBy_lbCloseds_l3sCloseds`,
  `covBy_rbCloseds_r3sCloseds`.
- Open problems (ll. 3124–3130): `C3sFiniteBasisProblem`, `L3sFiniteBasisProblem`,
  `R3sFiniteBasisProblem`.

## Source notes

- Lines 3040–3042 omit `¬ (V ≤ uBandCloseds)` (or commutativity): `lbCloseds` (`V(L3)`) properly
  extends `slCloseds` and satisfies `1 = 1ᶜ` and `\ref{eq: Cs}` trivially since `x = xᶜ`, yet
  `¬ (c3sCloseds ≤ lbCloseds)` (`not_c3sCloseds_le_lbCloseds_counterexample`). Repaired in
  `c3sCloseds_le_of_not_le_uBandCloseds` and `c3sCloseds_le_of_slCloseds_lt_of_comm`.
- Line 3051 writes that `(x, y) ↦ x` is a homomorphism from `B ⊆ L3s × L3s` onto `L3`; because `ᶜ`
  swaps `a ↔ b` in `L3s` while fixing every element of `L3`, no map factoring through `(x, y) ↦ x`
  can be a surjective `iUbandLang`-homomorphism onto `L3` (`not_map_compl_fst_l3s_subalgebra`). The
  diagonal-equality quotient `(e, e) ↦ e`, `x = y ↦ a`, `x ≠ y ↦ b` (`l3sDiagSubalgebraToL3Hom`)
  repairs the surjective homomorphism on the same 5-element subalgebra `B`.
- Lines 3066–3068 omit `topAt x ≈ x` (or failure of `x * xᶜ ≈ xᶜ * x`): `C2 × C2` with coordinate
  swap `(x, y)ᶜ := (y, x)` (`C2SwapProd`) is commutative (hence left-regular) and satisfies
  `x * y = x + y`, so `lbCloseds ⊔ V(C2SwapProd)` properly extends `lbCloseds` while satisfying
  `x * xᶜ = xᶜ * x`, refuting `l3sCloseds ≤ V` (`not_l3sCloseds_le_lb_sup_c2SwapProd`). Repaired in
  `l3sCloseds_le_iff_not_topAt_eq_compl` and `l3sCloseds_le_of_lbCloseds_lt`.
-/

public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: `LB` and `RB` Cover `SL` -/

/-- Canonical `iUbandLang`-embedding `C2 ↪[iUbandLang] L3` sending `1 ↦ e` and `bot ↦ a`. -/
@[expose] def C2.embedL3 : C2 ↪[iUbandLang] L3 :=
  IMonoid.mkEmbedding ⟨fun | .one => .e | .bot => .a, fun x y h ↦ by cases x <;> cases y <;>
      cases h <;> rfl⟩
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)

/-- Canonical `iUbandLang`-embedding `C2 ↪[iUbandLang] R3` sending `1 ↦ e` and `bot ↦ a`. -/
@[expose] def C2.embedR3 : C2 ↪[iUbandLang] R3 :=
  IMonoid.mkEmbedding ⟨fun | .one => .e | .bot => .a, fun x y h ↦ by cases x <;> cases y <;>
      cases h <;> rfl⟩
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)

/-- `slCloseds` is a proper subvariety of `lbCloseds`. -/
theorem slCloseds_lt_lbCloseds : slCloseds.{w} < lbCloseds.{w} := by
  rw [lbCloseds_eq_iUbandVarGen_l3]
  refine lt_of_le_of_ne (iUbandVarGen_mono_of_embedding C2.embedL3) fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := L3) (B := C2) (n := 2)
    mulCommFinEquation.2.1 mulCommFinEquation.2.2
    (satisfiesEquation_mulComm_iff.mpr mul_comm)
    (fun h ↦ absurd (satisfiesEquation_mulComm_iff.mp h .a .b) (by decide)) hEq.symm.le

/-- `slCloseds` is a proper subvariety of `rbCloseds`. -/
theorem slCloseds_lt_rbCloseds : slCloseds.{w} < rbCloseds.{w} := by
  rw [rbCloseds_eq_iUbandVarGen_r3]
  refine lt_of_le_of_ne (iUbandVarGen_mono_of_embedding C2.embedR3) fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := R3) (B := C2) (n := 2)
    mulCommFinEquation.2.1 mulCommFinEquation.2.2
    (satisfiesEquation_mulComm_iff.mpr mul_comm)
    (fun h ↦ absurd (satisfiesEquation_mulComm_iff.mp h .a .b) (by decide)) hEq.symm.le

/-- `lbCloseds` covers `slCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_slCloseds_lbCloseds : CovBy (slCloseds.{w}) (lbCloseds.{w}) := by
  refine ⟨slCloseds_lt_lbCloseds, fun V hlt hle ↦ ?_⟩
  have hnot : ¬ (V.1 ⊆ (slCloseds.{w}).1) := hlt.not_ge
  obtain ⟨⟨M, str⟩, hMV, hMsl⟩ := Set.not_subset.mp hnot
  have hMlb : Bundled.mk M str ∈ (lbCloseds.{w} : Set _) := hle.le hMV
  have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := lbCloseds_le_uBandCloseds hMlb
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
  let _ : IUband M := inst
  have hc : ∀ x : M, x = xᶜ :=
    satisfiesEquation_complSelf_iff.mp ((mem_modelsFinEquations_iff.mp hu) _ (Set.mem_insert _ _))
  have hlr : IsLeftRegularSemigroup M :=
    satisfiesEquation_leftReg_iff.mp ((mem_modelsFinEquations_iff.mp hMlb) _ (Set.mem_insert _ _))
  have hncomm : ¬ ∀ x y : M, x * y = y * x := fun hcomm ↦ hMsl <| by
    change Bundled.of (c := iUbandLang.Structure) M ∈ (slCloseds.{w} : Set _)
    rw [slCloseds_eq_models_slFinEquations, mem_modelsFinEquations_iff, slFinEquations_def]
    rintro e (rfl | he)
    · exact (@satisfiesEquation_mulComm_iff M _ _ _).mpr hcomm
    · exact (mem_modelsFinEquations_iff.mp hu) e he
  push Not at hncomm
  obtain ⟨a, b, hab⟩ := hncomm
  have hu1 : a * b ≠ 1 := fun h1 ↦ by
    obtain ⟨ha1, hb1⟩ := eq_one_and_eq_one_of_mul_eq_one h1; exact hab (by rw [ha1, hb1])
  have hv1 : b * a ≠ 1 := fun h1 ↦ by
    obtain ⟨hb1, ha1⟩ := eq_one_and_eq_one_of_mul_eq_one h1; exact hab (by rw [ha1, hb1])
  have huv : (a * b) * (b * a) = a * b := by
    rw [← mul_assoc (a * b) b a, mul_assoc a b b, IsBand.mul_self b,
      IsLeftRegularSemigroup.mul_mul_self a b]
  have hvu : (b * a) * (a * b) = b * a := by
    rw [← mul_assoc (b * a) a b, mul_assoc b a a, IsBand.mul_self a,
      IsLeftRegularSemigroup.mul_mul_self b a]
  let fn : L3 → M := fun | .e => 1 | .a => a * b | .b => b * a
  have hfn_inj : Function.Injective fn := by
    rintro ⟨⟩ ⟨⟩ h <;> simp only [fn] at h
    · rfl
    · exact absurd h.symm hu1
    · exact absurd h.symm hv1
    · exact absurd h hu1
    · rfl
    · exact absurd h hab
    · exact absurd h hv1
    · exact absurd h.symm hab
    · rfl
  let emb : L3 ↪[iUbandLang] M := IMonoid.mkEmbedding ⟨fn, hfn_inj⟩
    (fun x y ↦ by cases x <;> cases y <;> simp [fn, one_mul, mul_one, IsBand.mul_self, huv, hvu])
    rfl (fun x ↦ by cases x <;> simp [fn, ← hc _])
  exact hle.not_ge (lbCloseds_eq_iUbandVarGen_l3 ▸ iUbandVarGen_le_of_embedding_mem hMV emb)

/-- `rbCloseds` covers `slCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_slCloseds_rbCloseds : CovBy (slCloseds.{w}) (rbCloseds.{w}) := by
  refine ⟨slCloseds_lt_rbCloseds, fun V hlt hle ↦ ?_⟩
  have hnot : ¬ (V.1 ⊆ (slCloseds.{w}).1) := hlt.not_ge
  obtain ⟨⟨M, str⟩, hMV, hMsl⟩ := Set.not_subset.mp hnot
  have hMrb : Bundled.mk M str ∈ (rbCloseds.{w} : Set _) := hle.le hMV
  have hu : Bundled.mk M str ∈ (uBandCloseds.{w} : Set _) := rbCloseds_le_uBandCloseds hMrb
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (uBandCloseds_le_iUbandCloseds hu)
  let _ : IUband M := inst
  have hc : ∀ x : M, x = xᶜ :=
    satisfiesEquation_complSelf_iff.mp ((mem_modelsFinEquations_iff.mp hu) _ (Set.mem_insert _ _))
  have hrr : IsRightRegularSemigroup M :=
    satisfiesEquation_rightReg_iff.mp ((mem_modelsFinEquations_iff.mp hMrb) _ (Set.mem_insert _ _))
  have hncomm : ¬ ∀ x y : M, x * y = y * x := fun hcomm ↦ hMsl <| by
    change Bundled.of (c := iUbandLang.Structure) M ∈ (slCloseds.{w} : Set _)
    rw [slCloseds_eq_models_slFinEquations, mem_modelsFinEquations_iff, slFinEquations_def]
    rintro e (rfl | he)
    · exact (@satisfiesEquation_mulComm_iff M _ _ _).mpr hcomm
    · exact (mem_modelsFinEquations_iff.mp hu) e he
  push Not at hncomm
  obtain ⟨a, b, hab⟩ := hncomm
  have hu1 : a * b ≠ 1 := fun h1 ↦ by
    obtain ⟨ha1, hb1⟩ := eq_one_and_eq_one_of_mul_eq_one h1; exact hab (by rw [ha1, hb1])
  have hv1 : b * a ≠ 1 := fun h1 ↦ by
    obtain ⟨hb1, ha1⟩ := eq_one_and_eq_one_of_mul_eq_one h1; exact hab (by rw [ha1, hb1])
  have huv : (a * b) * (b * a) = b * a := by
    rw [← mul_assoc (a * b) b a, mul_assoc a b b, IsBand.mul_self b,
      IsRightRegularSemigroup.mul_mul_self_right a b]
  have hvu : (b * a) * (a * b) = a * b := by
    rw [← mul_assoc (b * a) a b, mul_assoc b a a, IsBand.mul_self a,
      IsRightRegularSemigroup.mul_mul_self_right b a]
  let fn : R3 → M := fun | .e => 1 | .a => a * b | .b => b * a
  have hfn_inj : Function.Injective fn := by
    rintro ⟨⟩ ⟨⟩ h <;> simp only [fn] at h
    · rfl
    · exact absurd h.symm hu1
    · exact absurd h.symm hv1
    · exact absurd h hu1
    · rfl
    · exact absurd h hab
    · exact absurd h hv1
    · exact absurd h.symm hab
    · rfl
  let emb : R3 ↪[iUbandLang] M := IMonoid.mkEmbedding ⟨fn, hfn_inj⟩
    (fun x y ↦ by cases x <;> cases y <;> simp [fn, one_mul, mul_one, IsBand.mul_self, huv, hvu])
    rfl (fun x ↦ by cases x <;> simp [fn, ← hc _])
  exact hle.not_ge (rbCloseds_eq_iUbandVarGen_r3 ▸ iUbandVarGen_le_of_embedding_mem hMV emb)

/-! ### Section 2: `C3s` Identities and the Covering Relation `SL ⋖ C3s` -/

/-- In `C3s`, the multiplicative unit is fixed by complement (`1 = 1ᶜ`). -/
theorem C3s.one_eq_compl_one : (1 : C3s) = (1 : C3s)ᶜ := rfl

/-- In `C3s`, `botAt x = botAt xᶜ = (topAt xᶜ)ᶜ = (topAt x)ᶜ`. -/
theorem C3s.botAt_compl_topAt_chain (x : C3s) :
    botAt x = botAt xᶜ ∧ botAt xᶜ = (topAt xᶜ)ᶜ ∧ (topAt xᶜ)ᶜ = (topAt x)ᶜ := by
  cases x <;> decide

/-- In `C3s`, `topAt x * x = x`. -/
@[simp] theorem C3s.topAt_mul_self (x : C3s) : topAt x * x = x := by cases x <;> rfl

/-- In `C3s`, `botAt x * x = botAt x`. -/
@[simp] theorem C3s.botAt_mul_self (x : C3s) : botAt x * x = botAt x := by cases x <;> rfl

/-- Every `IUband` in `c3sCloseds` is commutative and satisfies `1 = 1ᶜ`,
`botAt x = botAt xᶜ = (topAt xᶜ)ᶜ = (topAt x)ᶜ`, `topAt x * x = x`, and `botAt x * x = botAt x`. -/
theorem c3sCloseds_satisfies_identities (M : Type w) [IUband M]
    (hM : Bundled.of (c := iUbandLang.Structure) M ∈ (c3sCloseds.{w} : Set _)) :
    (∀ x y : M, x * y = y * x) ∧ (1 : M) = (1 : M)ᶜ ∧
      (∀ x : M, botAt x = botAt xᶜ ∧ botAt xᶜ = (topAt xᶜ)ᶜ ∧ (topAt xᶜ)ᶜ = (topAt x)ᶜ) ∧
      (∀ x : M, topAt x * x = x) ∧ (∀ x : M, botAt x * x = botAt x) := by
  have sat := (bundled_mem_iUbandVarGen_iff C3s M).mp hM
  have hcomm : ∀ x y : M, x * y = y * x := satisfiesEquation_mulComm_iff.mp <|
    sat mulCommFinEquation (satisfiesEquation_mulComm_iff.mpr mul_comm)
  have h1 : (1 : M) = (1 : M)ᶜ := by
    simpa only [realize_oneTerm, realize_complTerm] using satisfiesEquation_iff.mp
      (sat ⟨0, oneTerm, complTerm oneTerm⟩ (satisfiesEquation_iff.mpr fun _ ↦ rfl)) Fin.elim0
  have hbt : ∀ x : M, botAt x = (topAt x)ᶜ := fun x ↦ by
    simpa only [realize_botAtTerm, realize_complTerm, realize_topAtTerm, Term.realize_var,
      Matrix.cons_val_zero] using satisfiesEquation_iff.mp
        (sat ⟨1, botAtTerm (.var 0), complTerm (topAtTerm (.var 0))⟩
          (satisfiesEquation_iff.mpr fun v ↦ by
            cases h : v 0 <;> simp only [realize_botAtTerm, realize_complTerm, realize_topAtTerm,
              Term.realize_var, h, botAt_def, topAt_def] <;> rfl)) ![x]
  have htop : ∀ x : M, topAt x * x = x := fun x ↦ by
    simpa only [realize_mulTerm, realize_topAtTerm, Term.realize_var, Matrix.cons_val_zero] using
      satisfiesEquation_iff.mp (sat ⟨1, mulTerm (topAtTerm (.var 0)) (.var 0), .var 0⟩
        (satisfiesEquation_iff.mpr fun v ↦ by simp)) ![x]
  have hbot : ∀ x : M, botAt x * x = botAt x := fun x ↦ by
    simpa only [realize_mulTerm, realize_botAtTerm, Term.realize_var, Matrix.cons_val_zero] using
      satisfiesEquation_iff.mp (sat ⟨1, mulTerm (botAtTerm (.var 0)) (.var 0), botAtTerm (.var 0)⟩
        (satisfiesEquation_iff.mpr fun v ↦ by simp)) ![x]
  refine ⟨hcomm, h1, fun x ↦ ?_, htop, hbot⟩
  have hbc : botAt x = botAt xᶜ := by rw [botAt_def, hcomm, compl_mul_self]
  exact ⟨hbc, by rw [compl_topAt, IMonoid.compl_compl, hbc],
    by rw [compl_topAt, IMonoid.compl_compl, hbt]⟩

/-- Surjective `iUbandLang`-homomorphism `C3s →[iUbandLang] C2` sending `e ↦ 1` and `a, b ↦ bot`. -/
@[expose] def C3s.toC2Hom : C3s →[iUbandLang] C2 :=
  IMonoid.mkHom (fun | .e => 1 | .a => C2.bot | .b => C2.bot)
    (fun x y ↦ by cases x <;> cases y <;> rfl) rfl (fun x ↦ by cases x <;> rfl)

theorem C3s.toC2Hom_def :
    (C3s.toC2Hom : C3s → C2) = fun | .e => 1 | .a => C2.bot | .b => C2.bot := rfl
@[simp] theorem C3s.toC2Hom_e : C3s.toC2Hom .e = 1 := rfl
@[simp] theorem C3s.toC2Hom_a : C3s.toC2Hom .a = C2.bot := rfl
@[simp] theorem C3s.toC2Hom_b : C3s.toC2Hom .b = C2.bot := rfl

/-- `C3s.toC2Hom` is surjective. -/
theorem C3s.toC2Hom_surjective : Function.Surjective C3s.toC2Hom :=
  fun | .one => ⟨.e, rfl⟩ | .bot => ⟨.a, rfl⟩

/-- `slCloseds` is a proper subvariety of `c3sCloseds`. -/
theorem slCloseds_lt_c3sCloseds : slCloseds.{w} < c3sCloseds.{w} := by
  refine lt_of_le_of_ne (iUbandVarGen_mono_of_surjective C3s.toC2Hom C3s.toC2Hom_surjective)
    fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := C3s) (B := C2) (n := 1)
    complSelfFinEquation.2.1 complSelfFinEquation.2.2
    (satisfiesEquation_complSelf_iff.mpr fun _ ↦ rfl)
    (fun h ↦ absurd (satisfiesEquation_complSelf_iff.mp h .a) (by decide)) hEq.symm.le

/-- `lbCloseds` refutes the unamended claim that `slCloseds < V` together with `1 = 1ᶜ` and the
`C3s` local-extremum equations implies `c3sCloseds ≤ V`. -/
theorem not_c3sCloseds_le_lbCloseds_counterexample :
    lbCloseds.{w} ≤ iUbandCloseds.{w} ∧ slCloseds.{w} < lbCloseds.{w} ∧
      (∀ (M : Type w) [IUband M],
        Bundled.of (c := iUbandLang.Structure) M ∈ (lbCloseds.{w} : Set _) →
        (1 : M) = (1 : M)ᶜ ∧
          (∀ x : M, botAt x = botAt xᶜ ∧ botAt xᶜ = (topAt xᶜ)ᶜ ∧ (topAt xᶜ)ᶜ = (topAt x)ᶜ) ∧
          (∀ x : M, topAt x * x = x) ∧ (∀ x : M, botAt x * x = botAt x)) ∧
      ¬ (c3sCloseds.{w} ≤ lbCloseds.{w}) := by
  refine ⟨lbCloseds_le_uBandCloseds.trans uBandCloseds_le_iUbandCloseds, slCloseds_lt_lbCloseds,
    fun M _ hM ↦ ?_, ?_⟩
  · have hc : ∀ x : M, x = xᶜ := satisfiesEquation_complSelf_iff.mp
      ((mem_modelsFinEquations_iff.mp (lbCloseds_le_uBandCloseds hM)) _ (Set.mem_insert _ _))
    have htb : ∀ x : M, topAt x = x ∧ botAt x = x := fun x ↦
      ⟨by rw [topAt_def, ← hc x, IUband.add_self], by rw [botAt_def, ← hc x, IsBand.mul_self]⟩
    refine ⟨hc 1, fun x ↦ ?_, fun x ↦ by rw [(htb x).1, IsBand.mul_self],
      fun x ↦ by rw [(htb x).2, IsBand.mul_self]⟩
    rw [(htb x).2, (htb xᶜ).2, (htb xᶜ).1, (htb x).1]
    exact ⟨hc x, by rw [← hc xᶜ, ← hc x], (hc xᶜ).symm⟩
  · rw [lbCloseds_eq_iUbandVarGen_l3, c3sCloseds_def]
    exact not_iUbandVarGen_le_of_not_satisfies (A := C3s) (B := L3) (n := 1)
      complSelfFinEquation.2.1 complSelfFinEquation.2.2
      (satisfiesEquation_complSelf_iff.mpr fun _ ↦ rfl)
      (fun h ↦ absurd (satisfiesEquation_complSelf_iff.mp h .a) (by decide))

/-- Any subvariety `V ≤ iUbandCloseds` not contained in `uBandCloseds` whose members satisfy
`1 = 1ᶜ`, `botAt x = (topAt x)ᶜ`, `topAt x * x = x`, and `botAt x * x = botAt x` contains
`c3sCloseds` (without assuming commutativity). -/
theorem c3sCloseds_le_of_not_le_uBandCloseds
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} (hVi : V ≤ iUbandCloseds.{w})
    (hnotu : ¬ (V ≤ uBandCloseds.{w}))
    (hEqs : ∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
      (1 : M) = (1 : M)ᶜ ∧ (∀ x : M, botAt x = (topAt x)ᶜ) ∧
        (∀ x : M, topAt x * x = x) ∧ (∀ x : M, botAt x * x = botAt x)) :
    c3sCloseds.{w} ≤ V := by
  have hnot : ¬ (V.1 ⊆ (uBandCloseds.{w}).1) := hnotu
  obtain ⟨⟨M, str⟩, hMV, hMu⟩ := Set.not_subset.mp hnot
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (hVi hMV)
  let _ : IUband M := inst
  have hnc : ¬ ∀ x : M, x = xᶜ := fun hc ↦ hMu (mem_uBandCloseds_of_forall_compl_eq M hc)
  push Not at hnc
  obtain ⟨a, ha⟩ := hnc
  obtain ⟨hone, eq_bt, eq_top, eq_bot⟩ := hEqs M hMV
  have hc_bot : (botAt a)ᶜ = topAt a := by rw [eq_bt a, IMonoid.compl_compl]
  have htb_mul : topAt a * botAt a = botAt a := by rw [botAt_def, ← mul_assoc, eq_top a]
  have hbt_mul : botAt a * topAt a = botAt a := by
    have htu : topAt (botAt a) = topAt a := by
      rw [topAt_def, IMonoid.add_eq_compl_mul_compl, IMonoid.compl_compl, hc_bot, htb_mul, hc_bot]
    calc botAt a * topAt a = botAt a * (botAt a)ᶜ := by rw [hc_bot]
      _ = botAt (botAt a) := (botAt_def _).symm
      _ = (topAt (botAt a))ᶜ := eq_bt (botAt a)
      _ = botAt a := by rw [htu, eq_bt a]
  have htb_ne : topAt a ≠ botAt a := fun hEq ↦ by
    have ha_eq : a = botAt a :=
      calc a = topAt a * a := (eq_top a).symm
        _ = botAt a * a := by rw [hEq]
        _ = botAt a := eq_bot a
    exact ha (by rw [ha_eq, hc_bot, hEq])
  have ht1 : topAt a ≠ 1 := fun hEq ↦ htb_ne (by rw [eq_bt a, hEq, ← hone])
  have hb1 : botAt a ≠ 1 := fun hEq ↦ htb_ne (by rw [← hc_bot, hEq, ← hone])
  let fn : C3s → M := fun | .e => 1 | .a => topAt a | .b => botAt a
  have hfn_inj : Function.Injective fn := by
    rintro ⟨⟩ ⟨⟩ h <;> simp only [fn] at h
    · rfl
    · exact absurd h.symm ht1
    · exact absurd h.symm hb1
    · exact absurd h ht1
    · rfl
    · exact absurd h htb_ne
    · exact absurd h hb1
    · exact absurd h.symm htb_ne
    · rfl
  let emb : C3s ↪[iUbandLang] M := IMonoid.mkEmbedding ⟨fn, hfn_inj⟩
    (fun x y ↦ by
      cases x <;> cases y <;> simp [fn, one_mul, mul_one, IsBand.mul_self, htb_mul, hbt_mul])
    rfl fun x ↦ by
      cases x with | e => exact hone | a => exact eq_bt a | b => exact hc_bot.symm
  exact iUbandVarGen_le_of_embedding_mem hMV emb

/-- Any commutative subvariety `V ≤ iUbandCloseds` properly extending `slCloseds` whose members
satisfy `1 = 1ᶜ` and the `C3s` local-extremum laws contains `c3sCloseds`. -/
theorem c3sCloseds_le_of_slCloseds_lt_of_comm
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} (hVi : V ≤ iUbandCloseds.{w})
    (hlt : slCloseds.{w} < V)
    (hEqs : ∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
      (∀ x y : M, x * y = y * x) ∧ (1 : M) = (1 : M)ᶜ ∧ (∀ x : M, botAt x = (topAt x)ᶜ) ∧
        (∀ x : M, topAt x * x = x) ∧ (∀ x : M, botAt x * x = botAt x)) :
    c3sCloseds.{w} ≤ V := by
  refine c3sCloseds_le_of_not_le_uBandCloseds hVi (fun hu ↦ hlt.not_ge fun B hBV ↦ ?_)
    fun M _ hM ↦ (hEqs M hM).2
  rcases B with ⟨M, str⟩
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (hVi hBV)
  let _ : IUband M := inst
  change Bundled.of (c := iUbandLang.Structure) M ∈ (slCloseds.{w} : Set _)
  rw [slCloseds_eq_models_slFinEquations, mem_modelsFinEquations_iff, slFinEquations_def]
  rintro e (rfl | he)
  · exact (@satisfiesEquation_mulComm_iff M _ _ _).mpr (hEqs M hBV).1
  · exact (mem_modelsFinEquations_iff.mp (hu hBV)) e he

/-- `c3sCloseds` covers `slCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_slCloseds_c3sCloseds : CovBy (slCloseds.{w}) (c3sCloseds.{w}) := by
  refine ⟨slCloseds_lt_c3sCloseds, fun V hlt hle ↦ hle.not_ge ?_⟩
  refine c3sCloseds_le_of_slCloseds_lt_of_comm
    (hle.le.trans (iUbandVarGen_le_iUbandCloseds C3s)) hlt fun M _ hM ↦ ?_
  obtain ⟨hcomm, h1, hchain, htop, hbot⟩ := c3sCloseds_satisfies_identities M (hle.le hM)
  exact ⟨hcomm, h1, fun x ↦ ((hchain x).1.trans (hchain x).2.1).trans (hchain x).2.2, htop, hbot⟩

/-! ### Section 3: `L3s` and `R3s` Covers of `LB` and `RB`, and Finite-Basis Open Problems -/

/-- Five-element `iUbandLang`-substructure `{(e, e), (a, a), (b, b), (a, b), (b, a)}` of
`L3s × L3s`. -/
@[expose] def l3sFiveSubstructure : iUbandLang.Substructure (L3s × L3s) where
  carrier := {p : L3s × L3s | p.1 = .e ↔ p.2 = .e}
  fun_mem := fun {_} f x hx ↦ by
    cases f
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have h0 := hx 0
      simp only [Set.mem_ofPred_eq] at h0 ⊢
      change (x 0).1ᶜ = .e ↔ (x 0).2ᶜ = .e
      generalize x 0 = u at h0 ⊢
      rcases u with ⟨x₁, x₂⟩
      cases x₁ <;> cases x₂ <;> simp_all
    · have h0 := hx 0; have h1 := hx 1
      simp only [Set.mem_ofPred_eq] at h0 h1 ⊢
      change (x 0).1 + (x 1).1 = .e ↔ (x 0).2 + (x 1).2 = .e
      generalize x 0 = u at h0 ⊢; generalize x 1 = v at h1 ⊢
      rcases u with ⟨x₁, x₂⟩; rcases v with ⟨y₁, y₂⟩
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all
    · have h0 := hx 0; have h1 := hx 1
      simp only [Set.mem_ofPred_eq] at h0 h1 ⊢
      change (x 0).1 * (x 1).1 = .e ↔ (x 0).2 * (x 1).2 = .e
      generalize x 0 = u at h0 ⊢; generalize x 1 = v at h1 ⊢
      rcases u with ⟨x₁, x₂⟩; rcases v with ⟨y₁, y₂⟩
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp_all

/-- Underlying carrier type of `l3sFiveSubstructure`. -/
abbrev L3sFiveSubalgebra : Type := ↥l3sFiveSubstructure

/-- Explicit five-element enumeration of `l3sFiveSubstructure`. -/
theorem l3sFiveSubstructure_carrier_eq :
    (l3sFiveSubstructure : Set (L3s × L3s)) =
      {(.e, .e), (.a, .a), (.b, .b), (.a, .b), (.b, .a)} := by
  ext ⟨x, y⟩
  change (x = .e ↔ y = .e) ↔ _
  cases x <;> cases y <;> simp

/-- `l3sFiveSubstructure` equals the `iUbandLang`-substructure generated by `{(a, a), (a, b)}`. -/
theorem closure_l3s_generators_eq_l3sFiveSubstructure :
    Substructure.closure iUbandLang ({(L3s.a, L3s.a), (L3s.a, L3s.b)} : Set (L3s × L3s)) =
      l3sFiveSubstructure := by
  refine le_antisymm ?_ ?_
  · rw [Substructure.closure_le, l3sFiveSubstructure_carrier_eq]
    rintro p (rfl | rfl) <;> simp
  · intro ⟨x, y⟩ hxy
    let S := Substructure.closure iUbandLang ({(L3s.a, L3s.a), (L3s.a, L3s.b)} : Set (L3s × L3s))
    have haa : (L3s.a, L3s.a) ∈ S := Substructure.subset_closure (Or.inl rfl)
    have hab : (L3s.a, L3s.b) ∈ S := Substructure.subset_closure (Or.inr rfl)
    have hee : (L3s.e, L3s.e) ∈ S := S.fun_mem iUbandOneFunc Fin.elim0 fun i ↦ Fin.elim0 i
    have hbb : (L3s.b, L3s.b) ∈ S :=
      S.fun_mem iUbandComplFunc ![(L3s.a, L3s.a)] fun i ↦ by fin_cases i; exact haa
    have hba : (L3s.b, L3s.a) ∈ S :=
      S.fun_mem iUbandComplFunc ![(L3s.a, L3s.b)] fun i ↦ by fin_cases i; exact hab
    change (x = .e ↔ y = .e) at hxy
    cases x <;> cases y <;> first | exact hee | exact haa | exact hbb | exact hab | exact hba |
      (exfalso; simp at hxy)

/-- No `iUbandLang`-homomorphism `L3sFiveSubalgebra →[iUbandLang] L3` factoring through the first
coordinate `(x, y) ↦ x` can be surjective onto `L3`. -/
theorem not_map_compl_fst_l3s_subalgebra (φ : L3sFiveSubalgebra →[iUbandLang] L3)
    (hfst : ∃ g : L3s → L3, ∀ u : L3sFiveSubalgebra, φ u = g u.1.1) :
    ¬ Function.Surjective φ := by
  obtain ⟨g, hg⟩ := hfst
  intro hsurj
  let u_aa : L3sFiveSubalgebra := ⟨(.a, .a), Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
  let u_bb : L3sFiveSubalgebra := ⟨(.b, .b), Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩
  have hcompl : φ u_bb = (φ u_aa)ᶜ := by
    have H := φ.map_fun' iUbandComplFunc ![u_aa]
    have hfun : Structure.funMap iUbandComplFunc ![u_aa] = u_bb := rfl
    have hcomp_rhs : Structure.funMap iUbandComplFunc (φ ∘ ![u_aa]) = (φ u_aa)ᶜ := rfl
    exact hfun ▸ H.trans hcomp_rhs
  rw [L3.compl_self, hg u_bb, hg u_aa] at hcompl
  have himg : ∀ u : L3sFiveSubalgebra, φ u = g .e ∨ φ u = g .a := fun u ↦ by
    rw [hg u]
    cases hu : u.1.1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr hcompl
  have hexh : ∀ z : L3, z = g .e ∨ z = g .a := fun z ↦ by
    obtain ⟨u, rfl⟩ := hsurj z; exact himg u
  rcases hexh .e with he | he <;> rcases hexh .a with ha | ha <;> rcases hexh .b with hb | hb
  · exact absurd (he.trans ha.symm) (by decide)
  · exact absurd (he.trans ha.symm) (by decide)
  · exact absurd (he.trans hb.symm) (by decide)
  · exact absurd (ha.trans hb.symm) (by decide)
  · exact absurd (ha.trans hb.symm) (by decide)
  · exact absurd (he.trans hb.symm) (by decide)
  · exact absurd (he.trans ha.symm) (by decide)
  · exact absurd (he.trans ha.symm) (by decide)

/-- Diagonal-equality `iUbandLang`-homomorphism `L3sFiveSubalgebra →[iUbandLang] L3` sending
`(e, e) ↦ e`, `(a, a), (b, b) ↦ a`, and `(a, b), (b, a) ↦ b`. -/
@[expose] def l3sDiagSubalgebraToL3Hom : L3sFiveSubalgebra →[iUbandLang] L3 where
  toFun u := if u.1.1 = .e then .e else if u.1.1 = u.1.2 then .a else .b
  map_fun' := fun {_} f x ↦ by
    cases f
    · rfl
    · rfl
    · change (if ((x 0).1)ᶜ.1 = .e then L3.e
          else if ((x 0).1)ᶜ.1 = ((x 0).1)ᶜ.2 then .a else .b) =
        (if (x 0).1.1 = .e then L3.e else if (x 0).1.1 = (x 0).1.2 then .a else .b)ᶜ
      generalize (x 0).1 = u
      rcases u with ⟨x₁, x₂⟩
      cases x₁ <;> cases x₂ <;> rfl
    · have hx := (x 0).2; have hy := (x 1).2
      change (x 0).1.1 = .e ↔ (x 0).1.2 = .e at hx
      change (x 1).1.1 = .e ↔ (x 1).1.2 = .e at hy
      change (if ((x 0).1 + (x 1).1).1 = .e then L3.e
          else if ((x 0).1 + (x 1).1).1 = ((x 0).1 + (x 1).1).2 then .a else .b) =
        (if (x 0).1.1 = .e then L3.e else if (x 0).1.1 = (x 0).1.2 then .a else .b) +
        (if (x 1).1.1 = .e then L3.e else if (x 1).1.1 = (x 1).1.2 then .a else .b)
      generalize (x 0).1 = u at hx ⊢; generalize (x 1).1 = v at hy ⊢
      rcases u with ⟨x₁, x₂⟩; rcases v with ⟨y₁, y₂⟩
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> first | rfl | (exfalso; simp_all)
    · have hx := (x 0).2; have hy := (x 1).2
      change (x 0).1.1 = .e ↔ (x 0).1.2 = .e at hx
      change (x 1).1.1 = .e ↔ (x 1).1.2 = .e at hy
      change (if ((x 0).1 * (x 1).1).1 = .e then L3.e
          else if ((x 0).1 * (x 1).1).1 = ((x 0).1 * (x 1).1).2 then .a else .b) =
        (if (x 0).1.1 = .e then L3.e else if (x 0).1.1 = (x 0).1.2 then .a else .b) *
        (if (x 1).1.1 = .e then L3.e else if (x 1).1.1 = (x 1).1.2 then .a else .b)
      generalize (x 0).1 = u at hx ⊢; generalize (x 1).1 = v at hy ⊢
      rcases u with ⟨x₁, x₂⟩; rcases v with ⟨y₁, y₂⟩
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> first | rfl | (exfalso; simp_all)
  map_rel' r := Empty.elim r

@[simp] theorem l3sDiagSubalgebraToL3Hom_apply (u : L3sFiveSubalgebra) :
    l3sDiagSubalgebraToL3Hom u =
      (if u.1.1 = .e then .e else if u.1.1 = u.1.2 then .a else .b) := rfl

/-- `l3sDiagSubalgebraToL3Hom` is surjective onto `L3`. -/
theorem l3sDiagSubalgebraToL3Hom_surjective : Function.Surjective l3sDiagSubalgebraToL3Hom := by
  rintro (_ | _ | _)
  · exact ⟨⟨(.e, .e), Iff.intro (fun _ ↦ rfl) (fun _ ↦ rfl)⟩, rfl⟩
  · exact ⟨⟨(.a, .a), Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩, rfl⟩
  · exact ⟨⟨(.a, .b), Iff.intro (fun h ↦ nomatch h) (fun h ↦ nomatch h)⟩, rfl⟩

private lemma iUbandVarGen_prod_self (A : Type u) [iUbandLang.Structure A] [Nonempty A] :
    iUbandVarGen.{u, w} (A × A) = iUbandVarGen.{u, w} A := by
  ext B
  let _ : iUbandLang.Structure B := B.str
  rw [show B = Bundled.of (c := iUbandLang.Structure) B from rfl,
    bundled_mem_iUbandVarGen_iff, bundled_mem_iUbandVarGen_iff, finEqTheory_prod, Set.inter_self]

/-- `lbCloseds` is a proper subvariety of `l3sCloseds`. -/
theorem lbCloseds_lt_l3sCloseds : lbCloseds.{w} < l3sCloseds.{w} := by
  rw [lbCloseds_eq_iUbandVarGen_l3, l3sCloseds_def]
  have hle : iUbandVarGen.{0, w} L3 ≤ iUbandVarGen.{0, w} L3s :=
    (iUbandVarGen_mono_of_surjective l3sDiagSubalgebraToL3Hom l3sDiagSubalgebraToL3Hom_surjective)
      |>.trans ((iUbandVarGen_mono_of_embedding l3sFiveSubstructure.subtype).trans
        (iUbandVarGen_prod_self L3s).le)
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := L3s) (B := L3) (n := 1)
    complSelfFinEquation.2.1 complSelfFinEquation.2.2
    (satisfiesEquation_complSelf_iff.mpr fun _ ↦ rfl)
    (fun h ↦ absurd (satisfiesEquation_complSelf_iff.mp h .a) (by decide)) hEq.symm.le

/-- `rbCloseds` is a proper subvariety of `r3sCloseds`. -/
theorem rbCloseds_lt_r3sCloseds : rbCloseds.{w} < r3sCloseds.{w} := by
  rw [rbCloseds_eq_iUbandVarGen_r3, r3sCloseds_def]
  have hle : iUbandVarGen.{0, w} R3 ≤ iUbandVarGen.{0, w} R3s := fun B hB ↦ by
    rcases B with ⟨M, str⟩
    let _ : iUbandLang.Structure M := str
    have hL3_le : iUbandVarGen.{0, w} L3 ≤ iUbandVarGen.{0, w} L3s := by
      rw [← lbCloseds_eq_iUbandVarGen_l3, ← l3sCloseds_def]; exact lbCloseds_lt_l3sCloseds.le
    have hsub : iUbandLang.finEqTheory L3s ⊆ iUbandLang.finEqTheory L3 := fun eq heq ↦
      (Language.Equiv.ulift iUbandLang L3).satisfiesEquation_iff.mp
        ((bundled_mem_iUbandVarGen_iff L3s (ULift.{w} L3)).mp
          (hL3_le (bundled_ulift_mem_iUbandVarGen L3)) eq heq)
    rw [show Bundled.mk M str = Bundled.of (c := iUbandLang.Structure) M from rfl,
      bundled_mem_iUbandVarGen_iff] at hB ⊢
    rintro ⟨n, s, t⟩ hst
    have hL3s : iUbandLang.SatisfiesEquation L3s (opTerm s) (opTerm t) :=
      (satisfiesEquation_mulOpposite_iff s t).mp
        (R3s.equivMulOppositeL3s.satisfiesEquation_iff.mp hst)
    have hL3 : iUbandLang.SatisfiesEquation L3 (opTerm s) (opTerm t) :=
      mem_finEqTheory_iff.mp (@hsub ⟨n, opTerm s, opTerm t⟩ (mem_finEqTheory_iff.mpr hL3s))
    have hR3 : iUbandLang.SatisfiesEquation R3 s t :=
      R3.equivMulOppositeL3.satisfiesEquation_iff.mpr
        ((satisfiesEquation_mulOpposite_iff s t).mpr hL3)
    exact hB ⟨n, s, t⟩ hR3
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := R3s) (B := R3) (n := 1)
    complSelfFinEquation.2.1 complSelfFinEquation.2.2
    (satisfiesEquation_complSelf_iff.mpr fun _ ↦ rfl)
    (fun h ↦ absurd (satisfiesEquation_complSelf_iff.mp h .a) (by decide)) hEq.symm.le

/-- Four-element commutative i-uband `C2 × C2` with coordinate-swap involution `(x, y)ᶜ := (y, x)`.
-/
structure C2SwapProd : Type where
  /-- Underlying pair in `C2 × C2`. -/
  toProd : C2 × C2
  deriving DecidableEq

namespace C2SwapProd
instance instFintype : Fintype C2SwapProd :=
  Fintype.ofEquiv (C2 × C2) ⟨fun p ↦ ⟨p⟩, toProd, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
instance instNontrivial : Nontrivial C2SwapProd := ⟨⟨(1, C2.bot)⟩, ⟨(C2.bot, 1)⟩, by decide⟩
instance instCommMonoid : CommMonoid C2SwapProd where
  one := ⟨(1, 1)⟩
  mul p q := ⟨p.toProd * q.toProd⟩
  mul_assoc a b c := congrArg mk (mul_assoc a.toProd b.toProd c.toProd)
  one_mul a := congrArg mk (one_mul a.toProd)
  mul_one a := congrArg mk (mul_one a.toProd)
  mul_comm a b := congrArg mk (mul_comm a.toProd b.toProd)
instance instCompl : Compl C2SwapProd where compl p := ⟨p.toProd.swap⟩
instance instIUband : IUband C2SwapProd :=
  IUband.ofMulCompl C2SwapProd (fun ⟨⟨_, _⟩⟩ ↦ rfl) (fun ⟨⟨x, y⟩⟩ ↦ by cases x <;> cases y <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup C2SwapProd :=
  ⟨fun ⟨⟨x₁, x₂⟩⟩ ⟨⟨y₁, y₂⟩⟩ ↦ by cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl⟩
/-- `C2SwapProd` satisfies `p * q = p + q`. -/
theorem mul_eq_add (p q : C2SwapProd) : p * q = p + q := by
  rcases p with ⟨⟨x₁, x₂⟩⟩; rcases q with ⟨⟨y₁, y₂⟩⟩
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
end C2SwapProd

/-- `lbCloseds ⊔ iUbandVarGen C2SwapProd` properly extends `lbCloseds` and satisfies both
left-regularity and `x * y = x + y`, yet does not contain `l3sCloseds`. -/
theorem not_l3sCloseds_le_lb_sup_c2SwapProd :
    let V := lbCloseds.{w} ⊔ iUbandVarGen.{0, w} C2SwapProd
    V ≤ iUbandCloseds.{w} ∧ lbCloseds.{w} < V ∧
      (∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
        IsLeftRegularSemigroup M ∧ ∀ x y : M, x * y = x + y) ∧
      ¬ (l3sCloseds.{w} ≤ V) := by
  dsimp only
  let V := lbCloseds.{w} ⊔ iUbandVarGen.{0, w} C2SwapProd
  have hVi : V ≤ iUbandCloseds.{w} :=
    sup_le (lbCloseds_le_uBandCloseds.trans uBandCloseds_le_iUbandCloseds)
      (iUbandVarGen_le_iUbandCloseds C2SwapProd)
  have hlt : lbCloseds.{w} < V := by
    refine lt_of_le_of_ne le_sup_left fun hEq ↦ ?_
    have hle : iUbandVarGen.{0, w} C2SwapProd ≤ lbCloseds.{w} := le_sup_right.trans hEq.symm.le
    rw [lbCloseds_eq_iUbandVarGen_l3] at hle
    exact not_iUbandVarGen_le_of_not_satisfies (A := C2SwapProd) (B := L3) (n := 1)
      complSelfFinEquation.2.1 complSelfFinEquation.2.2
      (satisfiesEquation_complSelf_iff.mpr fun _ ↦ rfl)
      (fun h ↦ absurd (satisfiesEquation_complSelf_iff.mp h ⟨(1, C2.bot)⟩) (by decide)) hle
  have hsat : ∀ (e : iUbandLang.FinEquation),
      iUbandLang.SatisfiesEquation L3 e.2.1 e.2.2 →
      iUbandLang.SatisfiesEquation C2SwapProd e.2.1 e.2.2 →
      ∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
        iUbandLang.SatisfiesEquation M e.2.1 e.2.2 := by
    intro e h1 h2 M _ hM
    have hsub : V ≤ ⟨iUbandLang.modelsFinEquations {e}, classHSP_modelsFinEquations {e}⟩ := by
      refine sup_le ?_ ?_
      · rw [lbCloseds_eq_iUbandVarGen_l3]
        change (iUbandVarGen.{0, w} L3 : Set _) ⊆ iUbandLang.modelsFinEquations {e}
        rw [iUbandVarGen_def]
        exact modelsFinEquations_anti (Set.singleton_subset_iff.mpr (mem_finEqTheory_iff.mpr h1))
      · change (iUbandVarGen.{0, w} C2SwapProd : Set _) ⊆ iUbandLang.modelsFinEquations {e}
        rw [iUbandVarGen_def]
        exact modelsFinEquations_anti (Set.singleton_subset_iff.mpr (mem_finEqTheory_iff.mpr h2))
    exact mem_modelsFinEquations_iff.mp (hsub hM) e (Set.mem_singleton e)
  refine ⟨hVi, hlt, fun M _ hM ↦ ?_, fun hle ↦ ?_⟩
  · refine ⟨satisfiesEquation_leftReg_iff.mp <| hsat leftRegFinEquation
      (satisfiesEquation_leftReg_iff.mpr inferInstance)
      (satisfiesEquation_leftReg_iff.mpr inferInstance) M hM, fun x y ↦ ?_⟩
    have H := hsat ⟨2, mulTerm (.var 0) (.var 1), addTerm (.var 0) (.var 1)⟩
      (satisfiesEquation_iff.mpr fun v ↦ by
        cases h0 : v 0 <;> cases h1 : v 1 <;>
          simp only [realize_mulTerm, realize_addTerm, Term.realize_var, h0, h1] <;> rfl)
      (satisfiesEquation_iff.mpr fun v ↦ by simp [C2SwapProd.mul_eq_add]) M hM
    simpa only [realize_mulTerm, realize_addTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using satisfiesEquation_iff.mp H ![x, y]
  · have hmem : @Bundled.of iUbandLang.Structure (ULift.{w} L3s) instStructureIMonoid ∈
        (V : Set _) := by
      apply hle
      rw [instStructureIMonoid_ulift_eq L3s]
      exact bundled_ulift_mem_iUbandVarGen L3s
    have hUL := hsat ⟨1, topAtTerm (.var 0), complTerm (topAtTerm (.var 0))⟩
      (satisfiesEquation_iff.mpr fun v ↦ by
        cases h : v 0 <;> simp only [realize_topAtTerm, realize_complTerm, Term.realize_var, h,
          topAt_def] <;> rfl)
      (satisfiesEquation_iff.mpr fun v ↦ by
        simp only [realize_topAtTerm, realize_complTerm, Term.realize_var]
        rcases v 0 with ⟨⟨x, y⟩⟩; cases x <;> cases y <;> rfl)
      (ULift.{w} L3s) hmem
    rw [instStructureIMonoid_ulift_eq L3s] at hUL
    have hL3s := (Language.Equiv.ulift iUbandLang L3s).satisfiesEquation_iff.mp hUL
    exact absurd (satisfiesEquation_iff.mp hL3s ![L3s.a]) (by decide)

/-- For any variety `V` whose i-uband members satisfy left-regularity and `x * y = x + y`,
`l3sCloseds ≤ V` holds iff some member fails `topAt x = (topAt x)ᶜ`. -/
theorem l3sCloseds_le_iff_not_topAt_eq_compl
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds}
    (hlr_ma : ∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
      IsLeftRegularSemigroup M ∧ ∀ x y : M, x * y = x + y) :
    l3sCloseds.{w} ≤ V ↔
      ¬ ∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
        ∀ x : M, topAt x = (topAt x)ᶜ := by
  refine ⟨fun hle hall ↦ ?_, fun hnot ↦ ?_⟩
  · have hmem : @Bundled.of iUbandLang.Structure (ULift.{w} L3s) instStructureIMonoid ∈
        (l3sCloseds.{w} : Set _) := by
      rw [instStructureIMonoid_ulift_eq L3s]
      exact bundled_ulift_mem_iUbandVarGen L3s
    exact absurd (congrArg ULift.down (hall (ULift.{w} L3s) (hle hmem) (ULift.up .a))) (by decide)
  · push Not at hnot
    obtain ⟨M, inst, hMV, a, ha⟩ := hnot
    let _ : IUband M := inst
    obtain ⟨instLR, eq_ma⟩ := hlr_ma M hMV
    have h10 : (1 : M) = 0 := one_eq_zero_of_forall_mul_eq_add eq_ma
    have h1c : (1 : M)ᶜ = 1 := by rw [IMonoid.compl_one, ← h10]
    let u : M := topAt a
    have hu_eq : u = a * aᶜ := by change topAt a = a * aᶜ; rw [topAt_def, ← eq_ma]
    have huc_eq : uᶜ = aᶜ * a := by
      rw [hu_eq, IMonoid.compl_mul, IMonoid.compl_compl, ← eq_ma]
    have hu1 : u ≠ 1 := fun h1 ↦ ha (by rw [show topAt a = u from rfl, h1, h1c])
    have huc1 : uᶜ ≠ 1 := fun h1 ↦ ha <|
      calc topAt a = u := rfl
        _ = (uᶜ)ᶜ := (IMonoid.compl_compl u).symm
        _ = 1ᶜ := by rw [h1]
        _ = 1 := h1c
        _ = uᶜ := h1.symm
    have hu_uc : u * uᶜ = u := by
      calc u * uᶜ = u * (aᶜ * a) := by rw [huc_eq]
        _ = (a * aᶜ) * (aᶜ * a) := by rw [hu_eq]
        _ = (a * (aᶜ * aᶜ)) * a := by simp only [mul_assoc]
        _ = a * aᶜ * a := by rw [IsBand.mul_self aᶜ]
        _ = a * aᶜ := IsLeftRegularSemigroup.mul_mul_self a aᶜ
        _ = u := hu_eq.symm
    have huc_u : uᶜ * u = uᶜ := by
      calc uᶜ * u = (aᶜ * a) * u := by rw [huc_eq]
        _ = (aᶜ * a) * (a * aᶜ) := by rw [hu_eq]
        _ = (aᶜ * (a * a)) * aᶜ := by simp only [mul_assoc]
        _ = aᶜ * a * aᶜ := by rw [IsBand.mul_self a]
        _ = aᶜ * a := IsLeftRegularSemigroup.mul_mul_self aᶜ a
        _ = uᶜ := huc_eq.symm
    let fn : L3s → M := fun | .e => 1 | .a => u | .b => uᶜ
    have hfn_inj : Function.Injective fn := by
      rintro ⟨⟩ ⟨⟩ h <;> simp only [fn] at h
      · rfl
      · exact absurd h.symm hu1
      · exact absurd h.symm huc1
      · exact absurd h hu1
      · rfl
      · exact absurd h ha
      · exact absurd h huc1
      · exact absurd h.symm ha
      · rfl
    let emb : L3s ↪[iUbandLang] M := IMonoid.mkEmbedding ⟨fn, hfn_inj⟩
      (fun x y ↦ by cases x <;> cases y <;>
        simp [fn, one_mul, mul_one, IsBand.mul_self, hu_uc, huc_u])
      rfl fun x ↦ by
        cases x with | e => exact h1c.symm | a => rfl | b => exact (IMonoid.compl_compl u).symm
    exact iUbandVarGen_le_of_embedding_mem hMV emb

/-- Any variety `V ≤ iUbandCloseds` properly extending `lbCloseds` whose members satisfy
left-regularity, `x * y = x + y`, and `topAt x = x` contains `l3sCloseds`. -/
theorem l3sCloseds_le_of_lbCloseds_lt
    {V : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds} (hVi : V ≤ iUbandCloseds.{w})
    (hlt : lbCloseds.{w} < V)
    (hEqs : ∀ (M : Type w) [IUband M], Bundled.of (c := iUbandLang.Structure) M ∈ (V : Set _) →
      IsLeftRegularSemigroup M ∧ (∀ x y : M, x * y = x + y) ∧ ∀ x : M, topAt x = x) :
    l3sCloseds.{w} ≤ V := by
  refine (l3sCloseds_le_iff_not_topAt_eq_compl fun M _ hM ↦
    ⟨(hEqs M hM).1, (hEqs M hM).2.1⟩).mpr fun hall ↦ hlt.not_ge fun B hBV ↦ ?_
  rcases B with ⟨M, str⟩
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (hVi hBV)
  let _ : IUband M := inst
  obtain ⟨hlr, _, htop⟩ := hEqs M hBV
  change Bundled.of (c := iUbandLang.Structure) M ∈ (lbCloseds.{w} : Set _)
  rw [lbCloseds_def, mem_modelsFinEquations_iff, lbFinEquations_def]
  rintro e (rfl | he)
  · exact (@satisfiesEquation_leftReg_iff M _ _ _).mpr hlr
  · exact (mem_modelsFinEquations_iff.mp (mem_uBandCloseds_of_forall_compl_eq M fun x ↦
      (htop x).symm.trans ((hall M hBV x).trans (congrArg Compl.compl (htop x))))) e he

/-- `l3sCloseds` covers `lbCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_lbCloseds_l3sCloseds : CovBy (lbCloseds.{w}) (l3sCloseds.{w}) := by
  refine ⟨lbCloseds_lt_l3sCloseds, fun V hlt hle ↦ hle.not_ge ?_⟩
  refine l3sCloseds_le_of_lbCloseds_lt (hle.le.trans (iUbandVarGen_le_iUbandCloseds L3s)) hlt
    fun M _ hM ↦ ?_
  have sat := (bundled_mem_iUbandVarGen_iff L3s M).mp (hle.le hM)
  refine ⟨satisfiesEquation_leftReg_iff.mp
      (sat leftRegFinEquation (satisfiesEquation_leftReg_iff.mpr inferInstance)),
    fun x y ↦ ?_, fun x ↦ ?_⟩
  · simpa only [realize_mulTerm, realize_addTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using satisfiesEquation_iff.mp
        (sat ⟨2, mulTerm (.var 0) (.var 1), addTerm (.var 0) (.var 1)⟩
          (satisfiesEquation_iff.mpr fun v ↦ by simp [L3s.mul_eq_add])) ![x, y]
  · simpa only [realize_topAtTerm, Term.realize_var, Matrix.cons_val_zero] using
      satisfiesEquation_iff.mp (sat ⟨1, topAtTerm (.var 0), .var 0⟩
        (satisfiesEquation_iff.mpr fun v ↦ by
          cases h : v 0 <;> simp only [realize_topAtTerm, Term.realize_var, h, topAt_def] <;>
            rfl)) ![x]

/-- `r3sCloseds` covers `rbCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_rbCloseds_r3sCloseds : CovBy (rbCloseds.{w}) (r3sCloseds.{w}) := by
  refine ⟨rbCloseds_lt_r3sCloseds, fun V hlt hle ↦ ?_⟩
  have hnot : ¬ (V.1 ⊆ (rbCloseds.{w}).1) := hlt.not_ge
  obtain ⟨⟨M, str⟩, hMV, hMrb⟩ := Set.not_subset.mp hnot
  have hMr3s : Bundled.mk M str ∈ (r3sCloseds.{w} : Set _) := hle.le hMV
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (iUbandVarGen_le_iUbandCloseds R3s hMr3s)
  let _ : IUband M := inst
  have sat := (bundled_mem_iUbandVarGen_iff R3s M).mp hMr3s
  have instRR : IsRightRegularSemigroup M := satisfiesEquation_rightReg_iff.mp
    (sat rightRegFinEquation (satisfiesEquation_rightReg_iff.mpr inferInstance))
  have eq_ma : ∀ x y : M, x * y = x + y := fun x y ↦ by
    simpa only [realize_mulTerm, realize_addTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using satisfiesEquation_iff.mp
        (sat ⟨2, mulTerm (.var 0) (.var 1), addTerm (.var 0) (.var 1)⟩
          (satisfiesEquation_iff.mpr fun v ↦ by simp [R3s.mul_eq_add])) ![x, y]
  have eq_ctop : ∀ x : M, (topAt x)ᶜ = x := fun x ↦ by
    simpa only [realize_complTerm, realize_topAtTerm, Term.realize_var, Matrix.cons_val_zero] using
      satisfiesEquation_iff.mp (sat ⟨1, complTerm (topAtTerm (.var 0)), .var 0⟩
        (satisfiesEquation_iff.mpr fun v ↦ by
          cases h : v 0 <;> simp only [realize_complTerm, realize_topAtTerm, Term.realize_var, h,
            topAt_def] <;> rfl)) ![x]
  have hnc : ¬ ∀ x : M, x = xᶜ := fun hc ↦ hMrb <| by
    change Bundled.of (c := iUbandLang.Structure) M ∈ (rbCloseds.{w} : Set _)
    rw [rbCloseds_def, mem_modelsFinEquations_iff, rbFinEquations_def]
    rintro e (rfl | he)
    · exact (@satisfiesEquation_rightReg_iff M _ _ _).mpr instRR
    · exact (mem_modelsFinEquations_iff.mp (mem_uBandCloseds_of_forall_compl_eq M hc)) e he
  push Not at hnc
  obtain ⟨a, ha⟩ := hnc
  have h10 : (1 : M) = 0 := one_eq_zero_of_forall_mul_eq_add eq_ma
  have h1c : (1 : M)ᶜ = 1 := by rw [IMonoid.compl_one, ← h10]
  have ha1 : a ≠ 1 := fun h1 ↦ ha (by rw [h1, h1c])
  have hac1 : aᶜ ≠ 1 := fun h1 ↦ ha <|
    calc a = (aᶜ)ᶜ := (IMonoid.compl_compl a).symm
      _ = 1ᶜ := by rw [h1]
      _ = 1 := h1c
      _ = aᶜ := h1.symm
  have ha_ac : a * aᶜ = aᶜ := by
    calc a * aᶜ = topAt a := by rw [eq_ma, topAt_def]
      _ = ((topAt a)ᶜ)ᶜ := (IMonoid.compl_compl _).symm
      _ = aᶜ := by rw [eq_ctop]
  have hac_a : aᶜ * a = a := by
    calc aᶜ * a = topAt aᶜ := by rw [eq_ma, topAt_def, IMonoid.compl_compl]
      _ = ((topAt aᶜ)ᶜ)ᶜ := (IMonoid.compl_compl _).symm
      _ = a := by rw [eq_ctop, IMonoid.compl_compl]
  let fn : R3s → M := fun | .e => 1 | .a => a | .b => aᶜ
  have hfn_inj : Function.Injective fn := by
    rintro ⟨⟩ ⟨⟩ h <;> simp only [fn] at h
    · rfl
    · exact absurd h.symm ha1
    · exact absurd h.symm hac1
    · exact absurd h ha1
    · rfl
    · exact absurd h ha
    · exact absurd h hac1
    · exact absurd h.symm ha
    · rfl
  let emb : R3s ↪[iUbandLang] M := IMonoid.mkEmbedding ⟨fn, hfn_inj⟩
    (fun x y ↦ by cases x <;> cases y <;>
      simp [fn, one_mul, mul_one, IsBand.mul_self, ha_ac, hac_a])
    rfl fun x ↦ by
      cases x with | e => exact h1c.symm | a => rfl | b => exact (IMonoid.compl_compl a).symm
  exact hle.not_ge (iUbandVarGen_le_of_embedding_mem hMV emb)

/-- Open finite-basis problem for the variety `c3sCloseds` generated by `C3s`. -/
@[expose] def C3sFiniteBasisProblem : Prop := FirstOrder.Language.IsFinitelyBased iUbandLang C3s
theorem c3sFiniteBasisProblem_def :
    C3sFiniteBasisProblem = FirstOrder.Language.IsFinitelyBased iUbandLang C3s := rfl
@[simp] theorem c3sFiniteBasisProblem_iff :
    C3sFiniteBasisProblem ↔ FirstOrder.Language.IsFinitelyBased iUbandLang C3s := Iff.rfl

/-- Open finite-basis problem for the variety `l3sCloseds` generated by `L3s`. -/
@[expose] def L3sFiniteBasisProblem : Prop := FirstOrder.Language.IsFinitelyBased iUbandLang L3s
theorem l3sFiniteBasisProblem_def :
    L3sFiniteBasisProblem = FirstOrder.Language.IsFinitelyBased iUbandLang L3s := rfl
@[simp] theorem l3sFiniteBasisProblem_iff :
    L3sFiniteBasisProblem ↔ FirstOrder.Language.IsFinitelyBased iUbandLang L3s := Iff.rfl

/-- Open finite-basis problem for the variety `r3sCloseds` generated by `R3s`. -/
@[expose] def R3sFiniteBasisProblem : Prop := FirstOrder.Language.IsFinitelyBased iUbandLang R3s
theorem r3sFiniteBasisProblem_def :
    R3sFiniteBasisProblem = FirstOrder.Language.IsFinitelyBased iUbandLang R3s := rfl
@[simp] theorem r3sFiniteBasisProblem_iff :
    R3sFiniteBasisProblem ↔ FirstOrder.Language.IsFinitelyBased iUbandLang R3s := Iff.rfl

end Papers.arxiv_2503_10816
