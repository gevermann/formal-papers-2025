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
# Commutative Covers `IBSL` (`WK`) and `KA` (`SK`) of `SL` and `BA`

This module formalizes the commutative covering relations in §7 of `arXiv:2503.10816` (*On the
structure and theory of McCarthy algebras*): the join decomposition `ibslCloseds = slCloseds ⊔
baCloseds`, the Shannon Boolean completeness criterion, and the covering relations `baCloseds ⋖
ibslCloseds`, `slCloseds ⋖ ibslCloseds`, and `baCloseds ⋖ kaCloseds`.

## Main declarations

- `twoProdC2ToWKHom`, `twoProdC2ToWKHom_surjective`, `ibslCloseds_eq_slCloseds_sup_baCloseds`.
- `baCloseds_lt_ibslCloseds`, `slCloseds_lt_ibslCloseds`, `covBy_baCloseds_ibslCloseds`,
  `covBy_slCloseds_ibslCloseds`.
- `baCloseds_lt_kaCloseds`, `covBy_baCloseds_kaCloseds`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{fig:subvars}` & Section 7 (ll. 3072–3118): `twoProdC2ToWKHom`,
  `ibslCloseds_eq_slCloseds_sup_baCloseds`, `covBy_baCloseds_ibslCloseds`,
  `covBy_slCloseds_ibslCloseds`, `covBy_baCloseds_kaCloseds`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 1: Involutive Bisemilattices (`IBSL = V(WK)`) Cover `BA` and `SL` -/

/-- Surjective `iUbandLang`-homomorphism `Two × C2 →[iUbandLang] WK` sending `(0, 1) ↦ 0`,
`(1, 1) ↦ 1`, and `(x, bot) ↦ eps`. -/
@[expose] def twoProdC2ToWKHom : Two × C2 →[iUbandLang] WK :=
  IMonoid.mkHom
    (fun | (_, .bot) => .eps | (.zero, .one) => 0 | (.one, .one) => 1)
    (by rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ <;> rfl) rfl (by rintro ⟨⟨⟩, ⟨⟩⟩ <;> rfl)

/-- `twoProdC2ToWKHom` is surjective onto `WK`. -/
theorem twoProdC2ToWKHom_surjective : Function.Surjective twoProdC2ToWKHom := by
  rintro (_ | _ | _)
  · exact ⟨(0, 1), rfl⟩
  · exact ⟨(1, 1), rfl⟩
  · exact ⟨(0, C2.bot), rfl⟩

/-- The variety `ibslCloseds` (`IBSL = V(WK)`) equals the join `slCloseds ⊔ baCloseds`. -/
theorem ibslCloseds_eq_slCloseds_sup_baCloseds :
    ibslCloseds.{w} = slCloseds.{w} ⊔ baCloseds.{w} := by
  refine le_antisymm ?_ (sup_le
    (iUbandVarGen_mono_of_surjective WK.toC2Hom WK.toC2Hom_surjective)
    (iUbandVarGen_mono_of_embedding (Two.embedOfOneNeZero WK.one_ne_zero)))
  let J := slCloseds.{w} ⊔ baCloseds.{w}
  obtain ⟨_, _, hP⟩ := eq_classHSP_iff.mp (J.2 : iUbandLang.classHSP (J : Set _) = _).symm
  let fam : ULift.{w} Bool → Bundled.{w} iUbandLang.Structure := fun b ↦
    match b.down with
    | true => Bundled.of (ULift.{w} Two)
    | false => Bundled.of (ULift.{w} C2)
  have hfam : ∀ b, fam b ∈ (J : Set _) := fun ⟨b⟩ ↦ by
    cases b
    · exact (@le_sup_left _ _ slCloseds.{w} baCloseds.{w})
        (bundled_ulift_mem_iUbandVarGen C2)
    · exact (@le_sup_right _ _ slCloseds.{w} baCloseds.{w})
        (bundled_ulift_mem_iUbandVarGen Two)
  have hProd : Bundled.of (c := iUbandLang.Structure) (∀ b : ULift.{w} Bool, fam b) ∈
      (J : Set _) := hP ⟨ULift.{w} Bool, fam, hfam, ⟨Language.Equiv.refl _ _⟩⟩
  let toProdHom : (∀ b : ULift.{w} Bool, fam b) →[iUbandLang] Two × C2 :=
    { toFun := fun g ↦ ((g (ULift.up true)).down, (g (ULift.up false)).down)
      map_fun' := fun {_} f x ↦ by cases f <;> rfl
      map_rel' := fun r ↦ Empty.elim r }
  have htoProd : Function.Surjective toProdHom := fun ⟨a, c⟩ ↦
    ⟨fun ⟨b⟩ ↦ match b with | true => ULift.up a | false => ULift.up c, rfl⟩
  exact iUbandVarGen_le_of_surjective_mem hProd (twoProdC2ToWKHom.comp toProdHom)
    (twoProdC2ToWKHom_surjective.comp htoProd)

private lemma shannon_mul {M : Type*} [IUband M]
    (hcomm : ∀ x y : M, x * y = y * x) (hdist : ∀ x y z : M, x * (y + z) = x * y + x * z)
    (hbot : ∀ x : M, botAt x = 0) {α : Type*} (u : iUbandLang.Term α) (v v' : α → M) (a : M)
    (hv : ∀ i, a * v i = a * v' i) : a * u.realize v = a * u.realize v' := by
  have hmul_dist : ∀ x y : M, a * (x * y) = (a * x) * (a * y) := fun x y ↦ by
    calc a * (x * y) = (a * a) * (x * y) := by rw [IsBand.mul_self]
      _ = a * (a * (x * y)) := mul_assoc a a (x * y)
      _ = a * ((a * x) * y) := by rw [← mul_assoc a x y]
      _ = a * ((x * a) * y) := by rw [hcomm a x]
      _ = (a * x) * (a * y) := by rw [mul_assoc x a y, ← mul_assoc a x (a * y)]
  have hcompl_step : ∀ x : M, a * xᶜ = a * (a * x)ᶜ := fun x ↦ by
    calc a * xᶜ = 0 + a * xᶜ := (IMonoid.zero_add _).symm
      _ = a * aᶜ + a * xᶜ := by rw [← hbot a, botAt_def]
      _ = a * (a * x)ᶜ := by rw [← hdist, ← IMonoid.compl_mul]
  induction u with
  | var i => exact hv i
  | func f ts ih =>
    cases f
    · rfl
    · rfl
    · change a * ((ts 0).realize v)ᶜ = a * ((ts 0).realize v')ᶜ
      rw [hcompl_step, ih 0, ← hcompl_step]
    · change a * ((ts 0).realize v + (ts 1).realize v) =
        a * ((ts 0).realize v' + (ts 1).realize v')
      rw [hdist, ih 0, ih 1, ← hdist]
    · change a * ((ts 0).realize v * (ts 1).realize v) =
        a * ((ts 0).realize v' * (ts 1).realize v')
      rw [hmul_dist, ih 0, ih 1, ← hmul_dist]

private lemma mem_baCloseds_of_comm_dist_botAt_zero {M : Type w} [IUband M]
    (hcomm : ∀ x y : M, x * y = y * x) (hdist : ∀ x y z : M, x * (y + z) = x * y + x * z)
    (hbot : ∀ x : M, botAt x = 0) :
    Bundled.of (c := iUbandLang.Structure) M ∈ (baCloseds.{w} : Set _) := by
  have hmul_zero : ∀ x : M, x * 0 = 0 := fun x ↦ by
    calc x * 0 = x * (x * xᶜ) := by rw [← botAt_def, hbot x]
      _ = 0 := by rw [← mul_assoc, IsBand.mul_self, ← botAt_def, hbot x]
  have htop : ∀ x : M, x + xᶜ = 1 := fun x ↦ IMonoid.compl_injective <| by
    rw [IMonoid.compl_add, IMonoid.compl_compl, hcomm, ← botAt_def, hbot x, IMonoid.compl_one]
  refine (bundled_mem_iUbandVarGen_iff Two M).mpr fun ⟨n, s, t⟩ hst ↦ ?_
  have step : ∀ (k : ℕ) (hk : k ≤ n) (v : Fin n → M),
      (∀ i : Fin n, k ≤ i.1 → v i = 0 ∨ v i = 1) → s.realize v = t.realize v := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      by_cases h10 : (1 : M) = 0
      · have hsub : ∀ x : M, x = 0 := fun x ↦ by rw [← mul_one x, h10, hmul_zero]
        exact (hsub _).trans (hsub _).symm
      · classical
        let g : Two →[iUbandLang] M := (Two.embedOfOneNeZero h10).toHom
        let w : Fin n → Two := fun i ↦ if v i = 1 then 1 else 0
        have hvw : v = g ∘ w := funext fun i ↦ by
          rcases hv i (Nat.zero_le _) with h0 | h1
          · simp [g, w, h0, Ne.symm h10]
          · simp [g, w, h1]
        rw [hvw, realize_comp_hom, realize_comp_hom, satisfiesEquation_iff.mp hst w]
    | succ k ih =>
      intro hk v hv
      classical
      let idx : Fin n := ⟨k, hk⟩
      let a : M := v idx
      let v₁ : Fin n → M := Function.update v idx 1
      let v₀ : Fin n → M := Function.update v idx 0
      have hv1 : ∀ i : Fin n, k ≤ i.1 → v₁ i = 0 ∨ v₁ i = 1 := fun i hi ↦ by
        by_cases h : i = idx
        · subst h; exact Or.inr (Function.update_self idx 1 v)
        · have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
          dsimp only [v₁]; rw [Function.update_of_ne h]; exact hv i (by omega)
      have hv0 : ∀ i : Fin n, k ≤ i.1 → v₀ i = 0 ∨ v₀ i = 1 := fun i hi ↦ by
        by_cases h : i = idx
        · subst h; exact Or.inl (Function.update_self idx 0 v)
        · have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
          dsimp only [v₀]; rw [Function.update_of_ne h]; exact hv i (by omega)
      have hmul1 : ∀ i : Fin n, a * v i = a * v₁ i := fun i ↦ by
        by_cases h : i = idx
        · subst h; simp only [v₁, Function.update_self, mul_one]; exact IsBand.mul_self a
        · dsimp only [v₁]; rw [Function.update_of_ne h]
      have hmul0 : ∀ i : Fin n, aᶜ * v i = aᶜ * v₀ i := fun i ↦ by
        by_cases h : i = idx
        · subst h; simp only [v₀, Function.update_self, hmul_zero]
          rw [hcomm, ← botAt_def, hbot a]
        · dsimp only [v₀]; rw [Function.update_of_ne h]
      have eq1 : a * s.realize v = a * t.realize v :=
        (shannon_mul hcomm hdist hbot s v v₁ a hmul1).trans
          ((congrArg (a * ·) (ih (Nat.le_of_succ_le hk) v₁ hv1)).trans
            (shannon_mul hcomm hdist hbot t v v₁ a hmul1).symm)
      have eq0 : aᶜ * s.realize v = aᶜ * t.realize v :=
        (shannon_mul hcomm hdist hbot s v v₀ aᶜ hmul0).trans
          ((congrArg (aᶜ * ·) (ih (Nat.le_of_succ_le hk) v₀ hv0)).trans
            (shannon_mul hcomm hdist hbot t v v₀ aᶜ hmul0).symm)
      have rdist : ∀ z : M, z = a * z + aᶜ * z := fun z ↦ by
        calc z = z * (a + aᶜ) := by rw [htop a, mul_one]
          _ = a * z + aᶜ * z := by rw [hdist, hcomm z a, hcomm z aᶜ]
      rw [rdist (s.realize v), eq1, eq0, ← rdist (t.realize v)]
  exact satisfiesEquation_iff.mpr fun v ↦
    step n le_rfl v fun i hi ↦ absurd hi (Nat.not_le_of_lt i.2)

/-- `baCloseds` is a proper subvariety of `ibslCloseds`. -/
theorem baCloseds_lt_ibslCloseds : baCloseds.{w} < ibslCloseds.{w} := by
  refine lt_of_le_of_ne (iUbandVarGen_mono_of_embedding (Two.embedOfOneNeZero WK.one_ne_zero))
    fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := WK) (B := Two) (n := 1)
    rightBoundedFinEquation.2.1 rightBoundedFinEquation.2.2
    (satisfiesEquation_rightBounded_iff.mpr ⟨Two.mul_zero⟩)
    (fun h ↦ absurd ((satisfiesEquation_rightBounded_iff.mp h).mul_zero .eps) (by decide))
    hEq.symm.le

/-- `slCloseds` is a proper subvariety of `ibslCloseds`. -/
theorem slCloseds_lt_ibslCloseds : slCloseds.{w} < ibslCloseds.{w} := by
  refine lt_of_le_of_ne (iUbandVarGen_mono_of_surjective WK.toC2Hom WK.toC2Hom_surjective)
    fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := WK) (B := C2) (n := 0) oneTerm zeroTerm
    (satisfiesEquation_iff.mpr fun _ ↦ rfl)
    (fun h ↦ WK.one_ne_zero (by simpa using satisfiesEquation_iff.mp h Fin.elim0)) hEq.symm.le

/-- `ibslCloseds` covers `baCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_baCloseds_ibslCloseds : CovBy (baCloseds.{w}) (ibslCloseds.{w}) := by
  refine ⟨baCloseds_lt_ibslCloseds, fun V hlt hle ↦ ?_⟩
  have hnot : ¬ (V.1 ⊆ (baCloseds.{w}).1) := hlt.not_ge
  obtain ⟨⟨M, str⟩, hMV, hMba⟩ := Set.not_subset.mp hnot
  have hMwk : Bundled.mk M str ∈ (ibslCloseds.{w} : Set _) := hle.le hMV
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (iUbandVarGen_le_iUbandCloseds WK hMwk)
  let _ : IUband M := inst
  have sat := (bundled_mem_iUbandVarGen_iff WK M).mp hMwk
  have hcomm : ∀ x y : M, x * y = y * x := satisfiesEquation_mulComm_iff.mp
    (sat mulCommFinEquation (satisfiesEquation_mulComm_iff.mpr mul_comm))
  have hdist : ∀ x y z : M, x * (y + z) = x * y + x * z :=
    (satisfiesEquation_leftDist_iff.mp (sat leftDistFinEquation
      (satisfiesEquation_leftDist_iff.mpr ⟨fun x y z ↦ by
        cases x <;> cases y <;> cases z <;> rfl⟩))).mul_add
  have hbot_z : ∀ x : M, botAt x = x * 0 := fun x ↦ by
    simpa only [realize_botAtTerm, realize_mulTerm, realize_zeroTerm, Term.realize_var,
      Matrix.cons_val_zero] using satisfiesEquation_iff.mp
        (sat ⟨1, botAtTerm (.var 0), mulTerm (.var 0) zeroTerm⟩
          (satisfiesEquation_iff.mpr fun v ↦ by
            cases h : v 0 <;> simp only [realize_botAtTerm, realize_mulTerm, realize_zeroTerm,
              Term.realize_var, h, botAt_def] <;> rfl)) ![x]
  have hnz_all : ¬ ∀ x : M, x * 0 = 0 := fun hz ↦ hMba <|
    mem_baCloseds_of_comm_dist_botAt_zero hcomm hdist fun x ↦ (hbot_z x).trans (hz x)
  push Not at hnz_all
  obtain ⟨a, ha⟩ := hnz_all
  have hz_add : ∀ x y : M, (x * 0) + (y * 0) = (x * y) * 0 := fun x y ↦ by
    simpa only [realize_addTerm, realize_mulTerm, realize_zeroTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using satisfiesEquation_iff.mp
        (sat ⟨2, addTerm (mulTerm (.var 0) zeroTerm) (mulTerm (.var 1) zeroTerm),
          mulTerm (mulTerm (.var 0) (.var 1)) zeroTerm⟩
          (satisfiesEquation_iff.mpr fun v ↦ by
            cases h0 : v 0 <;> cases h1 : v 1 <;>
              simp only [realize_addTerm, realize_mulTerm, realize_zeroTerm, Term.realize_var,
                h0, h1] <;> rfl)) ![x, y]
  have hz_compl : ∀ x : M, xᶜ * 0 = x * 0 := fun x ↦ by
    simpa only [realize_mulTerm, realize_complTerm, realize_zeroTerm, Term.realize_var,
      Matrix.cons_val_zero] using satisfiesEquation_iff.mp
        (sat ⟨1, mulTerm (complTerm (.var 0)) zeroTerm, mulTerm (.var 0) zeroTerm⟩
          (satisfiesEquation_iff.mpr fun v ↦ by
            cases h : v 0 <;> simp only [realize_mulTerm, realize_complTerm, realize_zeroTerm,
              Term.realize_var, h] <;> rfl)) ![x]
  classical
  let φ : M →[iUbandLang] C2 :=
    IMonoid.mkHom (fun x ↦ if x * 0 = 0 then 1 else C2.bot)
      (fun x y ↦ by
        have hm : (x * y) * 0 = 0 ↔ x * 0 = 0 ∧ y * 0 = 0 :=
          ⟨fun h ↦ eq_zero_and_eq_zero_of_add_eq_zero ((hz_add x y).trans h),
           fun ⟨hx, hy⟩ ↦ by rw [mul_assoc, hy, hx]⟩
        by_cases hx : x * 0 = 0 <;> by_cases hy : y * 0 = 0 <;> simp [hm, hx, hy])
      (by simp) (fun x ↦ by simp [hz_compl])
  have hsurj : Function.Surjective φ := fun c ↦ by
    cases c
    · exact ⟨a, by simp [φ, ha]⟩
    · exact ⟨1, by simp [φ]; rfl⟩
  have hsl_le : slCloseds.{w} ≤ V := iUbandVarGen_le_of_surjective_mem hMV φ hsurj
  exact hle.not_ge (ibslCloseds_eq_slCloseds_sup_baCloseds ▸ sup_le hsl_le hlt.le)

/-- `ibslCloseds` covers `slCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_slCloseds_ibslCloseds : CovBy (slCloseds.{w}) (ibslCloseds.{w}) := by
  refine ⟨slCloseds_lt_ibslCloseds, fun V hlt hle ↦ ?_⟩
  have hnot : ¬ (V.1 ⊆ (slCloseds.{w}).1) := hlt.not_ge
  obtain ⟨⟨M, str⟩, hMV, hMsl⟩ := Set.not_subset.mp hnot
  have hMwk : Bundled.mk M str ∈ (ibslCloseds.{w} : Set _) := hle.le hMV
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (iUbandVarGen_le_iUbandCloseds WK hMwk)
  let _ : IUband M := inst
  by_cases h10 : (1 : M) = 0
  · have sat := (bundled_mem_iUbandVarGen_iff WK M).mp hMwk
    have hcomm : ∀ x y : M, x * y = y * x := satisfiesEquation_mulComm_iff.mp
      (sat mulCommFinEquation (satisfiesEquation_mulComm_iff.mpr mul_comm))
    have hc_z : ∀ x : M, (x * 0)ᶜ = x + 1 := fun x ↦ by
      simpa only [realize_complTerm, realize_mulTerm, realize_zeroTerm, realize_addTerm,
        realize_oneTerm, Term.realize_var, Matrix.cons_val_zero] using satisfiesEquation_iff.mp
          (sat ⟨1, complTerm (mulTerm (.var 0) zeroTerm), addTerm (.var 0) oneTerm⟩
            (satisfiesEquation_iff.mpr fun v ↦ by
              cases h : v 0 <;> simp only [realize_complTerm, realize_mulTerm, realize_zeroTerm,
                realize_addTerm, realize_oneTerm, Term.realize_var, h] <;> rfl)) ![x]
    have hc : ∀ x : M, x = xᶜ := fun x ↦ by
      calc x = x + 0 := (IMonoid.add_zero x).symm
        _ = x + 1 := by rw [← h10]
        _ = (x * 0)ᶜ := (hc_z x).symm
        _ = (x * 1)ᶜ := by rw [← h10]
        _ = xᶜ := by rw [mul_one]
    refine hMsl ?_
    change Bundled.of (c := iUbandLang.Structure) M ∈ (slCloseds.{w} : Set _)
    rw [slCloseds_eq_models_slFinEquations, mem_modelsFinEquations_iff, slFinEquations_def]
    rintro e (rfl | he)
    · exact (@satisfiesEquation_mulComm_iff M _ _ _).mpr hcomm
    · exact (mem_modelsFinEquations_iff.mp (mem_uBandCloseds_of_forall_compl_eq M hc)) e he
  · have hba_le : baCloseds.{w} ≤ V :=
      iUbandVarGen_le_of_embedding_mem hMV (Two.embedOfOneNeZero h10)
    exact hle.not_ge (ibslCloseds_eq_slCloseds_sup_baCloseds ▸ sup_le hlt.le hba_le)

/-! ### Section 2: Kleene Algebras (`KA = V(SK)`) Cover `BA` -/

/-- `baCloseds` is a proper subvariety of `kaCloseds`. -/
theorem baCloseds_lt_kaCloseds : baCloseds.{w} < kaCloseds.{w} := by
  refine lt_of_le_of_ne (iUbandVarGen_mono_of_embedding (Two.embedOfOneNeZero SK.one_ne_zero))
    fun hEq ↦ ?_
  exact not_iUbandVarGen_le_of_not_satisfies (A := SK) (B := Two) (n := 1)
    (botAtTerm (.var 0)) zeroTerm
    (satisfiesEquation_iff.mpr fun v ↦ by
      cases h : v 0 <;> simp only [realize_botAtTerm, realize_zeroTerm, Term.realize_var, h,
        botAt_def] <;> rfl)
    (fun h ↦ absurd (satisfiesEquation_iff.mp h ![SK.eps]) (by decide)) hEq.symm.le

/-- `kaCloseds` covers `baCloseds` in `(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
theorem covBy_baCloseds_kaCloseds : CovBy (baCloseds.{w}) (kaCloseds.{w}) := by
  refine ⟨baCloseds_lt_kaCloseds, fun V hlt hle ↦ ?_⟩
  have hnot : ¬ (V.1 ⊆ (baCloseds.{w}).1) := hlt.not_ge
  obtain ⟨⟨M, str⟩, hMV, hMba⟩ := Set.not_subset.mp hnot
  have hMsk : Bundled.mk M str ∈ (kaCloseds.{w} : Set _) := hle.le hMV
  obtain ⟨inst, rfl⟩ := mem_iUbandVariety_mk (iUbandVarGen_le_iUbandCloseds SK hMsk)
  let _ : IUband M := inst
  have sat := (bundled_mem_iUbandVarGen_iff SK M).mp hMsk
  have hcomm : ∀ x y : M, x * y = y * x := satisfiesEquation_mulComm_iff.mp
    (sat mulCommFinEquation (satisfiesEquation_mulComm_iff.mpr mul_comm))
  have hdist : ∀ x y z : M, x * (y + z) = x * y + x * z :=
    (satisfiesEquation_leftDist_iff.mp (sat leftDistFinEquation
      (satisfiesEquation_leftDist_iff.mpr ⟨fun x y z ↦ by
        cases x <;> cases y <;> cases z <;> rfl⟩))).mul_add
  have hz_mul : ∀ x : M, (0 : M) * x = 0 :=
    (satisfiesEquation_leftBounded_iff.mp (sat leftBoundedFinEquation
      (satisfiesEquation_leftBounded_iff.mpr ⟨SK.zero_mul⟩))).zero_mul
  have hmz : ∀ x : M, x * 0 = 0 := fun x ↦ by rw [hcomm, hz_mul]
  have hkleene : ∀ x y : M, botAt x * topAt y = botAt x := fun x y ↦ by
    simpa only [realize_mulTerm, realize_botAtTerm, realize_topAtTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using satisfiesEquation_iff.mp
        (sat ⟨2, mulTerm (botAtTerm (.var 0)) (topAtTerm (.var 1)), botAtTerm (.var 0)⟩
          (satisfiesEquation_iff.mpr fun v ↦ by
            cases h0 : v 0 <;> cases h1 : v 1 <;>
              simp only [realize_mulTerm, realize_botAtTerm, realize_topAtTerm, Term.realize_var,
                h0, h1, botAt_def, topAt_def] <;> rfl)) ![x, y]
  have hnbot : ¬ ∀ x : M, botAt x = 0 := fun hb ↦ hMba <|
    mem_baCloseds_of_comm_dist_botAt_zero hcomm hdist hb
  push Not at hnbot
  obtain ⟨a, ha⟩ := hnbot
  let e₀ : M := botAt a
  let e₁ : M := topAt a
  have hadd_comm : ∀ x y : M, x + y = y + x := fun x y ↦ by
    rw [IMonoid.add_eq_compl_mul_compl, hcomm xᶜ yᶜ, ← IMonoid.add_eq_compl_mul_compl]
  have he0c : e₀ᶜ = e₁ := by
    change (botAt a)ᶜ = topAt a
    rw [compl_botAt, topAt_def, IMonoid.compl_compl, hadd_comm, ← topAt_def]
  have he1c : e₁ᶜ = e₀ := by rw [← he0c, IMonoid.compl_compl]
  have he01 : e₀ * e₁ = e₀ := hkleene a a
  have he10 : e₁ * e₀ = e₀ := by rw [hcomm, he01]
  have h10 : (1 : M) ≠ 0 := fun h ↦ ha (by rw [← mul_one (botAt a), h, hmz])
  have he0_ne0 : e₀ ≠ 0 := ha
  have he1_ne1 : e₁ ≠ 1 := fun h ↦ ha (by change e₀ = 0; rw [← he1c, h, IMonoid.compl_one])
  have he0_ne1 : e₀ ≠ 1 := fun h ↦ ha <| by
    have h0 : e₁ = 0 := by rw [← he0c, h, IMonoid.compl_one]
    change e₀ = 0; rw [← he01, h, h0, one_mul]
  have he1_ne0 : e₁ ≠ 0 := fun h ↦ he0_ne1 (by rw [← he1c, h, IMonoid.compl_zero])
  have hadd_e01 : e₀ + e₁ = e₁ := by
    rw [IMonoid.add_eq_compl_mul_compl, he0c, he1c, he10, he0c]
  have hadd_e10 : e₁ + e₀ = e₁ := by rw [hadd_comm, hadd_e01]
  have hadd_1 : ∀ y : M, 1 + y = 1 := fun y ↦
    IMonoid.compl_injective <| by rw [IMonoid.compl_add, IMonoid.compl_one, hz_mul]
  have hadd_r1 : ∀ y : M, y + 1 = 1 := fun y ↦ by rw [hadd_comm, hadd_1]
  have hmem_compl : ∀ u : M, (u = 0 ∨ u = 1 ∨ u = e₀ ∨ u = e₁) →
      uᶜ = 0 ∨ uᶜ = 1 ∨ uᶜ = e₀ ∨ uᶜ = e₁ := by
    rintro u (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl IMonoid.compl_zero)
    · exact Or.inl IMonoid.compl_one
    · exact Or.inr (Or.inr (Or.inr he0c))
    · exact Or.inr (Or.inr (Or.inl he1c))
  have hmem_mul : ∀ u v : M, (u = 0 ∨ u = 1 ∨ u = e₀ ∨ u = e₁) →
      (v = 0 ∨ v = 1 ∨ v = e₀ ∨ v = e₁) →
      u * v = 0 ∨ u * v = 1 ∨ u * v = e₀ ∨ u * v = e₁ := by
    rintro u v (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp [hz_mul, hmz, one_mul, mul_one, IsBand.mul_self, he01, he10]
  have hmem_add : ∀ u v : M, (u = 0 ∨ u = 1 ∨ u = e₀ ∨ u = e₁) →
      (v = 0 ∨ v = 1 ∨ v = e₀ ∨ v = e₁) →
      u + v = 0 ∨ u + v = 1 ∨ u + v = e₀ ∨ u + v = e₁ := by
    intro u v hu hv
    rw [IMonoid.add_eq_compl_mul_compl]
    exact hmem_compl _ (hmem_mul _ _ (hmem_compl _ hu) (hmem_compl _ hv))
  let S : iUbandLang.Substructure M :=
    { carrier := {x : M | x = 0 ∨ x = 1 ∨ x = e₀ ∨ x = e₁}
      fun_mem := fun {_} f x hx ↦ by
        cases f
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact hmem_compl _ (hx 0)
        · exact hmem_add _ _ (hx 0) (hx 1)
        · exact hmem_mul _ _ (hx 0) (hx 1) }
  obtain ⟨_, hS, _⟩ := eq_classHSP_iff.mp (V.2 : iUbandLang.classHSP (V : Set _) = _).symm
  have hSV : Bundled.of (c := iUbandLang.Structure) S ∈ (V : Set _) :=
    hS ⟨Bundled.of (c := iUbandLang.Structure) M, hMV, ⟨S.subtype⟩⟩
  classical
  let toSK : M → SK := fun u ↦ if u = 0 then 0 else if u = 1 then 1 else .eps
  have htoSK_0 : toSK 0 = 0 := by simp [toSK]
  have htoSK_1 : toSK 1 = 1 := by simp [toSK, h10]
  have htoSK_e0 : toSK e₀ = .eps := by simp [toSK, he0_ne0, he0_ne1]
  have htoSK_e1 : toSK e₁ = .eps := by simp [toSK, he1_ne0, he1_ne1]
  let φ : S →[iUbandLang] SK :=
    { toFun := fun s ↦ toSK s.1
      map_fun' := fun {_} f x ↦ by
        cases f
        · exact htoSK_0
        · exact htoSK_1
        · have hu := (x 0).2
          change toSK ((x 0).1)ᶜ = (toSK (x 0).1)ᶜ
          generalize (x 0).1 = u at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl
          · rw [IMonoid.compl_zero, htoSK_1, htoSK_0]; rfl
          · rw [IMonoid.compl_one, htoSK_0, htoSK_1]; rfl
          · rw [he0c, htoSK_e1, htoSK_e0]; rfl
          · rw [he1c, htoSK_e0, htoSK_e1]; rfl
        · have hu := (x 0).2; have hv := (x 1).2
          change toSK ((x 0).1 + (x 1).1) = toSK (x 0).1 + toSK (x 1).1
          generalize (x 0).1 = u at hu ⊢; generalize (x 1).1 = v at hv ⊢
          rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
            simp [IMonoid.zero_add, IMonoid.add_zero, hadd_1, hadd_r1,
              hadd_e01, hadd_e10, htoSK_0, htoSK_1, htoSK_e0, htoSK_e1]
        · have hu := (x 0).2; have hv := (x 1).2
          change toSK ((x 0).1 * (x 1).1) = toSK (x 0).1 * toSK (x 1).1
          generalize (x 0).1 = u at hu ⊢; generalize (x 1).1 = v at hv ⊢
          rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
            simp [hz_mul, hmz, one_mul, mul_one, IsBand.mul_self, he01, he10,
              htoSK_0, htoSK_1, htoSK_e0, htoSK_e1]
      map_rel' := fun r ↦ Empty.elim r }
  have hsurj : Function.Surjective φ := fun
    | .zero => ⟨⟨0, Or.inl rfl⟩, htoSK_0⟩
    | .one => ⟨⟨1, Or.inr (Or.inl rfl)⟩, htoSK_1⟩
    | .eps => ⟨⟨e₀, Or.inr (Or.inr (Or.inl rfl))⟩, htoSK_e0⟩
  exact hle.not_ge (iUbandVarGen_le_of_surjective_mem hSV φ hsurj)

end Papers.arxiv_2503_10816
