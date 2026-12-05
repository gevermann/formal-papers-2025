module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.Basic
public import Papers.lipics_mfcs_2025_17.QuantumBase
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import CslibFrontier.Probability.Minimax
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sensitivity Theorem and Query Complexity Relationships Under Uncertainty

This module formalizes Section 3 and the sensitivity/learning theorems of `lipics-mfcs-2025-17`:
- Table 1 (Kleene K3 truth tables) and Theorem 1 (Huang's Boolean sensitivity theorem, upstream).
- Theorem 19 (`max k₁ k₂ ≤ s_u(f) ≤ bs_u(f) ≤ cc_u(f) ≤ k₁ + k₂ - 1`).
- Observations 21–22, Lemma 23, Algorithm 1, and Theorem 24
  (`D_u(f) ≤ max(bs_{u,0}(f), bs_{u,1}(f)) * cc_u(f) ≤ bs_u(f) * cc_u(f)`).
- Lemma 25 (Yao's minimax principle for ternary decision trees), Theorem 26 (Ambainis adversary
  method for qutrit value queries), Lemma 27 (`bs_u(f) ≤ 3 R_u(f)` and
  `Ω(√bs_u(f)) ≤ Q_u(f)`), and Theorems 7 & 28 (`D_u(f) = O(R_u(f)²)` and `D_u(f) = O(Q_u(f)⁴)`).
- Theorem 11 (uniqueness from any Hamming ball of radius `4 s`, proved at the sharper radius `2 s`).
- Repaired Theorem 3 (linear equivalence of `s_u, bs_u, cc_u, max(k₁, k₂)` and quadratic
  `s_u ≤ D_u ≤ 4 s_u²`) together with an explicit `Tribes_{k,k}` refutation showing `D_u` is not
  linearly bounded by `s_u` or `cc_u`.
-/

open scoped ENNReal NNReal

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Table 1 (Kleene K3) and Theorem 1 (Huang's Sensitivity Theorem) -/

/-- **Table 1 (Kleene's strong three-valued logic K3)**: `hfExt` on binary conjunction,
disjunction, and unary negation coincides with `Cslib.Logic.Kleene.Value`'s meet `⊓`, join `⊔`,
and complement `ᶜ`. -/
theorem table1_k3_ops (a b : Value) :
    hfExt (fun x : Unit → Bool => !x ()) (fun _ : Unit => a) = aᶜ ∧
      hfExt (fun x : Fin 2 → Bool => x 0 && x 1) (Fin.cons a (Fin.cons b Fin.elim0)) = a ⊓ b ∧
      hfExt (fun x : Fin 2 → Bool => x 0 || x 1) (Fin.cons a (Fin.cons b Fin.elim0)) = a ⊔ b := by
  refine ⟨?_, ?_, ?_⟩
  · -- unary negation on `Unit`
    cases a with
    | false =>
      rw [Value.compl_false, hfExt_eq_true_iff]
      intro y hy
      have := hy () false rfl
      simp [this]
    | true =>
      rw [Value.compl_true, hfExt_eq_false_iff]
      intro y hy
      have := hy () true rfl
      simp [this]
    | unknown =>
      rw [Value.compl_unknown, hfExt_eq_unknown_iff]
      exact ⟨⟨fun _ => true, fun _ e h => (by cases e <;> cases h), rfl⟩,
        ⟨fun _ => false, fun _ e h => (by cases e <;> cases h), rfl⟩⟩
  · -- binary conjunction
    have hcons : ∀ (c d : Bool),
        (Fin.cons c (Fin.cons d Fin.elim0) : Fin 2 → Bool) ∈
          resolutions (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → Value) ↔
          (∀ e, a = Value.ofBool e → c = e) ∧ (∀ e, b = Value.ofBool e → d = e) := by
      intro c d
      rw [mem_resolutions_iff, Fin.forall_fin_two]
      rfl
    cases a <;> cases b
    · rw [Value.true_inf, hfExt_eq_true_iff]
      intro y hy
      have h0 := hy 0 true rfl
      have h1 := hy 1 true rfl
      simp [h0, h1]
    · rw [Value.inf_false, hfExt_eq_false_iff]
      intro y hy
      have h1 := hy 1 false rfl
      simp [h1]
    · rw [Value.true_inf, hfExt_eq_unknown_iff]
      refine ⟨⟨Fin.cons true (Fin.cons false Fin.elim0), (hcons true false).mpr ?_, rfl⟩,
        ⟨Fin.cons true (Fin.cons true Fin.elim0), (hcons true true).mpr ?_, rfl⟩⟩
      · exact ⟨fun e he => (by cases e <;> cases he; rfl), fun e he => (by cases e <;> cases he)⟩
      · exact ⟨fun e he => (by cases e <;> cases he; rfl), fun e he => (by cases e <;> cases he)⟩
    · rw [Value.false_inf, hfExt_eq_false_iff]
      intro y hy
      have h0 := hy 0 false rfl
      simp [h0]
    · rw [Value.false_inf, hfExt_eq_false_iff]
      intro y hy
      have h0 := hy 0 false rfl
      simp [h0]
    · rw [Value.false_inf, hfExt_eq_false_iff]
      intro y hy
      have h0 := hy 0 false rfl
      simp [h0]
    · rw [Value.inf_true, hfExt_eq_unknown_iff]
      refine ⟨⟨Fin.cons false (Fin.cons true Fin.elim0), (hcons false true).mpr ?_, rfl⟩,
        ⟨Fin.cons true (Fin.cons true Fin.elim0), (hcons true true).mpr ?_, rfl⟩⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he; rfl)⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he; rfl)⟩
    · rw [Value.inf_false, hfExt_eq_false_iff]
      intro y hy
      have h1 := hy 1 false rfl
      simp [h1]
    · rw [inf_idem, hfExt_eq_unknown_iff]
      refine ⟨⟨Fin.cons false (Fin.cons false Fin.elim0), (hcons false false).mpr ?_, rfl⟩,
        ⟨Fin.cons true (Fin.cons true Fin.elim0), (hcons true true).mpr ?_, rfl⟩⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he)⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he)⟩
  · -- binary disjunction
    have hcons : ∀ (c d : Bool),
        (Fin.cons c (Fin.cons d Fin.elim0) : Fin 2 → Bool) ∈
          resolutions (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → Value) ↔
          (∀ e, a = Value.ofBool e → c = e) ∧ (∀ e, b = Value.ofBool e → d = e) := by
      intro c d
      rw [mem_resolutions_iff, Fin.forall_fin_two]
      rfl
    cases a <;> cases b
    · rw [Value.true_sup, hfExt_eq_true_iff]
      intro y hy
      have h0 := hy 0 true rfl
      simp [h0]
    · rw [Value.true_sup, hfExt_eq_true_iff]
      intro y hy
      have h0 := hy 0 true rfl
      simp [h0]
    · rw [Value.true_sup, hfExt_eq_true_iff]
      intro y hy
      have h0 := hy 0 true rfl
      simp [h0]
    · rw [Value.sup_true, hfExt_eq_true_iff]
      intro y hy
      have h1 := hy 1 true rfl
      simp [h1]
    · rw [Value.false_sup, hfExt_eq_false_iff]
      intro y hy
      have h0 := hy 0 false rfl
      have h1 := hy 1 false rfl
      simp [h0, h1]
    · rw [Value.false_sup, hfExt_eq_unknown_iff]
      refine ⟨⟨Fin.cons false (Fin.cons false Fin.elim0), (hcons false false).mpr ?_, rfl⟩,
        ⟨Fin.cons false (Fin.cons true Fin.elim0), (hcons false true).mpr ?_, rfl⟩⟩
      · exact ⟨fun e he => (by cases e <;> cases he; rfl), fun e he => (by cases e <;> cases he)⟩
      · exact ⟨fun e he => (by cases e <;> cases he; rfl), fun e he => (by cases e <;> cases he)⟩
    · rw [Value.sup_true, hfExt_eq_true_iff]
      intro y hy
      have h1 := hy 1 true rfl
      simp [h1]
    · rw [Value.sup_false, hfExt_eq_unknown_iff]
      refine ⟨⟨Fin.cons false (Fin.cons false Fin.elim0), (hcons false false).mpr ?_, rfl⟩,
        ⟨Fin.cons true (Fin.cons false Fin.elim0), (hcons true false).mpr ?_, rfl⟩⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he; rfl)⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he; rfl)⟩
    · rw [sup_idem, hfExt_eq_unknown_iff]
      refine ⟨⟨Fin.cons false (Fin.cons false Fin.elim0), (hcons false false).mpr ?_, rfl⟩,
        ⟨Fin.cons true (Fin.cons true Fin.elim0), (hcons true true).mpr ?_, rfl⟩⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he)⟩
      · exact ⟨fun e he => (by cases e <;> cases he), fun e he => (by cases e <;> cases he)⟩

/-- **Theorem 1 (Sensitivity Theorem for Boolean functions, Huang 2019)**:
`bs(f) ≤ 2 · s(f)⁴`, directly referencing `CslibFrontier`. -/
theorem theorem_1_boolean_sensitivity {n : ℕ} (f : BooleanFunction n) :
    QueryComplexity.blockSensitivity f ≤ 2 * BitString.sensitivity f ^ 4 :=
  QueryComplexity.blockSensitivity_le_two_mul_sensitivity_pow_four f

/-! ### Theorem 19: Linear Equivalence of `k₁, k₂, s_u, bs_u, cc_u` -/

/-- Pointwise `s_u(f, x) ≤ bs_u(f, x)`. -/
theorem sensitivityAtU_le_blockSensitivityAtU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) :
    sensitivityAtU f x ≤ blockSensitivityAtU f x := by
  let F : Finset (Finset ι) := (sensitiveCoordsU f x).image fun i => {i}
  have hF : IsSensitiveFamilyU f x F := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      exact isSensitiveBlockU_singleton.mpr (mem_sensitiveCoordsU.mp hi)
    · intro P hP Q hQ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun h => hne (by rw [h])
  have hcard : F.card = sensitivityAtU f x := by
    rw [sensitivityAtU_eq_card]
    exact Finset.card_image_of_injective _ Finset.singleton_injective
  exact hcard ▸ card_le_blockSensitivityAtU hF

/-- `s_u(f) ≤ bs_u(f)`. -/
theorem sensitivityU_le_blockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : sensitivityU f ≤ blockSensitivityU f :=
  sensitivityU_le_of_forall fun x =>
    (sensitivityAtU_le_blockSensitivityAtU f x).trans (blockSensitivityAtU_le_blockSensitivityU f x)

/-- Pointwise `bs_u(f, x) ≤ cc_u(f, x)`. -/
theorem blockSensitivityAtU_le_certificateComplexityAtU {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) :
    blockSensitivityAtU f x ≤ certificateComplexityAtU f x := by
  classical
  obtain ⟨F, hF, hFcard⟩ := exists_sensitiveFamilyU_eq f x
  obtain ⟨S, hS, hScard⟩ := exists_isCertificateU_card_eq f x
  rw [← hFcard, ← hScard]
  have hnonempty : ∀ B ∈ F, (B ∩ S).Nonempty := fun B hB =>
    isSensitiveBlockU_inter_nonempty (hF.1 B hB) hS
  choose g hg using fun B (hB : B ∈ F) => hnonempty B hB
  let φ : {B // B ∈ F} → S := fun B => ⟨g B.1 B.2, (Finset.mem_inter.mp (hg B.1 B.2)).2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
    by_contra hne
    have hne' : B₁ ≠ B₂ := fun h => hne (Subtype.ext h)
    have hval : g B₁ hB₁ = g B₂ hB₂ := congrArg Subtype.val heq
    have h1 := (Finset.mem_inter.mp (hg B₁ hB₁)).1
    have h2 := (Finset.mem_inter.mp (hg B₂ hB₂)).1
    exact Finset.disjoint_left.mp (hF.2 hB₁ hB₂ hne') h1 (hval ▸ h2)
  have hle := Fintype.card_le_of_injective φ hinj
  simpa using hle

/-- `bs_u(f) ≤ cc_u(f)`. -/
theorem blockSensitivityU_le_certificateComplexityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : blockSensitivityU f ≤ certificateComplexityU f :=
  blockSensitivityU_le_of_forall fun x =>
    (blockSensitivityAtU_le_certificateComplexityAtU f x).trans
      (certificateComplexityAtU_le_certificateComplexityU f x)

/-- Every prime implicant of `f` has size at most `s_u(f)`. -/
theorem card_supportBool_le_sensitivityU_of_isPrimeImplicant {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → Bool} {p : PartialAssign ι}
    (hp : IsPrimeImplicant f p) : (supportBool p).card ≤ sensitivityU f := by
  refine card_le_sensitivityU (x := ofPartialAssign p) fun i hi => ?_
  refine ⟨.unknown, ?_⟩
  have htrue : hfExt f (ofPartialAssign p) = .true :=
    (hfExt_ofPartialAssign_eq_ofBool_iff f p true).mpr hp.1
  intro heq
  rw [htrue] at heq
  let q : PartialAssign ι := Function.update p i none
  have hqeq : ofPartialAssign q = Function.update (ofPartialAssign p) i .unknown := by
    funext j
    rw [ofPartialAssign_apply]
    by_cases hji : j = i
    · subst hji; simp [q]
    · simp [q, hji, ofPartialAssign_apply]
  have hqimp : IsImplicant f q := by
    rw [isImplicant_iff_hfExt, hqeq]
    exact heq
  have hqp : SubAssign q p := fun j b hj => by
    by_cases hji : j = i
    · subst hji; simp [q] at hj
    · simpa [q, hji] using hj
  have hqp_eq : q = p := hp.2 q hqp hqimp
  have hsome := mem_supportBool.mp hi
  have hnone : p i = none := by rw [← hqp_eq]; simp [q]
  simp [hnone] at hsome

/-- Every prime implicate of `f` has size at most `s_u(f)`. -/
theorem card_supportBool_le_sensitivityU_of_isPrimeImplicate {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → Bool} {p : PartialAssign ι}
    (hp : IsPrimeImplicate f p) : (supportBool p).card ≤ sensitivityU f := by
  refine card_le_sensitivityU (x := ofPartialAssign p) fun i hi => ?_
  refine ⟨.unknown, ?_⟩
  have hfalse : hfExt f (ofPartialAssign p) = .false :=
    (hfExt_ofPartialAssign_eq_ofBool_iff f p false).mpr hp.1
  intro heq
  rw [hfalse] at heq
  let q : PartialAssign ι := Function.update p i none
  have hqeq : ofPartialAssign q = Function.update (ofPartialAssign p) i .unknown := by
    funext j
    rw [ofPartialAssign_apply]
    by_cases hji : j = i
    · subst hji; simp [q]
    · simp [q, hji, ofPartialAssign_apply]
  have hqimp : IsImplicate f q := by
    rw [isImplicate_iff_hfExt, hqeq]
    exact heq
  have hqp : SubAssign q p := fun j b hj => by
    by_cases hji : j = i
    · subst hji; simp [q] at hj
    · simpa [q, hji] using hj
  have hqp_eq : q = p := hp.2 q hqp hqimp
  have hsome := mem_supportBool.mp hi
  have hnone : p i = none := by rw [← hqp_eq]; simp [q]
  simp [hnone] at hsome

/-- `max(k₁, k₂) ≤ s_u(f)`. -/
theorem max_prime_le_sensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    max (maxPrimeImplicantSize f) (maxPrimeImplicateSize f) ≤ sensitivityU f :=
  max_le
    (maxPrimeImplicantSize_le_of_forall fun _ hp =>
      card_supportBool_le_sensitivityU_of_isPrimeImplicant hp)
    (maxPrimeImplicateSize_le_of_forall fun _ hp =>
      card_supportBool_le_sensitivityU_of_isPrimeImplicate hp)

/-- `cc_u(f) ≤ k₁ + k₂ - 1` (using `ℕ` truncated subtraction, valid even for constant functions). -/
theorem certificateComplexityU_le_prime_sum_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    certificateComplexityU f ≤ maxPrimeImplicantSize f + maxPrimeImplicateSize f - 1 := by
  refine certificateComplexityU_le_of_forall fun x => ?_
  let p_x : PartialAssign ι := fun i => Value.toOption (x i)
  have hres : resolutions x = {y | AgreesBool p_x y} := by
    have hpx : ofPartialAssign p_x = x := by
      funext i; exact Value.toOption.symm_apply_apply (x i)
    rw [← hpx, resolutions_ofPartialAssign]
  cases hfx : hfExt f x with
  | true =>
    have himp : IsImplicant f p_x := by
      intro y hy
      exact hfExt_eq_true_iff.mp hfx y (hres.symm ▸ hy)
    obtain ⟨q, hqp, hqprime⟩ := exists_primeImplicant_sub himp
    have hcert : IsCertificateU f x (supportBool q) := by
      intro y hy
      rw [hfx, hfExt_eq_true_iff]
      intro z hz
      refine hqprime.1 z fun i b hqi => ?_
      have hi : i ∈ supportBool q := mem_supportBool.mpr (by simp [hqi])
      have hpi : p_x i = some b := hqp i b hqi
      have hxi : x i = Value.ofBool b := by
        rw [← Value.toOption.symm_apply_apply (x i)]
        change Value.toOption.symm (p_x i) = Value.ofBool b
        rw [hpi]
        cases b <;> rfl
      exact hz i b ((hy i hi).trans hxi)
    have hqle : (supportBool q).card ≤ maxPrimeImplicantSize f :=
      card_le_maxPrimeImplicantSize hqprime
    have hcle := (certificateComplexityAtU_le hcert).trans hqle
    by_cases hconst : ∀ z, f z = true
    · have h0 : IsCertificateU f x ∅ := fun y _ => by
        rw [hfx, hfExt_eq_true_iff]; intro z _; exact hconst z
      have := certificateComplexityAtU_le h0
      simp at this
      omega
    · push Not at hconst
      obtain ⟨z₀, hz₀⟩ := hconst
      have hz0f : f z₀ = false := by cases h : f z₀ <;> simp_all
      have himpl : IsImplicate f (fun i => some (z₀ i)) := fun w hw => by
        have : w = z₀ := funext fun i => hw i (z₀ i) rfl
        rw [this, hz0f]
      obtain ⟨r, _, hrprime⟩ := exists_primeImplicate_sub himpl
      have hinter := implicant_inter_implicate_nonempty hqprime.1 hrprime.1
      have hrpos : 1 ≤ (supportBool r).card :=
        Finset.card_pos.mpr (hinter.mono Finset.inter_subset_right)
      have hrle := card_le_maxPrimeImplicateSize hrprime
      omega
  | false =>
    have himp : IsImplicate f p_x := by
      intro y hy
      exact hfExt_eq_false_iff.mp hfx y (hres.symm ▸ hy)
    obtain ⟨q, hqp, hqprime⟩ := exists_primeImplicate_sub himp
    have hcert : IsCertificateU f x (supportBool q) := by
      intro y hy
      rw [hfx, hfExt_eq_false_iff]
      intro z hz
      refine hqprime.1 z fun i b hqi => ?_
      have hi : i ∈ supportBool q := mem_supportBool.mpr (by simp [hqi])
      have hpi : p_x i = some b := hqp i b hqi
      have hxi : x i = Value.ofBool b := by
        rw [← Value.toOption.symm_apply_apply (x i)]
        change Value.toOption.symm (p_x i) = Value.ofBool b
        rw [hpi]
        cases b <;> rfl
      exact hz i b ((hy i hi).trans hxi)
    have hqle : (supportBool q).card ≤ maxPrimeImplicateSize f :=
      card_le_maxPrimeImplicateSize hqprime
    have hcle := (certificateComplexityAtU_le hcert).trans hqle
    by_cases hconst : ∀ z, f z = false
    · have h0 : IsCertificateU f x ∅ := fun y _ => by
        rw [hfx, hfExt_eq_false_iff]; intro z _; exact hconst z
      have := certificateComplexityAtU_le h0
      simp at this
      omega
    · push Not at hconst
      obtain ⟨z₁, hz₁⟩ := hconst
      have hz1t : f z₁ = true := by cases h : f z₁ <;> simp_all
      have himpl : IsImplicant f (fun i => some (z₁ i)) := fun w hw => by
        have : w = z₁ := funext fun i => hw i (z₁ i) rfl
        rw [this, hz1t]
      obtain ⟨r, _, hrprime⟩ := exists_primeImplicant_sub himpl
      have hinter := implicant_inter_implicate_nonempty hrprime.1 hqprime.1
      have hrpos : 1 ≤ (supportBool r).card :=
        Finset.card_pos.mpr (hinter.mono Finset.inter_subset_left)
      have hrle := card_le_maxPrimeImplicantSize hrprime
      omega
  | unknown =>
    obtain ⟨⟨x₀, hx₀, hf0⟩, ⟨x₁, hx₁, hf1⟩⟩ := hfExt_eq_unknown_iff.mp hfx
    have himp1 : IsImplicant f (fun i => some (x₁ i)) := fun w hw => by
      have : w = x₁ := funext fun i => hw i (x₁ i) rfl
      rw [this, hf1]
    have himp0 : IsImplicate f (fun i => some (x₀ i)) := fun w hw => by
      have : w = x₀ := funext fun i => hw i (x₀ i) rfl
      rw [this, hf0]
    obtain ⟨q₁, hq1sub, hq1prime⟩ := exists_primeImplicant_sub himp1
    obtain ⟨q₀, hq0sub, hq0prime⟩ := exists_primeImplicate_sub himp0
    have hcert : IsCertificateU f x (supportBool q₁ ∪ supportBool q₀) := by
      intro y hy
      rw [hfx, hfExt_eq_unknown_iff]
      let z₁ : ι → Bool := fun i =>
        match y i with
        | .false => false
        | .true => true
        | .unknown => x₁ i
      let z₀ : ι → Bool := fun i =>
        match y i with
        | .false => false
        | .true => true
        | .unknown => x₀ i
      have hz1res : z₁ ∈ resolutions y := fun i b hib => by cases b <;> simp [z₁, hib]
      have hz0res : z₀ ∈ resolutions y := fun i b hib => by cases b <;> simp [z₀, hib]
      have hz1ag : AgreesBool q₁ z₁ := fun i b hqi => by
        have hxi1 : x₁ i = b := by
          have := hq1sub i b hqi
          exact Option.some.inj this
        have hi : i ∈ supportBool q₁ ∪ supportBool q₀ :=
          Finset.mem_union_left _ (mem_supportBool.mpr (by simp [hqi]))
        have hyx : y i = x i := hy i hi
        cases hxi : x i with
        | unknown => simp [z₁, hyx, hxi, hxi1]
        | false =>
          have h0 : x₁ i = false := hx₁ i false hxi
          simp [z₁, hyx, hxi, h0.symm.trans hxi1]
        | true =>
          have h1 : x₁ i = true := hx₁ i true hxi
          simp [z₁, hyx, hxi, h1.symm.trans hxi1]
      have hz0ag : AgreesBool q₀ z₀ := fun i b hqi => by
        have hxi0 : x₀ i = b := by
          have := hq0sub i b hqi
          exact Option.some.inj this
        have hi : i ∈ supportBool q₁ ∪ supportBool q₀ :=
          Finset.mem_union_right _ (mem_supportBool.mpr (by simp [hqi]))
        have hyx : y i = x i := hy i hi
        cases hxi : x i with
        | unknown => simp [z₀, hyx, hxi, hxi0]
        | false =>
          have h0 : x₀ i = false := hx₀ i false hxi
          simp [z₀, hyx, hxi, h0.symm.trans hxi0]
        | true =>
          have h1 : x₀ i = true := hx₀ i true hxi
          simp [z₀, hyx, hxi, h1.symm.trans hxi0]
      exact ⟨⟨z₀, hz0res, hq0prime.1 z₀ hz0ag⟩, ⟨z₁, hz1res, hq1prime.1 z₁ hz1ag⟩⟩
    have hinter := implicant_inter_implicate_nonempty hq1prime.1 hq0prime.1
    have hcard_inter : 1 ≤ (supportBool q₁ ∩ supportBool q₀).card := Finset.card_pos.mpr hinter
    have hcard_union := Finset.card_union_add_card_inter (supportBool q₁) (supportBool q₀)
    have hle1 := card_le_maxPrimeImplicantSize hq1prime
    have hle0 := card_le_maxPrimeImplicateSize hq0prime
    have hcle := certificateComplexityAtU_le hcert
    omega

/-- **Theorem 19 (Sensitivity Theorem under Uncertainty)**:
`max(k₁, k₂) ≤ s_u(f) ≤ bs_u(f) ≤ cc_u(f) ≤ k₁ + k₂ - 1`. -/
theorem theorem_19 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    max (maxPrimeImplicantSize f) (maxPrimeImplicateSize f) ≤ sensitivityU f ∧
      sensitivityU f ≤ blockSensitivityU f ∧
      blockSensitivityU f ≤ certificateComplexityU f ∧
      certificateComplexityU f ≤ maxPrimeImplicantSize f + maxPrimeImplicateSize f - 1 :=
  ⟨max_prime_le_sensitivityU f,
    sensitivityU_le_blockSensitivityU f,
    blockSensitivityU_le_certificateComplexityU f,
    certificateComplexityU_le_prime_sum_sub_one f⟩

/-- Corollary of Theorem 19: `cc_u(f) ≤ 2 * s_u(f)`. -/
theorem certificateComplexityU_le_two_mul_sensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : certificateComplexityU f ≤ 2 * sensitivityU f := by
  have h1 := max_prime_le_sensitivityU f
  have h2 := certificateComplexityU_le_prime_sum_sub_one f
  omega

/-- Corollary of Theorem 19: `cc_u(f) ≤ 2 * bs_u(f)`. -/
theorem certificateComplexityU_le_two_mul_blockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : certificateComplexityU f ≤ 2 * blockSensitivityU f :=
  (certificateComplexityU_le_two_mul_sensitivityU f).trans
    (Nat.mul_le_mul_left 2 (sensitivityU_le_blockSensitivityU f))

/-! ### Observations 21–22, Lemma 23, Algorithm 1, and Theorem 24 -/

/-- Fill all undetermined (`none`) positions of a ternary partial assignment `p` with `u`. -/
@[expose] def fillUnknown {ι : Type*} (p : TernaryPartial ι) : ι → Value :=
  fun i => (p i).getD .unknown

theorem agreesU_fillUnknown {ι : Type*} (p : TernaryPartial ι) : AgreesU p (fillUnknown p) := by
  intro i v hv
  simp [fillUnknown, hv]

theorem infoLE_of_agreesU {ι : Type*} {p : TernaryPartial ι} {y : ι → Value}
    (h : AgreesU p y) (i : ι) : Value.InfoLE (fillUnknown p i) (y i) := by
  cases hp : p i with
  | none => simp [fillUnknown, hp]
  | some v =>
    simp [fillUnknown, hp, h i v hp, Value.InfoLE.refl]

/-- **Observation 21**: if a partial assignment `p` is not a `b`-certificate for any
`b ∈ {false, true, unknown}`, then `fillUnknown p` is consistent with `p` and satisfies
`hfExt f (fillUnknown p) = .unknown`. -/
theorem observation_21 {ι : Type*} {f : (ι → Bool) → Bool} {p : TernaryPartial ι}
    (h0 : ¬ ForcesU f p .false) (h1 : ¬ ForcesU f p .true) :
    AgreesU p (fillUnknown p) ∧ hfExt f (fillUnknown p) = .unknown := by
  refine ⟨agreesU_fillUnknown p, ?_⟩
  cases hf : hfExt f (fillUnknown p) with
  | unknown => rfl
  | false =>
    exfalso
    apply h0
    intro y hy
    have hle := hfExt_infoLE_mono f (infoLE_of_agreesU hy)
    rw [hf] at hle
    exact Value.false_infoLE_iff.mp hle
  | true =>
    exfalso
    apply h1
    intro y hy
    have hle := hfExt_infoLE_mono f (infoLE_of_agreesU hy)
    rw [hf] at hle
    exact Value.true_infoLE_iff.mp hle

/-- **Observation 22**: in any minimal u-certificate `S` for `f` at `x ∈ f~^{-1}(b)` (`b ∈ Bool`),
no coordinate `i ∈ S` satisfies `x i = Value.unknown`. -/
theorem observation_22 {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Value}
    {b : Bool} (hx : hfExt f x = Value.ofBool b) {S : Finset ι}
    (hS : IsCertificateU f x S) (hmin : ∀ T ⊂ S, ¬ IsCertificateU f x T)
    {i : ι} (hi : i ∈ S) : x i ≠ .unknown := by
  classical
  intro hxi
  apply hmin (S.erase i) (Finset.erase_ssubset hi)
  intro y hy
  have hy' : hfExt f (Function.update y i .unknown) = Value.ofBool b := by
    rw [← hx]
    apply hS
    intro j hj
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [hji, hy j (Finset.mem_erase.mpr ⟨hji, hj⟩)]
  have hle : ∀ j, Value.InfoLE (Function.update y i .unknown j) (y j) := fun j => by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Value.InfoLE.refl]
  have hmono := hfExt_infoLE_mono f hle
  rw [hy'] at hmono
  rw [hx]
  exact Value.ofBool_infoLE_iff.mp hmono

/-- Merging newly revealed coordinates `C` with answers `a` into partial assignment `p`. -/
@[expose] def extendPartial {ι : Type*} [DecidableEq ι] (p : TernaryPartial ι)
    (C : Finset ι) (a : ι → Value) : TernaryPartial ι :=
  fun i => if i ∈ C then some (a i) else p i

/-- **Lemma 23 (loop invariant)**: given a partial assignment `p` and `k` pairwise disjoint blocks
`B₁, ..., B_k` inside `supportU p`, each capable of being modified to force `hfExt = .unknown`,
if `p` still admits an input `y` with `hfExt f y = Value.ofBool b` and another input `z` with
`hfExt f z ≠ Value.ofBool b`, then `k + 1 ≤ bs_{u, b}(f)`. -/
theorem lemma_23_block_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}
    {p : TernaryPartial ι} {F : Finset (Finset ι)}
    (hFsub : ∀ B ∈ F, B ⊆ supportU p)
    (hFdisj : (F : Set (Finset ι)).PairwiseDisjoint id)
    (hFu : ∀ B ∈ F, ∀ y, AgreesU p y →
      ∃ y', (∀ i, i ∉ B → y' i = y i) ∧ hfExt f y' = .unknown)
    {y : ι → Value} {b : Bool} (hy : AgreesU p y) (hfy : hfExt f y = Value.ofBool b)
    (hnot : ¬ ForcesU f p (Value.ofBool b)) :
    F.card + 1 ≤ oneSidedBlockSensitivityU f b := by
  classical
  have hFsens : ∀ B ∈ F, IsSensitiveBlockU f y B := fun B hB => by
    obtain ⟨y', hy', hf'⟩ := hFu B hB y hy
    exact ⟨y', hy', by rw [hf', hfy]; exact Value.unknown_ne_ofBool b⟩
  -- Construct an extra sensitive block disjoint from `supportU p` using `¬ ForcesU f p b`.
  rw [forcesU_iff] at hnot
  push Not at hnot
  obtain ⟨z, hz, hfz⟩ := hnot
  let B_new : Finset ι := Finset.univ \ supportU p
  have hBnew_sens : IsSensitiveBlockU f y B_new := by
    refine ⟨z, fun i hi => ?_, by rw [hfy]; exact hfz⟩
    have hisup : i ∈ supportU p := by
      by_contra hns
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hns⟩)
    rw [mem_supportU, Option.isSome_iff_exists] at hisup
    obtain ⟨v, hv⟩ := hisup
    exact (hz i v hv).trans (hy i v hv).symm
  have hBnew_disj : ∀ B ∈ F, Disjoint B_new B := fun B hB =>
    Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Finset.mem_sdiff.mp hi1).2 (hFsub B hB hi2)
  have hBnew_notMem : B_new ∉ F := by
    intro hmem
    have hsub : B_new ⊆ supportU p := hFsub B_new hmem
    have hempty : B_new = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      exact (Finset.mem_sdiff.mp hi).2 (hsub hi)
    obtain ⟨w, hw, hne⟩ := hBnew_sens
    have hwy : w = y := funext fun i => hw i (by simp [hempty])
    exact hne (by rw [hwy])
  have hfam : IsSensitiveFamilyU f y (insert B_new F) := by
    refine ⟨fun B hB => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hB with rfl | hBF
      · exact hBnew_sens
      · exact hFsens B hBF
    · rw [Finset.coe_insert]
      exact hFdisj.insert fun B hB _ => hBnew_disj B hB
  have hcard := card_le_blockSensitivityAtU hfam
  rw [Finset.card_insert_of_notMem hBnew_notMem] at hcard
  exact hcard.trans (blockSensitivityAtU_le_oneSidedBlockSensitivityU hfy)

/-- Recursive construction of **Algorithm 1**: given remaining budget `r`, current partial
assignment `p`, and accumulated disjoint u-forcing blocks `F` inside `supportU p`, build a
ternary decision tree of depth `≤ r * cc_u(f)` computing `hfExt f` on all inputs agreeing with `p`.
-/
private theorem exists_alg1_tree {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    ∀ (r : ℕ) (p : TernaryPartial ι) (F : Finset (Finset ι)),
      (∀ B ∈ F, B ⊆ supportU p) →
      (F : Set (Finset ι)).PairwiseDisjoint id →
      (∀ B ∈ F, ∀ y, AgreesU p y → ∃ y', (∀ i, i ∉ B → y' i = y i) ∧ hfExt f y' = .unknown) →
      F.card + r ≥ max (oneSidedBlockSensitivityU f false) (oneSidedBlockSensitivityU f true) →
      ∃ t : TernaryTree ι Value,
        (∀ x, AgreesU p x → t.eval x = hfExt f x) ∧
        t.depth ≤ r * certificateComplexityU f := by
  classical
  intro r
  induction r with
  | zero =>
    intro p F hFsub hFdisj hFu hbudget
    by_cases h0 : ForcesU f p .false
    · exact ⟨.leaf .false, fun x hx => (h0 x hx).symm, by simp⟩
    · by_cases h1 : ForcesU f p .true
      · exact ⟨.leaf .true, fun x hx => (h1 x hx).symm, by simp⟩
      · -- Neither `false` nor `true` can occur among inputs consistent with `p` (Lemma 23).
        refine ⟨.leaf .unknown, fun x hx => ?_, by simp⟩
        cases hfx : hfExt f x with
        | unknown => rfl
        | false =>
          have hle := lemma_23_block_bound (b := false) hFsub hFdisj hFu hx hfx h0
          have : oneSidedBlockSensitivityU f false ≤ F.card := by omega
          omega
        | true =>
          have hle := lemma_23_block_bound (b := true) hFsub hFdisj hFu hx hfx h1
          have : oneSidedBlockSensitivityU f true ≤ F.card := by omega
          omega
  | succ r ih =>
    intro p F hFsub hFdisj hFu hbudget
    by_cases h0 : ForcesU f p .false
    · exact ⟨.leaf .false, fun x hx => (h0 x hx).symm, Nat.zero_le _⟩
    · by_cases h1 : ForcesU f p .true
      · exact ⟨.leaf .true, fun x hx => (h1 x hx).symm, Nat.zero_le _⟩
      · by_cases hu : ForcesU f p .unknown
        · exact ⟨.leaf .unknown, fun x hx => (hu x hx).symm, Nat.zero_le _⟩
        · -- Observation 21 gives a u-input `z` consistent with `p`; query its minimum certificate.
          obtain ⟨hz_ag, hfz⟩ := observation_21 h0 h1
          obtain ⟨C, hCcert, hCcard⟩ := exists_isCertificateU_card_eq f (fillUnknown p)
          let C_rem : Finset ι := C \ supportU p
          have hCrem_card : C_rem.card ≤ certificateComplexityU f :=
            (Finset.card_le_card Finset.sdiff_subset).trans
              (hCcard.trans_le (certificateComplexityAtU_le_certificateComplexityU f _))
          -- For every oracle answer tuple `a` on `C_rem`, recurse on the updated assignment.
          have hbranch : ∀ a : ι → Value, ∃ t_a : TernaryTree ι Value,
              (∀ x, AgreesU (extendPartial p C_rem a) x → t_a.eval x = hfExt f x) ∧
              t_a.depth ≤ r * certificateComplexityU f := by
            intro a
            let p' := extendPartial p C_rem a
            let B_new : Finset ι := C_rem.filter fun i => a i ≠ fillUnknown p i
            by_cases hBempty : B_new = ∅
            · -- Answers agree with `fillUnknown p` on all of `C`, so `p'` forces `.unknown`.
              refine ⟨.leaf .unknown, fun x hx => ?_, Nat.zero_le _⟩
              symm
              rw [← hfz]
              apply hCcert
              intro i hiC
              by_cases hisup : i ∈ supportU p
              · rw [mem_supportU, Option.isSome_iff_exists] at hisup
                obtain ⟨v, hv⟩ := hisup
                have hnotrem : i ∉ C_rem := fun h => (Finset.mem_sdiff.mp h).2
                  (mem_supportU.mpr (by simp [hv]))
                have hxi : x i = v := hx i v (by simp [extendPartial, hnotrem, hv])
                exact hxi.trans (hz_ag i v hv).symm
              · have hirem : i ∈ C_rem := Finset.mem_sdiff.mpr ⟨hiC, hisup⟩
                have hxi : x i = a i := hx i (a i) (by simp [extendPartial, hirem])
                have hnot : i ∉ B_new := by simp [hBempty]
                simp only [B_new, Finset.mem_filter, hirem, true_and, not_not] at hnot
                exact hxi.trans hnot
            · -- `B_new` is a nonempty new block inside `C_rem ⊆ supportU p' \ supportU p`.
              have hsup_sub : supportU p ⊆ supportU p' := fun i hi => by
                rw [mem_supportU] at hi ⊢
                by_cases h : i ∈ C_rem <;> simp [p', extendPartial, h, hi]
              have hBsub_rem : B_new ⊆ C_rem := Finset.filter_subset _ _
              have hBsub : B_new ⊆ supportU p' := fun i hi => by
                have hirem := hBsub_rem hi
                simp [p', extendPartial, hirem]
              have hBdisj : ∀ B ∈ F, Disjoint B_new B := fun B hB =>
                Finset.disjoint_left.mpr fun i hi1 hi2 =>
                  (Finset.mem_sdiff.mp (hBsub_rem hi1)).2 (hFsub B hB hi2)
              have hBnotMem : B_new ∉ F := by
                intro hmem
                obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hBempty
                exact (Finset.mem_sdiff.mp (hBsub_rem hi)).2 (hFsub B_new hmem hi)
              have hB_u : ∀ y, AgreesU p' y →
                  ∃ y', (∀ i, i ∉ B_new → y' i = y i) ∧ hfExt f y' = .unknown := by
                intro y hy
                let y' : ι → Value := fun i => if i ∈ B_new then fillUnknown p i else y i
                refine ⟨y', fun i hi => by simp [y', hi], ?_⟩
                rw [← hfz]
                apply hCcert
                intro i hiC
                by_cases hiB : i ∈ B_new
                · simp [y', hiB]
                · simp only [y', hiB, ite_false]
                  by_cases hisup : i ∈ supportU p
                  · rw [mem_supportU, Option.isSome_iff_exists] at hisup
                    obtain ⟨v, hv⟩ := hisup
                    have hnotrem : i ∉ C_rem := fun h => (Finset.mem_sdiff.mp h).2
                      (mem_supportU.mpr (by simp [hv]))
                    have hyi : y i = v := hy i v (by simp [p', extendPartial, hnotrem, hv])
                    exact hyi.trans (hz_ag i v hv).symm
                  · have hirem : i ∈ C_rem := Finset.mem_sdiff.mpr ⟨hiC, hisup⟩
                    have hyi : y i = a i := hy i (a i) (by simp [p', extendPartial, hirem])
                    simp only [B_new, Finset.mem_filter, hirem, true_and, not_not] at hiB
                    exact hyi.trans hiB
              have hFsub' : ∀ B ∈ insert B_new F, B ⊆ supportU p' := fun B hB => by
                rcases Finset.mem_insert.mp hB with rfl | hBF
                · exact hBsub
                · exact (hFsub B hBF).trans hsup_sub
              have hFdisj' :
                  ((insert B_new F : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
                rw [Finset.coe_insert]
                exact hFdisj.insert fun B hB _ => hBdisj B hB
              have hFu' : ∀ B ∈ insert B_new F, ∀ y, AgreesU p' y →
                  ∃ y', (∀ i, i ∉ B → y' i = y i) ∧ hfExt f y' = .unknown := by
                intro B hB y hy
                rcases Finset.mem_insert.mp hB with rfl | hBF
                · exact hB_u y hy
                · apply hFu B hBF y
                  intro i v hv
                  have hnotrem : i ∉ C_rem := fun h => (Finset.mem_sdiff.mp h).2
                    (mem_supportU.mpr (by simp [hv]))
                  exact hy i v (by simp [p', extendPartial, hnotrem, hv])
              have hbud' : (insert B_new F).card + r ≥
                  max (oneSidedBlockSensitivityU f false) (oneSidedBlockSensitivityU f true) := by
                rw [Finset.card_insert_of_notMem hBnotMem]
                omega
              exact ih p' (insert B_new F) hFsub' hFdisj' hFu' hbud'
          choose k hk_eval hk_depth using hbranch
          refine ⟨TernaryTree.graft C_rem.toList k (fun _ => .unknown), fun x hx => ?_, ?_⟩
          · rw [TernaryTree.eval_graft]
            apply hk_eval
            intro i v hv
            by_cases hi : i ∈ C_rem
            · simp only [extendPartial, hi, ite_true, Option.some.injEq] at hv
              have hil : i ∈ C_rem.toList := Finset.mem_toList.mpr hi
              simp only [hil, ite_true] at hv
              exact hv
            · simp only [extendPartial, hi, ite_false] at hv
              exact hx i v hv
          · refine (TernaryTree.depth_graft_le _ _ _ hk_depth).trans ?_
            rw [Finset.length_toList, Nat.succ_mul, add_comm]
            exact Nat.add_le_add_left hCrem_card _

/-- **Theorem 24 (Algorithm 1 bound)**:
`D_u(f) ≤ max(bs_{u,0}(f), bs_{u,1}(f)) · cc_u(f) ≤ bs_u(f) · cc_u(f)`. -/
theorem theorem_24 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    complexityU f ≤
      max (oneSidedBlockSensitivityU f false) (oneSidedBlockSensitivityU f true) *
        certificateComplexityU f := by
  let k := max (oneSidedBlockSensitivityU f false) (oneSidedBlockSensitivityU f true)
  obtain ⟨t, ht, hd⟩ := exists_alg1_tree f k (fun _ => none) ∅
    (by simp) (by simp) (by simp) (by simp [k])
  exact (complexityU_le_depth fun x => ht x (fun _ _ h => by cases h)).trans hd

theorem complexityU_le_blockSensitivityU_mul_certificateComplexityU {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    complexityU f ≤ blockSensitivityU f * certificateComplexityU f :=
  (theorem_24 f).trans (Nat.mul_le_mul_right _
    (max_le (oneSidedBlockSensitivityU_le_blockSensitivityU f false)
      (oneSidedBlockSensitivityU_le_blockSensitivityU f true)))

/-- Quadratic upper bound `D_u(f) ≤ 2 · bs_u(f)² ≤ 4 · s_u(f)²`. -/
theorem complexityU_le_two_mul_blockSensitivityU_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : complexityU f ≤ 2 * blockSensitivityU f ^ 2 := by
  have h1 := complexityU_le_blockSensitivityU_mul_certificateComplexityU f
  have h2 := certificateComplexityU_le_two_mul_blockSensitivityU f
  nlinarith

theorem complexityU_le_four_mul_sensitivityU_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : complexityU f ≤ 4 * sensitivityU f ^ 2 := by
  have h1 := complexityU_le_blockSensitivityU_mul_certificateComplexityU f
  have h2 := certificateComplexityU_le_two_mul_sensitivityU f
  have h3 : blockSensitivityU f ≤ 2 * sensitivityU f :=
    (blockSensitivityU_le_certificateComplexityU f).trans h2
  nlinarith

/-! ### Lemma 25 (Yao's Minimax Principle), Theorem 26 (Ambainis), Lemma 27, Theorems 7 & 28 -/

/-- **Lemma 25 (Yao's minimax principle for ternary decision trees)**:
for any finite variable type `ι` and error budget `ε : ℝ≥0`, `R_{u, ε}(f)` equals the supremum
over input distributions `ν` of the distributional ternary decision tree complexity. -/
theorem lemma_25_yao_minimax {ι : Type*} [Finite ι] (ε : ℝ≥0) (f : (ι → Bool) → Bool) :
    randomizedComplexityU ε f =
      ⨆ ν : Convexity.StdSimplex ℝ (ι → Value),
        (ternaryRandomizedCost ι Value).simplexDistributionalComplexity ε ν
          (fun x z => z = hfExt f x) := by
  have := Fintype.ofFinite ι
  rw [randomizedComplexityU_eq_simplexComplexity]
  obtain ⟨t₀, ht₀, _⟩ := TernaryTree.exists_computes (hfExt f)
  exact RandomizedCost.simplexComplexity_eq_iSup_simplexDistributionalComplexity
    (C := ternaryRandomizedCost ι Value) (ε := ε) (R := fun x z => z = hfExt f x)
    ⟨t₀, ht₀⟩

/-- **Theorem 26 (Ambainis's quantum adversary bound for qutrit value queries)**:
specializes `Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value_measureOut`
to `ComputesQuantumU ε f T`. -/
theorem theorem_26_ambainis_adversary {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    {ε : ℝ} (hε : 2 * ε ≤ 1) {T : ℕ} (hcomp : ComputesQuantumU ε f T)
    {R : Finset ((ι → Value) × (ι → Value))} (hR : R.Nonempty)
    (hne : ∀ p ∈ R, hfExt f p.1 ≠ hfExt f p.2)
    {m m' L : ℕ}
    (hm : ∀ p ∈ R, m ≤ (R.filter fun q => q.1 = p.1).card)
    (hm' : ∀ p ∈ R, m' ≤ (R.filter fun q => q.2 = p.2).card)
    (hL : ∀ p ∈ R, ∀ i, p.1 i ≠ p.2 i →
      (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = p.1).card *
        (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = p.2).card ≤ L) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (m * m') ≤ 2 * T * Real.sqrt L := by
  obtain ⟨W, U, ψ₀, out, hψ₀, hcorr⟩ := hcomp
  exact Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value_measureOut
    valueStepZMod3 U hψ₀ T out (hfExt f) hR hne
    (fun p _ => hcorr p.1) (fun p _ => hcorr p.2) hε hm hm' hL

/-- Helper: randomized lower bound from a sensitive family of size `k` at input `x`:
every ternary decision tree with distributional error `≤ 1 / 3` under the paper's distribution
`μ(x) = 1 / 2`, `μ(x^{B_i}) = 1 / (2 k)` has depth at least `k / 3` (in fact `k ≤ 3 * t.depth`). -/
theorem card_le_three_mul_randomizedComplexityU_of_isSensitiveFamilyU {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {F : Finset (Finset ι)}
    (hF : IsSensitiveFamilyU f x F) :
    F.card ≤ 3 * randomizedComplexityU (1 / 3) f := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases Nat.eq_zero_or_pos F.card with hk0 | hkpos
  · simp [hk0]
  set k := F.card
  choose y hy_out hy_ne using fun B (hB : B ∈ F) => hF.1 B hB
  let eF : Fin k ≃ {B // B ∈ F} := (F.equivFin).symm
  let z : Fin k → (ι → Value) := fun j => y (eF j).1 (eF j).2
  have hz_ne (j : Fin k) : hfExt f (z j) ≠ hfExt f x := hy_ne (eF j).1 (eF j).2
  have hz_out (j : Fin k) (i : ι) (hi : i ∉ (eF j).1) : z j i = x i :=
    hy_out (eF j).1 (eF j).2 i hi
  -- Construct the hard distribution `ν = (1/2) δ_x + ∑_{j : Fin k} (1/(2k)) δ_{z j}`.
  let g : (ι → Value) → ℝ := fun u =>
    (if u = x then (1 / 2 : ℝ) else 0) +
      ∑ j : Fin k, if u = z j then (1 / (2 * (k : ℝ))) else 0
  let w : (ι → Value) →₀ ℝ := Finsupp.equivFunOnFinite.symm g
  have hw_apply (u : ι → Value) : w u = g u := rfl
  have hw_nonneg : ∀ u, 0 ≤ w u := fun u => by
    rw [hw_apply]
    refine add_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun j _ => ?_)
    split_ifs <;> positivity
  have hw_sum : w.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [hw_apply, g, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    field_simp
    ring
  let ν : Convexity.StdSimplex ℝ (ι → Value) := ⟨w, hw_nonneg, hw_sum⟩
  obtain ⟨μ, hμcomp, hμdepth⟩ := exists_computes_depth_eq_randomizedComplexityU (1 / 3) f
  obtain ⟨t, ht_supp, ht_err⟩ := hμcomp.exists_distributionalError_le ν
  have ht_le : t.depth ≤ randomizedComplexityU (1 / 3) f :=
    hμdepth ▸ RandomizedTernaryTree.depth_le_depth ht_supp
  -- Evaluate `ν.errorProb` explicitly.
  have herr_eq : ν.errorProb (fun u => t.eval u = hfExt f u) =
      (1 / 2 : ℝ) * (if t.eval x = hfExt f x then 0 else 1) +
        ∑ j : Fin k, (1 / (2 * (k : ℝ))) * (if t.eval (z j) = hfExt f (z j) then 0 else 1) := by
    rw [Convexity.StdSimplex.errorProb_eq_sum]
    change w.sum (fun u r => r * if t.eval u = hfExt f u then 0 else 1) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [hw_apply, g, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [herr_eq] at ht_err
  -- Case 1: `t` errs on `x`, giving error ≥ 1/2 > 1/3.
  by_cases htx : t.eval x = hfExt f x
  · -- Case 2: `t` is right on `x`. Any block `eF j` disjoint from `t.queries x` makes `t` err.
    let miss : Finset (Fin k) := Finset.univ.filter fun j => Disjoint (eF j).1 (t.queries x)
    let hit : Finset (Fin k) := Finset.univ.filter fun j => ¬ Disjoint (eF j).1 (t.queries x)
    have hhit_card : hit.card ≤ (t.queries x).card := by
      have hex : ∀ j ∈ hit, ∃ i ∈ t.queries x, i ∈ (eF j).1 := fun j hj => by
        have hnd := (Finset.mem_filter.mp hj).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨i, hi1, hi2⟩ := hnd
        exact ⟨i, hi2, hi1⟩
      choose g hg using fun j (hj : j ∈ hit) => hex j hj
      let φ : {j // j ∈ hit} → t.queries x := fun j => ⟨g j.1 j.2, (hg j.1 j.2).1⟩
      have hinj : Function.Injective φ := by
        rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
        by_contra hne
        have hne' : j₁ ≠ j₂ := fun h => hne (Subtype.ext h)
        have hBne : (eF j₁).1 ≠ (eF j₂).1 := fun h => hne' (eF.injective (Subtype.ext h))
        have hval : g j₁ hj₁ = g j₂ hj₂ := congrArg Subtype.val heq
        exact Finset.disjoint_left.mp (hF.2 (eF j₁).2 (eF j₂).2 hBne)
          (hg j₁ hj₁).2 (hval ▸ (hg j₂ hj₂).2)
      simpa using Fintype.card_le_of_injective φ hinj
    have hmiss_sum : (miss.card : ℝ) * (1 / (2 * (k : ℝ))) ≤ 1 / 3 := by
      have hterm : ∀ j ∈ miss,
          (1 / (2 * (k : ℝ))) * (if t.eval (z j) = hfExt f (z j) then 0 else 1) =
            1 / (2 * (k : ℝ)) := fun j hj => by
        have hdisj : Disjoint (eF j).1 (t.queries x) := (Finset.mem_filter.mp hj).2
        have heval : t.eval (z j) = t.eval x :=
          t.eval_eq_of_forall_mem_queries fun i hi =>
            hz_out j i fun hiB => Finset.disjoint_left.mp hdisj hiB hi
        have hne : t.eval (z j) ≠ hfExt f (z j) := by
          rw [heval, htx]; exact (hz_ne j).symm
        simp [hne]
      have hnonneg : ∀ j : Fin k,
          0 ≤ (1 / (2 * (k : ℝ))) * (if t.eval (z j) = hfExt f (z j) then 0 else 1) := fun j => by
        split_ifs <;> positivity
      have hle_sum :
          ∑ j ∈ miss, (1 / (2 * (k : ℝ))) * (if t.eval (z j) = hfExt f (z j) then 0 else 1) ≤
            ∑ j : Fin k, (1 / (2 * (k : ℝ))) * (if t.eval (z j) = hfExt f (z j) then 0 else 1) :=
        Finset.sum_le_univ_sum_of_nonneg hnonneg
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hle_sum
      simp only [htx, ite_true, mul_zero, zero_add] at ht_err
      exact hle_sum.trans (by simpa using ht_err)
    have hpart : hit.card + miss.card = k := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin k => Disjoint (eF j).1 (t.queries x))
      rw [Finset.card_univ, Fintype.card_fin] at h
      change miss.card + hit.card = k at h
      omega
    have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
    have hmiss_le : 3 * (miss.card : ℝ) ≤ 2 * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hmiss_sum (show (0 : ℝ) ≤ 6 * k by positivity)
      have hmul : (miss.card : ℝ) * (1 / (2 * (k : ℝ))) * (6 * (k : ℝ)) = 3 * miss.card := by
        field_simp; ring
      linarith
    have hmiss_nat : 3 * miss.card ≤ 2 * k := by exact_mod_cast hmiss_le
    have hq_le : (t.queries x).card ≤ t.depth := t.card_queries_le_depth x
    omega
  · have hnonneg : 0 ≤ ∑ j : Fin k,
        (1 / (2 * (k : ℝ))) * (if t.eval (z j) = hfExt f (z j) then 0 else 1) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    simp only [htx, ite_false, mul_one] at ht_err
    have hthird : (1 / 3 : ℝ) = ((1 / 3 : ℝ≥0) : ℝ) := by norm_num
    linarith

/-- **Lemma 27 (part 1, randomized lower bound)**: `bs_u(f) ≤ 3 · R_u(f)`. -/
theorem lemma_27_randomized {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    blockSensitivityU f ≤ 3 * randomizedComplexityU (1 / 3) f := by
  refine blockSensitivityU_le_of_forall fun x => ?_
  obtain ⟨F, hF, hcard⟩ := exists_sensitiveFamilyU_eq f x
  rw [← hcard]
  exact card_le_three_mul_randomizedComplexityU_of_isSensitiveFamilyU hF

/-- Helper: quantum lower bound from a sensitive family of size `k` at input `x`:
`(1 - 2 √(2 / 9)) · √k ≤ 2 · Q_u(f)`. -/
theorem sqrt_card_le_quantumComplexityU_of_isSensitiveFamilyU {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {F : Finset (Finset ι)}
    (hF : IsSensitiveFamilyU f x F) :
    (1 - 2 * Real.sqrt (2 / 9 : ℝ)) * Real.sqrt F.card ≤ 2 * quantumComplexityU (1 / 3) f := by
  classical
  rcases Nat.eq_zero_or_pos F.card with hk0 | hkpos
  · simp only [hk0, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    positivity
  -- Since `F` is nonempty and every sensitive block in `F` is nonempty, `ι` is nonempty.
  have hnonempty : Nonempty ι := by
    obtain ⟨B, hB⟩ := Finset.card_pos.mp hkpos
    obtain ⟨y, hy, hne⟩ := hF.1 B hB
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hne (congrArg (hfExt f) (Subsingleton.elim y x))
  choose y hy_out hy_ne using fun B (hB : B ∈ F) => hF.1 B hB
  -- Notice `y B ≠ y B'` for distinct `B, B' ∈ F`: if `y B = y B'`, then since `B` and `B'` are
  -- disjoint, `y B` agrees with `x` everywhere, contradicting `hfExt f (y B) ≠ hfExt f x`.
  have hy_inj : ∀ B₁ (h₁ : B₁ ∈ F) B₂ (h₂ : B₂ ∈ F), y B₁ h₁ = y B₂ h₂ → B₁ = B₂ := by
    intro B₁ h₁ B₂ h₂ heq
    by_contra hne
    have hdisj := hF.2 h₁ h₂ hne
    have hxy : y B₁ h₁ = x := funext fun i => by
      by_cases hi1 : i ∈ B₁
      · have hi2 : i ∉ B₂ := Finset.disjoint_left.mp hdisj hi1
        rw [heq]; exact hy_out B₂ h₂ i hi2
      · exact hy_out B₁ h₁ i hi1
    exact hy_ne B₁ h₁ (by rw [hxy])
  let pairOf : {B // B ∈ F} → (ι → Value) × (ι → Value) := fun B => (x, y B.1 B.2)
  have hpair_inj : Function.Injective pairOf := fun ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ h =>
    Subtype.ext (hy_inj B₁ h₁ B₂ h₂ (congrArg Prod.snd h))
  let R : Finset ((ι → Value) × (ι → Value)) := Finset.univ.image pairOf
  have hRcard : R.card = F.card := by
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_coe]
  have hRne : R.Nonempty := Finset.card_pos.mp (hRcard.symm ▸ hkpos)
  have hcomp : ComputesQuantumU (1 / 3) f (quantumComplexityU (1 / 3) f) :=
    exists_computesQuantumU_eq (by norm_num) f
  have hadv := theorem_26_ambainis_adversary (ε := (1 / 3 : ℝ)) (by norm_num) hcomp hRne
    (fun p hp => by
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hy_ne B hB).symm)
    (m := F.card) (m' := 1) (L := 1)
    (fun p hp => by
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hp
      have hfil : R.filter (fun q => q.1 = x) = R := Finset.filter_true_of_mem fun q hq => by
        obtain ⟨⟨B', hB'⟩, _, rfl⟩ := Finset.mem_image.mp hq; rfl
      rw [hfil, hRcard])
    (fun p hp => by
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
    (fun p hp i hi => by
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hp
      have hiB : i ∈ B := by
        by_contra hni; exact hi (hy_out B hB i hni).symm
      have h1 : (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = x).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
        obtain ⟨hq₁R, hne₁, _⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂R, hne₂, _⟩ := Finset.mem_filter.mp hq₂
        obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp hq₁R
        obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp hq₂R
        have hi1 : i ∈ B₁ := by by_contra hn; exact hne₁ (hy_out B₁ hB₁ i hn).symm
        have hi2 : i ∈ B₂ := by by_contra hn; exact hne₂ (hy_out B₂ hB₂ i hn).symm
        have hBeq : B₁ = B₂ := by
          by_contra hneB
          exact Finset.disjoint_left.mp (hF.2 hB₁ hB₂ hneB) hi1 hi2
        subst hBeq; rfl
      have h2 : (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = y B hB).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
        obtain ⟨hq₁R, _, heq₁⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂R, _, heq₂⟩ := Finset.mem_filter.mp hq₂
        obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp hq₁R
        obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp hq₂R
        exact Prod.ext rfl (heq₁.trans heq₂.symm)
      exact Nat.mul_le_mul h1 h2)
  have h29 : (1 / 3 : ℝ) * (1 - 1 / 3) = 2 / 9 := by norm_num
  rw [h29] at hadv
  simpa using hadv

/-- **Lemma 27 (part 2, quantum lower bound)**:
`(1 - 2 √(2 / 9)) · √(bs_u(f)) ≤ 2 · Q_u(f)`, and numerically `bs_u(f) ≤ 1296 · Q_u(f)²`. -/
theorem lemma_27_quantum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    (1 - 2 * Real.sqrt (2 / 9 : ℝ)) * Real.sqrt (blockSensitivityU f) ≤
      2 * quantumComplexityU (1 / 3) f := by
  by_cases hemp : IsEmpty ι
  · have hbs : blockSensitivityU f = 0 := by
      refine Nat.eq_zero_of_le_zero (blockSensitivityU_le_of_forall fun x => ?_)
      obtain ⟨F, hF, hcard⟩ := exists_sensitiveFamilyU_eq f x
      rw [← hcard]
      have hF0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B hB => by
        obtain ⟨y, _, hne⟩ := hF.1 B hB
        exact hne (congrArg (hfExt f) (Subsingleton.elim y x))
      simp [hF0]
    simp only [hbs, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    positivity
  · obtain ⟨x, hx⟩ := exists_blockSensitivityAtU_eq f
    obtain ⟨F, hF, hcard⟩ := exists_sensitiveFamilyU_eq f x
    have heq : blockSensitivityU f = F.card := hx.symm.trans hcard.symm
    rw [heq]
    exact sqrt_card_le_quantumComplexityU_of_isSensitiveFamilyU hF

/-- Explicit integer-constant form of Lemma 27 (quantum): `bs_u(f) ≤ 1296 · Q_u(f)²`
(since `√(2/9) ≤ 17/36`, so `1 - 2 √(2/9) ≥ 1/18` and `(2 · 18)² = 1296`). -/
theorem blockSensitivityU_le_mul_quantumComplexityU_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    blockSensitivityU f ≤ 1296 * quantumComplexityU (1 / 3) f ^ 2 := by
  have hq := lemma_27_quantum f
  have hsqrt : Real.sqrt (2 / 9 : ℝ) ≤ 17 / 36 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc : (1 / 18 : ℝ) ≤ 1 - 2 * Real.sqrt (2 / 9 : ℝ) := by linarith
  have hle : Real.sqrt (blockSensitivityU f) ≤ 36 * (quantumComplexityU (1 / 3) f : ℝ) := by
    have h1 : (1 / 18 : ℝ) * Real.sqrt (blockSensitivityU f) ≤
        2 * (quantumComplexityU (1 / 3) f : ℝ) :=
      (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hq
    linarith
  have hsq : (blockSensitivityU f : ℝ) ≤ (36 * (quantumComplexityU (1 / 3) f : ℝ)) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg (blockSensitivityU f))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hcast : (blockSensitivityU f : ℝ) ≤ ((1296 * quantumComplexityU (1 / 3) f ^ 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hcast

/-- **Theorems 7 and 28 (Deterministic vs Randomized and Quantum u-Query Complexity)**:
`D_u(f) ≤ 18 · R_u(f)²` and `D_u(f) ≤ 3359232 · Q_u(f)⁴`. -/
theorem theorem_7_and_28 {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    complexityU f ≤ 18 * randomizedComplexityU (1 / 3) f ^ 2 ∧
      complexityU f ≤ 3359232 * quantumComplexityU (1 / 3) f ^ 4 := by
  classical
  have hdu := complexityU_le_two_mul_blockSensitivityU_sq f
  have hrand := lemma_27_randomized f
  have hquant := blockSensitivityU_le_mul_quantumComplexityU_sq f
  refine ⟨?_, ?_⟩
  · have hsq : blockSensitivityU f ^ 2 ≤ (3 * randomizedComplexityU (1 / 3) f) ^ 2 :=
      Nat.pow_le_pow_left hrand 2
    nlinarith
  · have hsq : blockSensitivityU f ^ 2 ≤ (1296 * quantumComplexityU (1 / 3) f ^ 2) ^ 2 :=
      Nat.pow_le_pow_left hquant 2
    have hpow : (1296 * quantumComplexityU (1 / 3) f ^ 2) ^ 2 =
        1679616 * quantumComplexityU (1 / 3) f ^ 4 := by ring
    omega


end

end Papers.lipics_mfcs_2025_17
