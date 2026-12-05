module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Defs
import Mathlib.Tactic.Linarith

/-!
# Sensitivity Theorem, Characterizations, and Alternative Sensitivities under Uncertainty

This module formalizes Section 3 and Appendix B of *Sensitivity and Query Complexity under
Uncertainty* (`arXiv:2507.00148`):

- Theorem 3.1 (`thm_sbscc`): `max{k₁, k₂} ≤ s_u(f) ≤ bs_u(f) ≤ cc_u(f) ≤ k₁ + k₂ - 1`.
- Observations 3.2 and 3.3 (`obs_exists_u_cert`, `obs_unstable_certificate_no_u`).
- Algorithm 1, Lemma 3.4, and Theorem 3.5 (`thm_algo_upper_bound`): `D_u(f) ≤ cc_u(f) * bs_u(f)`.
- Formalization note for Theorem 1.2 (`tribes_depth_quadratic_gap`): the Tribes function on `m²`
  variables shows `D_u(f)` is quadratically (not linearly) bounded by `s_u(f)`.
- Theorem 3.6 (`thm_senstr`), Lemma 3.7 (`lem_usen_sen`), Theorem 3.8 (`thm_ccstr`), and
  tightness for `MAJ_{2n+1}`.
- Appendix B (`claim_alt_sensitivity`, `alt_sensitivity_linear_equiv`): linear equivalence of
  stable sensitivity `stbs(f)` and stability sensitivity `stys(f)` with `s_u(f)`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Section 3.1: Basic Chain `s_u ≤ bs_u ≤ cc_u ≤ D_u` -/

/-- A singleton block is `u`-sensitive iff its coordinate is `u`-sensitive. -/
theorem isUSensitiveBlock_singleton {n : ℕ} {f : Cslib.BooleanFunction n} {x : K3String n}
    {i : Fin n} :
    IsUSensitiveBlock f x {i} ↔ IsUSensitiveCoord f x i := by
  constructor
  · rintro ⟨y, hdiff, hne⟩
    refine ⟨y i, ?_⟩
    have hy : Function.update x i (y i) = y := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        have hnot : j ∉ ({i} : Finset (Fin n)) := by simp [hji]
        by_contra hne
        exact hnot ((hdiff j).mp (Ne.symm hne))
    rwa [hy]
  · rintro ⟨v, hne⟩
    have hvi : v ≠ x i := by
      intro h; subst h; simp at hne
    refine ⟨Function.update x i v, ?_, hne⟩
    intro j
    by_cases hji : j = i
    · subst hji; simp [hvi]
    · simp [hji]

/-- Pointwise `u`-sensitivity is at most pointwise `u`-block sensitivity. -/
theorem uSensitivityAt_le_uBlockSensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : K3String n) : uSensitivityAt f x ≤ uBlockSensitivityAt f x := by
  let F : Finset (Cslib.QueryComplexity.Block n) :=
    (uSensitiveCoords f x).image fun i => ({i} : Cslib.QueryComplexity.Block n)
  have hF : IsUSensitiveFamily f x F := by
    refine ⟨fun B hB => ?_, fun P hP Q hQ hPQ => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      exact isUSensitiveBlock_singleton.mpr (Finset.mem_filter.mp hi).2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun h => hPQ (by rw [h])
  have hcard : F.card = uSensitivityAt f x :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  exact hcard ▸ Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩)

/-- `s_u(f) ≤ bs_u(f)`. -/
theorem uSensitivity_le_uBlockSensitivity {n : ℕ} (f : Cslib.BooleanFunction n) :
    uSensitivity f ≤ uBlockSensitivity f :=
  Finset.sup_mono_fun fun x _ => uSensitivityAt_le_uBlockSensitivityAt f x

/-- Every `u`-certificate must intersect every `u`-sensitive block. -/
theorem uSensitiveBlock_inter_nonempty {n : ℕ} {f : Cslib.BooleanFunction n} {x : K3String n}
    {B : Cslib.QueryComplexity.Block n} (hB : IsUSensitiveBlock f x B)
    {S : Finset (Fin n)} (hS : IsUCertificate f x S) : (B ∩ S).Nonempty := by
  obtain ⟨y, hdiff, hne⟩ := hB
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at h
  refine hne (hS y fun i hi => ?_)
  by_contra hneq
  exact h i (Finset.mem_inter.mpr ⟨(hdiff i).mp hneq, hi⟩)

/-- Pointwise `bs_u(f, x) ≤ cc_u(f, x)`. -/
theorem uBlockSensitivityAt_le_uCertificateComplexityAt {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : K3String n) : uBlockSensitivityAt f x ≤ uCertificateComplexityAt f x := by
  refine Finset.sup_le fun F hF => le_uCertificateComplexityAt fun S hS => ?_
  have hF' := (Finset.mem_filter.mp hF).2
  refine (Finset.card_le_card_biUnion
      (fun _ hP _ hQ hPQ => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hF'.2 hP hQ hPQ))
      (fun B hB => uSensitiveBlock_inter_nonempty (hF'.1 B hB) hS)).trans ?_
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)

/-- `bs_u(f) ≤ cc_u(f)`. -/
theorem uBlockSensitivity_le_uCertificateComplexity {n : ℕ} (f : Cslib.BooleanFunction n) :
    uBlockSensitivity f ≤ uCertificateComplexity f :=
  Finset.sup_mono_fun fun x _ => uBlockSensitivityAt_le_uCertificateComplexityAt f x

/-- `cc_u(f, x) ≤ D_u(f)`: the queries made on input `x` form a `u`-certificate. -/
theorem uCertificateComplexityAt_le_uDepth {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    uCertificateComplexityAt f x ≤ TernaryTree.uDepth f := by
  obtain ⟨t, ht, hd⟩ := TernaryTree.exists_computes_depth_eq_uDepth f
  have hcert : IsUCertificate f x (t.queries x) := fun y hy => by
    rw [← ht y, ← ht x]
    exact t.eval_eq_of_forall_mem_queries hy
  exact (uCertificateComplexityAt_le hcert).trans ((t.card_queries_le_depth x).trans hd.le)

/-- `cc_u(f) ≤ D_u(f)`. -/
theorem uCertificateComplexity_le_uDepth {n : ℕ} (f : Cslib.BooleanFunction n) :
    uCertificateComplexity f ≤ TernaryTree.uDepth f :=
  Finset.sup_le fun x _ => uCertificateComplexityAt_le_uDepth f x

/-! ## Section 3.1: Theorem 3.1 (`thm:sbscc`) -/

/-- Every coordinate in the support of a prime implicant `p` is `u`-sensitive at `ofPartial p`. -/
theorem isUSensitiveCoord_of_isPrimeImplicant {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} (hp : IsPrimeImplicant f p)
    {i : Fin n} (hi : i ∈ Cslib.QueryComplexity.support p) :
    IsUSensitiveCoord f (ofPartial p) i := by
  refine ⟨.unknown, ?_⟩
  have htrue : hazardFreeExt f (ofPartial p) = .true := isImplicant_iff_hazardFreeExt.mp hp.1
  intro heq
  rw [htrue] at heq
  let q : Cslib.QueryComplexity.PartialAssignment n := Function.update p i none
  have hofq : ofPartial q = Function.update (ofPartial p) i .unknown := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [ofPartial_apply, q]
    · simp [ofPartial_apply, q, hji]
  have hqimp : IsImplicant f q := isImplicant_iff_hazardFreeExt.mpr (hofq ▸ heq)
  have hsub : SubAssignment q p := fun j b hj => by
    by_cases hji : j = i
    · subst hji; simp [q] at hj
    · simpa [q, hji] using hj
  have hqp : q = p := hp.2 q hsub hqimp
  have hpi : p i = none := by
    have := congrFun hqp i
    simpa [q] using this.symm
  rw [Cslib.QueryComplexity.mem_support, hpi] at hi
  simp at hi

/-- Every coordinate in the support of a prime implicate `p` is `u`-sensitive at `ofPartial p`. -/
theorem isUSensitiveCoord_of_isPrimeImplicate {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} (hp : IsPrimeImplicate f p)
    {i : Fin n} (hi : i ∈ Cslib.QueryComplexity.support p) :
    IsUSensitiveCoord f (ofPartial p) i := by
  refine ⟨.unknown, ?_⟩
  have hfalse : hazardFreeExt f (ofPartial p) = .false := isImplicate_iff_hazardFreeExt.mp hp.1
  intro heq
  rw [hfalse] at heq
  let q : Cslib.QueryComplexity.PartialAssignment n := Function.update p i none
  have hofq : ofPartial q = Function.update (ofPartial p) i .unknown := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [ofPartial_apply, q]
    · simp [ofPartial_apply, q, hji]
  have hqimp : IsImplicate f q := isImplicate_iff_hazardFreeExt.mpr (hofq ▸ heq)
  have hsub : SubAssignment q p := fun j b hj => by
    by_cases hji : j = i
    · subst hji; simp [q] at hj
    · simpa [q, hji] using hj
  have hqp : q = p := hp.2 q hsub hqimp
  have hpi : p i = none := by
    have := congrFun hqp i
    simpa [q] using this.symm
  rw [Cslib.QueryComplexity.mem_support, hpi] at hi
  simp at hi

/-- `max{k₁, k₂} ≤ s_u(f)`. -/
theorem max_prime_le_uSensitivity {n : ℕ} (f : Cslib.BooleanFunction n) :
    max (maxPrimeImplicantSize f) (maxPrimeImplicateSize f) ≤ uSensitivity f := by
  refine max_le ?_ ?_
  · refine Finset.sup_le fun p hp => ?_
    have hprime := mem_primeImplicants.mp hp
    have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicant hprime hi⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.le_sup (f := uSensitivityAt f) (Finset.mem_univ (ofPartial p)))
  · refine Finset.sup_le fun p hp => ?_
    have hprime := mem_primeImplicates.mp hp
    have hsub : Cslib.QueryComplexity.support p ⊆ uSensitiveCoords f (ofPartial p) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUSensitiveCoord_of_isPrimeImplicate hprime hi⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.le_sup (f := uSensitivityAt f) (Finset.mem_univ (ofPartial p)))

/-- `cc_u(f, x) ≤ k₁ + k₂ - 1` (and for definite outputs, `≤ k₁` or `≤ k₂`). -/
theorem uCertificateComplexityAt_le_prime {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    uCertificateComplexityAt f x ≤ maxPrimeImplicantSize f + maxPrimeImplicateSize f - 1 := by
  cases hx : hazardFreeExt f x with
  | true =>
    have himp : IsImplicant f (toPartial x) := by
      rw [isImplicant_iff_hazardFreeExt, ofPartial_toPartial]; exact hx
    obtain ⟨p, hprime, hsub⟩ := exists_primeImplicant_sub himp
    have hcert : IsUCertificate f x (Cslib.QueryComplexity.support p) := fun y hy => by
      rw [hx, hazardFreeExt_eq_true_iff]
      intro z hz
      apply hprime.1 z
      intro i b hpi
      have hxi := hsub i b hpi
      have hip : i ∈ Cslib.QueryComplexity.support p := by
        rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
      have hyi : y i = .ofBool b := by
        rw [hy i hip]
        exact Cslib.Logic.Kleene.Value.toOption_eq_some_iff.mp hxi
      exact mem_resolutions_iff.mp hz i b hyi
    have hk1 : Cslib.QueryComplexity.size p ≤ maxPrimeImplicantSize f :=
      Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicants.mpr hprime)
    have hle1 : uCertificateComplexityAt f x ≤ maxPrimeImplicantSize f :=
      (uCertificateComplexityAt_le hcert).trans hk1
    by_cases hk2 : maxPrimeImplicateSize f = 0
    · by_cases hk1_0 : maxPrimeImplicantSize f = 0
      · omega
      · -- If `k₂ = 0` and `k₁ ≥ 1`, check whether `f` has a `0`-input: if it did, there would be
        -- a prime implicate of size ≥ 1 (since `f` has a `1`-input), contradicting `k₂ = 0`!
        exfalso
        have hpos : 0 < Cslib.QueryComplexity.size p := by
          by_contra h0
          have hp_emp : Cslib.QueryComplexity.support p = ∅ :=
            Finset.card_eq_zero.mp (by change Cslib.QueryComplexity.size p = 0; omega)
          have hconst : ∀ y : Cslib.BitString n, f y = true := fun y =>
            hprime.1 y fun i b hpi => by
              have : i ∈ Cslib.QueryComplexity.support p := by
                rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
              rw [hp_emp] at this; exact absurd this (Finset.notMem_empty i)
          have hsub0 : SubAssignment (fun _ => none) p := fun _ _ h => by simp at h
          have hp0 : p = fun _ => none := (hprime.2 _ hsub0 (fun y _ => hconst y)).symm
          have hpk : ∀ q, IsPrimeImplicant f q → q = fun _ => none := fun q hq =>
            (hq.2 _ (fun _ _ h => by simp at h) (fun y _ => hconst y)).symm
          have : maxPrimeImplicantSize f = 0 := Finset.sup_eq_zero.mpr fun q hq => by
            rw [hpk q (mem_primeImplicants.mp hq)]
            simp [Cslib.QueryComplexity.size, Cslib.QueryComplexity.support]
          exact hk1_0 this
        have hfalse_ex : ∃ y : Cslib.BitString n, f y = false := by
          by_contra hall
          push Not at hall
          have hconst : ∀ y : Cslib.BitString n, f y = true := fun y =>
            Bool.eq_true_of_not_eq_false (hall y)
          have hsub0 : SubAssignment (fun _ => none) p := fun _ _ h => by simp at h
          have hp0 : p = fun _ => none := (hprime.2 _ hsub0 (fun y _ => hconst y)).symm
          rw [hp0] at hpos
          simp [Cslib.QueryComplexity.size, Cslib.QueryComplexity.support] at hpos
        obtain ⟨y₀, hy₀⟩ := hfalse_ex
        obtain ⟨q, hqprime, _⟩ := exists_primeImplicate_sub (f := f)
          (p := Cslib.QueryComplexity.ofBitString y₀) (fun z hz => by
            rw [Cslib.QueryComplexity.agrees_ofBitString_iff.mp hz]; exact hy₀)
        have hqpos : 0 < Cslib.QueryComplexity.size q := by
          obtain ⟨i, _, hiq, _⟩ := implicant_implicate_common_var hprime.1 hqprime.1
          exact Finset.card_pos.mpr ⟨i, hiq⟩
        have hqle : Cslib.QueryComplexity.size q ≤ maxPrimeImplicateSize f :=
          Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicates.mpr hqprime)
        omega
    · omega
  | false =>
    have himp : IsImplicate f (toPartial x) := by
      rw [isImplicate_iff_hazardFreeExt, ofPartial_toPartial]; exact hx
    obtain ⟨p, hprime, hsub⟩ := exists_primeImplicate_sub himp
    have hcert : IsUCertificate f x (Cslib.QueryComplexity.support p) := fun y hy => by
      rw [hx, hazardFreeExt_eq_false_iff]
      intro z hz
      apply hprime.1 z
      intro i b hpi
      have hxi := hsub i b hpi
      have hip : i ∈ Cslib.QueryComplexity.support p := by
        rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
      have hyi : y i = .ofBool b := by
        rw [hy i hip]
        exact Cslib.Logic.Kleene.Value.toOption_eq_some_iff.mp hxi
      exact mem_resolutions_iff.mp hz i b hyi
    have hk2 : Cslib.QueryComplexity.size p ≤ maxPrimeImplicateSize f :=
      Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicates.mpr hprime)
    have hle2 : uCertificateComplexityAt f x ≤ maxPrimeImplicateSize f :=
      (uCertificateComplexityAt_le hcert).trans hk2
    by_cases hk1 : maxPrimeImplicantSize f = 0
    · by_cases hk2_0 : maxPrimeImplicateSize f = 0
      · omega
      · exfalso
        have htrue_ex : ∃ y : Cslib.BitString n, f y = true := by
          by_contra hall
          push Not at hall
          have hconst : ∀ y : Cslib.BitString n, f y = false := fun y =>
            Bool.eq_false_of_not_eq_true (hall y)
          have hpk : ∀ q, IsPrimeImplicate f q → q = fun _ => none := fun q hq =>
            (hq.2 _ (fun _ _ h => by simp at h) (fun y _ => hconst y)).symm
          have : maxPrimeImplicateSize f = 0 := Finset.sup_eq_zero.mpr fun q hq => by
            rw [hpk q (mem_primeImplicates.mp hq)]
            simp [Cslib.QueryComplexity.size, Cslib.QueryComplexity.support]
          exact hk2_0 this
        obtain ⟨y₁, hy₁⟩ := htrue_ex
        obtain ⟨q, hqprime, _⟩ := exists_primeImplicant_sub (f := f)
          (p := Cslib.QueryComplexity.ofBitString y₁) (fun z hz => by
            rw [Cslib.QueryComplexity.agrees_ofBitString_iff.mp hz]; exact hy₁)
        have hqpos : 0 < Cslib.QueryComplexity.size q := by
          obtain ⟨i, hiq, _, _⟩ := implicant_implicate_common_var hqprime.1 hprime.1
          exact Finset.card_pos.mpr ⟨i, hiq⟩
        have hqle : Cslib.QueryComplexity.size q ≤ maxPrimeImplicantSize f :=
          Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicants.mpr hqprime)
        omega
    · omega
  | unknown =>
    obtain ⟨⟨y₀, hy₀, hfy₀⟩, ⟨y₁, hy₁, hfy₁⟩⟩ := (hazardFreeExt_eq_unknown_iff f x).mp hx
    obtain ⟨p, hp, hsubp⟩ := exists_primeImplicant_sub (f := f)
      (p := Cslib.QueryComplexity.ofBitString y₁) (fun z hz => by
        rw [Cslib.QueryComplexity.agrees_ofBitString_iff.mp hz]; exact hfy₁)
    obtain ⟨q, hq, hsubq⟩ := exists_primeImplicate_sub (f := f)
      (p := Cslib.QueryComplexity.ofBitString y₀) (fun z hz => by
        rw [Cslib.QueryComplexity.agrees_ofBitString_iff.mp hz]; exact hfy₀)
    have hcert : IsUCertificate f x
        (Cslib.QueryComplexity.support p ∪ Cslib.QueryComplexity.support q) := by
      intro z hz
      rw [hx, hazardFreeExt_eq_unknown_iff]
      constructor
      · let z₀ : Cslib.BitString n := fun i =>
          match q i with
          | some b => b
          | none => (z i).toOption.getD false
        refine ⟨z₀, mem_resolutions_iff.mpr fun i b hzi => ?_, hq.1 z₀ fun i b hqi => by
          simp [z₀, hqi]⟩
        cases hqi : q i with
        | none =>
          simp only [z₀, hqi]
          rw [hzi, Cslib.Logic.Kleene.Value.toOption_ofBool]; rfl
        | some b' =>
          have hiq : i ∈ Cslib.QueryComplexity.support q := by
            rw [Cslib.QueryComplexity.mem_support, hqi]; rfl
          have hzi' := hz i (Finset.mem_union_right _ hiq)
          have hxi : x i = .ofBool b := hzi' ▸ hzi
          have hy0i : y₀ i = b := mem_resolutions_iff.mp hy₀ i b hxi
          have hy0i' : y₀ i = b' := by
            have := hsubq i b' hqi
            simpa [Cslib.QueryComplexity.ofBitString] using this
          simp [z₀, hqi, hy0i.symm.trans hy0i']
      · let z₁ : Cslib.BitString n := fun i =>
          match p i with
          | some b => b
          | none => (z i).toOption.getD false
        refine ⟨z₁, mem_resolutions_iff.mpr fun i b hzi => ?_, hp.1 z₁ fun i b hpi => by
          simp [z₁, hpi]⟩
        cases hpi : p i with
        | none =>
          simp only [z₁, hpi]
          rw [hzi, Cslib.Logic.Kleene.Value.toOption_ofBool]; rfl
        | some b' =>
          have hip : i ∈ Cslib.QueryComplexity.support p := by
            rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
          have hzi' := hz i (Finset.mem_union_left _ hip)
          have hxi : x i = .ofBool b := hzi' ▸ hzi
          have hy1i : y₁ i = b := mem_resolutions_iff.mp hy₁ i b hxi
          have hy1i' : y₁ i = b' := by
            have := hsubp i b' hpi
            simpa [Cslib.QueryComplexity.ofBitString] using this
          simp [z₁, hpi, hy1i.symm.trans hy1i']
    obtain ⟨i₀, hi₀p, hi₀q, _⟩ := implicant_implicate_common_var hp.1 hq.1
    have hinter : 1 ≤ (Cslib.QueryComplexity.support p ∩ Cslib.QueryComplexity.support q).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_inter.mpr ⟨hi₀p, hi₀q⟩⟩
    have hunion :
        (Cslib.QueryComplexity.support p ∪ Cslib.QueryComplexity.support q).card +
          (Cslib.QueryComplexity.support p ∩ Cslib.QueryComplexity.support q).card =
          (Cslib.QueryComplexity.support p).card + (Cslib.QueryComplexity.support q).card :=
      Finset.card_union_add_card_inter _ _
    have hk1 : (Cslib.QueryComplexity.support p).card ≤ maxPrimeImplicantSize f :=
      Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicants.mpr hp)
    have hk2 : (Cslib.QueryComplexity.support q).card ≤ maxPrimeImplicateSize f :=
      Finset.le_sup (f := Cslib.QueryComplexity.size) (mem_primeImplicates.mpr hq)
    exact (uCertificateComplexityAt_le hcert).trans (by omega)

/-- **Theorem 3.1 (`thm:sbscc`) of `arXiv:2507.00148`**:
`max{k₁, k₂} ≤ s_u(f) ≤ bs_u(f) ≤ cc_u(f) ≤ k₁ + k₂ - 1`. -/
theorem thm_sbscc {n : ℕ} (f : Cslib.BooleanFunction n) :
    max (maxPrimeImplicantSize f) (maxPrimeImplicateSize f) ≤ uSensitivity f ∧
      uSensitivity f ≤ uBlockSensitivity f ∧
      uBlockSensitivity f ≤ uCertificateComplexity f ∧
      uCertificateComplexity f ≤ maxPrimeImplicantSize f + maxPrimeImplicateSize f - 1 :=
  ⟨max_prime_le_uSensitivity f, uSensitivity_le_uBlockSensitivity f,
    uBlockSensitivity_le_uCertificateComplexity f,
    Finset.sup_le fun x _ => uCertificateComplexityAt_le_prime f x⟩

/-! ## Section 3.1: Observations 3.2, 3.3, Algorithm 1, Lemma 3.4, and Theorem 3.5 -/

/-- **Observation 3.2 (`obs:existsucert`)**: if a partial assignment `p` does not force any
`b ∈ {0, 1, u}`, then there exists `z ∈ f̃⁻¹(u)` consistent with `p`. -/
theorem obs_exists_u_cert {n : ℕ} (f : Cslib.BooleanFunction n) (p : UPartialAssignment n)
    (hnot : ∀ b : K3, ¬ UForces f p b) :
    ∃ z : K3String n, UAgrees p z ∧ hazardFreeExt f z = .unknown := by
  let z : K3String n := fun i => (p i).getD .unknown
  have hagree : UAgrees p z := fun i v hv => by simp [z, hv]
  refine ⟨z, hagree, ?_⟩
  cases hz : hazardFreeExt f z with
  | unknown => rfl
  | false =>
    exfalso
    apply hnot .false
    intro y hy
    have hle : InfoLEVec z y := fun i => by
      cases hpi : p i with
      | none => simp [z, hpi]
      | some v => simp [z, hpi, hy i v hpi, Cslib.Logic.Kleene.Value.InfoLE.refl]
    have hmono := hazardFreeExt_mono f hle
    rw [hz, Cslib.Logic.Kleene.Value.false_infoLE_iff] at hmono
    exact hmono
  | true =>
    exfalso
    apply hnot .true
    intro y hy
    have hle : InfoLEVec z y := fun i => by
      cases hpi : p i with
      | none => simp [z, hpi]
      | some v => simp [z, hpi, hy i v hpi, Cslib.Logic.Kleene.Value.InfoLE.refl]
    have hmono := hazardFreeExt_mono f hle
    rw [hz, Cslib.Logic.Kleene.Value.true_infoLE_iff] at hmono
    exact hmono

/-- **Observation 3.3 (`obs: unstable certificate no u`)**: a minimal certificate of `f̃` at an
input `x` with definite output `b ∈ {0, 1}` contains no `u`-valued coordinate. -/
theorem obs_unstable_certificate_no_u {n : ℕ} (f : Cslib.BooleanFunction n) {x : K3String n}
    {b : Bool} (hx : hazardFreeExt f x = .ofBool b) {S : Finset (Fin n)}
    (hS : IsUCertificate f x S) (hmin : ∀ T ⊂ S, ¬ IsUCertificate f x T)
    {i : Fin n} (hi : i ∈ S) : x i ≠ .unknown := by
  intro hxi
  refine hmin (S.erase i) (Finset.erase_ssubset hi) fun y hy => ?_
  let y' : K3String n := Function.update y i .unknown
  have hy'_eq : hazardFreeExt f y' = hazardFreeExt f x := by
    apply hS y'
    intro j hj
    by_cases hji : j = i
    · subst hji; simp [y', hxi]
    · simp only [y', Function.update_of_ne hji]
      exact hy j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  have hle : InfoLEVec y' y := fun j => by
    by_cases hji : j = i
    · subst hji; simp [y']
    · simp [y', hji, Cslib.Logic.Kleene.Value.InfoLE.refl]
  have hmono := hazardFreeExt_mono f hle
  rw [hy'_eq, hx, Cslib.Logic.Kleene.Value.ofBool_infoLE_iff] at hmono
  exact hmono.trans hx.symm

/-- Update a partial assignment `p` with the values of `x` on a coordinate set `C`. -/
private def updatePartial {n : ℕ} (p : UPartialAssignment n) (C : Finset (Fin n))
    (x : K3String n) : UPartialAssignment n :=
  fun i => if i ∈ C then some (x i) else p i

/-- Query all coordinates in `l` (updating `p` as we go) and continue with `k`. -/
private def queryListTree {n : ℕ} :
    List (Fin n) → UPartialAssignment n → (UPartialAssignment n → TernaryTree (Fin n) K3) →
      TernaryTree (Fin n) K3
  | [], p, k => k p
  | i :: l, p, k =>
    .node i
      (queryListTree l (Function.update p i (some .false)) k)
      (queryListTree l (Function.update p i (some .unknown)) k)
      (queryListTree l (Function.update p i (some .true)) k)

private theorem eval_queryListTree {n : ℕ} (l : List (Fin n)) (p : UPartialAssignment n)
    (k : UPartialAssignment n → TernaryTree (Fin n) K3) (x : K3String n) :
    (queryListTree l p k).eval x = (k (updatePartial p l.toFinset x)).eval x := by
  induction l generalizing p with
  | nil =>
    have hupd : updatePartial p ∅ x = p := by funext j; simp [updatePartial]
    simp [queryListTree, hupd]
  | cons i l ih =>
    have hstep : (queryListTree (i :: l) p k).eval x =
        (queryListTree l (Function.update p i (some (x i))) k).eval x := by
      cases hx : x i <;> simp [queryListTree, TernaryTree.eval_node, hx]
    rw [hstep, ih]
    have hupd : updatePartial (Function.update p i (some (x i))) l.toFinset x =
        updatePartial p (insert i l.toFinset) x := by
      funext j
      by_cases hjl : j ∈ l.toFinset
      · simp [updatePartial, hjl]
      · by_cases hji : j = i
        · subst hji; simp [updatePartial]
        · simp [updatePartial, hjl, hji]
    rw [List.toFinset_cons, hupd]

private theorem depth_queryListTree_le {n : ℕ} (l : List (Fin n)) (p : UPartialAssignment n)
    (k : UPartialAssignment n → TernaryTree (Fin n) K3) {d : ℕ}
    (hk : ∀ q, (k q).depth ≤ d) :
    (queryListTree l p k).depth ≤ l.length + d := by
  induction l generalizing p with
  | nil => simpa [queryListTree] using hk p
  | cons i l ih =>
    simp only [queryListTree, TernaryTree.depth_node, List.length_cons]
    have h0 := ih (Function.update p i (some .false))
    have hu := ih (Function.update p i (some .unknown))
    have h1 := ih (Function.update p i (some .true))
    omega

/-- **Algorithm 1 (`algo:UpperBoundu`)** implemented as a concrete ternary decision tree:
for `r` iterations, if `p` does not yet force any `b ∈ K3`, pick a minimum `u`-certificate of an
arbitrary `u`-input consistent with `p`, query its coordinates, and continue; if `r = 0`, output
`u` (or the forced value if `p` already forces one). -/
private noncomputable def upperBoundLoop {n : ℕ} (f : Cslib.BooleanFunction n) :
    ℕ → UPartialAssignment n → TernaryTree (Fin n) K3
  | 0, p =>
    if UForces f p .false then .leaf .false
    else if UForces f p .true then .leaf .true
    else .leaf .unknown
  | r + 1, p =>
    if h0 : UForces f p .false then .leaf .false
    else if h1 : UForces f p .true then .leaf .true
    else if hu : UForces f p .unknown then .leaf .unknown
    else
      let hnot : ∀ b : K3, ¬ UForces f p b := fun b hb => by
        cases b with
        | false => exact h0 hb
        | true => exact h1 hb
        | unknown => exact hu hb
      let z := (obs_exists_u_cert f p hnot).choose
      let C := (exists_isUCertificate_card_eq f z).choose
      queryListTree C.toList p (upperBoundLoop f r)

/-- **Algorithm 1** starting from the empty partial assignment with
`r = max(bs_{u,0}(f), bs_{u,1}(f))` iterations. -/
noncomputable def upperBoundTree {n : ℕ} (f : Cslib.BooleanFunction n) : TernaryTree (Fin n) K3 :=
  upperBoundLoop f (max (uBlockSensitivityFor f .false) (uBlockSensitivityFor f .true))
    (fun _ => none)

private theorem depth_upperBoundLoop_le {n : ℕ} (f : Cslib.BooleanFunction n)
    (r : ℕ) (p : UPartialAssignment n) :
    (upperBoundLoop f r p).depth ≤ r * uCertificateComplexity f := by
  induction r generalizing p with
  | zero =>
    unfold upperBoundLoop
    split_ifs <;> simp
  | succ r ih =>
    unfold upperBoundLoop
    split_ifs with h0 h1 hu
    · simp
    · simp
    · simp
    · dsimp only
      have hcard : ∀ z : K3String n,
          (exists_isUCertificate_card_eq f z).choose.toList.length ≤
            uCertificateComplexity f := fun z => by
        rw [Finset.length_toList, (exists_isUCertificate_card_eq f z).choose_spec.2]
        exact Finset.le_sup (Finset.mem_univ z)
      exact (depth_queryListTree_le _ _ _ ih).trans
        ((Nat.add_le_add_right (hcard _) _).trans_eq (by ring))

/-- **Lemma 3.4 (`lem:firstInconsistency1`) and correctness of Algorithm 1**:
running `upperBoundLoop f r p` on any input `x` consistent with `p` where `r` exceeds the number
of already-collected disjoint sensitive blocks against every `b ∈ {0, 1}` outputs `f̃(x)`. -/
private theorem eval_upperBoundLoop_eq {n : ℕ} (f : Cslib.BooleanFunction n)
    (r : ℕ) (p : UPartialAssignment n)
    (x : K3String n) (hx : UAgrees p x)
    (F0 : Finset (Cslib.QueryComplexity.Block n))
    (F1 : Finset (Cslib.QueryComplexity.Block n))
    (hF0_sub : ∀ B ∈ F0, B ⊆ uSupport p)
    (hF1_sub : ∀ B ∈ F1, B ⊆ uSupport p)
    (hF0_disj : (F0 : Set (Cslib.QueryComplexity.Block n)).PairwiseDisjoint id)
    (hF1_disj : (F1 : Set (Cslib.QueryComplexity.Block n)).PairwiseDisjoint id)
    (hF0_sens : ∀ y : K3String n, UAgrees p y → hazardFreeExt f y = .false →
      ∀ B ∈ F0, IsUSensitiveBlock f y B)
    (hF1_sens : ∀ y : K3String n, UAgrees p y → hazardFreeExt f y = .true →
      ∀ B ∈ F1, IsUSensitiveBlock f y B)
    (hr0 : uBlockSensitivityFor f .false ≤ r + F0.card)
    (hr1 : uBlockSensitivityFor f .true ≤ r + F1.card) :
    (upperBoundLoop f r p).eval x = hazardFreeExt f x := by
  induction r generalizing p F0 F1 with
  | zero =>
    unfold upperBoundLoop
    split_ifs with h0 h1
    · exact (h0 x hx).symm
    · exact (h1 x hx).symm
    · simp only [TernaryTree.eval_leaf]
      cases hfx : hazardFreeExt f x with
      | unknown => rfl
      | false =>
        exfalso
        have hnot : ∀ b : K3, ¬ UForces f p b := fun b hb => by
          cases b with
          | false => exact h0 hb
          | true => exact h1 hb
          | unknown =>
            have := hb x hx
            rw [hfx] at this; exact absurd this (by decide)
        obtain ⟨z, hz, hfz⟩ := obs_exists_u_cert f p hnot
        let Bnew : Cslib.QueryComplexity.Block n := Finset.univ.filter fun j => z j ≠ x j
        have hBnew_sens : IsUSensitiveBlock f x Bnew :=
          ⟨z, fun j => by simp [Bnew], by rw [hfz, hfx]; decide⟩
        have hBnew_disj : ∀ B ∈ F0, Disjoint B Bnew := fun B hB => by
          rw [Finset.disjoint_left]
          intro j hjB hjBnew
          have hjS := hF0_sub B hB hjB
          rw [uSupport_eq_filter, Finset.mem_filter, Option.isSome_iff_exists] at hjS
          obtain ⟨v, hv⟩ := hjS.2
          have hzx : z j = x j := (hz j v hv).trans (hx j v hv).symm
          exact (Finset.mem_filter.mp hjBnew).2 hzx
        have hBnew_not : Bnew ∉ F0 := fun hmem => by
          have hd := hBnew_disj Bnew hmem
          rw [disjoint_self, Finset.bot_eq_empty] at hd
          have hne : z ≠ x := fun heq => by rw [heq, hfx] at hfz; exact absurd hfz (by decide)
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
          have : j ∈ Bnew := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hd] at this; exact Finset.notMem_empty j this
        have hfam : IsUSensitiveFamily f x (insert Bnew F0) := by
          refine ⟨fun B hB => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hB with rfl | hB
            · exact hBnew_sens
            · exact hF0_sens x hx hfx B hB
          · rw [Finset.coe_insert]
            refine hF0_disj.insert fun B hB _ => (hBnew_disj B hB).symm
        have hcard_le : (insert Bnew F0).card ≤ uBlockSensitivityFor f .false :=
          (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfam⟩)).trans
            (Finset.le_sup (f := uBlockSensitivityAt f)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩))
        rw [Finset.card_insert_of_notMem hBnew_not] at hcard_le
        omega
      | true =>
        exfalso
        have hnot : ∀ b : K3, ¬ UForces f p b := fun b hb => by
          cases b with
          | false => exact h0 hb
          | true => exact h1 hb
          | unknown =>
            have := hb x hx
            rw [hfx] at this; exact absurd this (by decide)
        obtain ⟨z, hz, hfz⟩ := obs_exists_u_cert f p hnot
        let Bnew : Cslib.QueryComplexity.Block n := Finset.univ.filter fun j => z j ≠ x j
        have hBnew_sens : IsUSensitiveBlock f x Bnew :=
          ⟨z, fun j => by simp [Bnew], by rw [hfz, hfx]; decide⟩
        have hBnew_disj : ∀ B ∈ F1, Disjoint B Bnew := fun B hB => by
          rw [Finset.disjoint_left]
          intro j hjB hjBnew
          have hjS := hF1_sub B hB hjB
          rw [uSupport_eq_filter, Finset.mem_filter, Option.isSome_iff_exists] at hjS
          obtain ⟨v, hv⟩ := hjS.2
          have hzx : z j = x j := (hz j v hv).trans (hx j v hv).symm
          exact (Finset.mem_filter.mp hjBnew).2 hzx
        have hBnew_not : Bnew ∉ F1 := fun hmem => by
          have hd := hBnew_disj Bnew hmem
          rw [disjoint_self, Finset.bot_eq_empty] at hd
          have hne : z ≠ x := fun heq => by rw [heq, hfx] at hfz; exact absurd hfz (by decide)
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
          have : j ∈ Bnew := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hd] at this; exact Finset.notMem_empty j this
        have hfam : IsUSensitiveFamily f x (insert Bnew F1) := by
          refine ⟨fun B hB => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hB with rfl | hB
            · exact hBnew_sens
            · exact hF1_sens x hx hfx B hB
          · rw [Finset.coe_insert]
            refine hF1_disj.insert fun B hB _ => (hBnew_disj B hB).symm
        have hcard_le : (insert Bnew F1).card ≤ uBlockSensitivityFor f .true :=
          (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfam⟩)).trans
            (Finset.le_sup (f := uBlockSensitivityAt f)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩))
        rw [Finset.card_insert_of_notMem hBnew_not] at hcard_le
        omega
  | succ r ih =>
    unfold upperBoundLoop
    split_ifs with h0 h1 hu
    · exact (h0 x hx).symm
    · exact (h1 x hx).symm
    · exact (hu x hx).symm
    · dsimp only
      set hnot : ∀ b : K3, ¬ UForces f p b := fun b hb => by
        cases b <;> simp_all
      set z := (obs_exists_u_cert f p hnot).choose
      have hz_agree : UAgrees p z := (obs_exists_u_cert f p hnot).choose_spec.1
      have hz_val : hazardFreeExt f z = .unknown := (obs_exists_u_cert f p hnot).choose_spec.2
      set C := (exists_isUCertificate_card_eq f z).choose
      have hC_cert : IsUCertificate f z C := (exists_isUCertificate_card_eq f z).choose_spec.1
      rw [eval_queryListTree]
      set p' := updatePartial p C.toList.toFinset x
      have hp'_eq : p' = updatePartial p C x := by
        funext j; simp [p', updatePartial]
      have hx' : UAgrees p' x := by
        rw [hp'_eq]
        intro i v hv
        by_cases hi : i ∈ C
        · simp only [updatePartial, hi, ↓reduceIte, Option.some.injEq] at hv; exact hv
        · simp only [updatePartial, hi, ↓reduceIte] at hv; exact hx i v hv
      have hsub_supp : uSupport p ⊆ uSupport p' := by
        rw [hp'_eq]
        intro i hi
        rw [uSupport_eq_filter, Finset.mem_filter, Option.isSome_iff_exists] at hi ⊢
        obtain ⟨v, hv⟩ := hi.2
        by_cases hiC : i ∈ C
        · exact ⟨Finset.mem_univ _, x i, by simp [updatePartial, hiC]⟩
        · exact ⟨Finset.mem_univ _, v, by simp [updatePartial, hiC, hv]⟩
      have hC_sub_supp : C ⊆ uSupport p' := by
        rw [hp'_eq]
        intro i hi
        rw [uSupport_eq_filter, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [updatePartial, hi]⟩
      have hdisj_of_diff : ∀ {F : Finset (Cslib.QueryComplexity.Block n)},
          (∀ B ∈ F, B ⊆ uSupport p) → ∀ B ∈ F,
            Disjoint B (C.filter fun j => x j ≠ z j) := by
        intro F hFsub B hB
        rw [Finset.disjoint_left]
        intro j hjB hjdiff
        have hjS := hFsub B hB hjB
        rw [uSupport_eq_filter, Finset.mem_filter, Option.isSome_iff_exists] at hjS
        obtain ⟨v, hv⟩ := hjS.2
        have hxz : x j = z j := (hx j v hv).trans (hz_agree j v hv).symm
        exact (Finset.mem_filter.mp hjdiff).2 hxz
      -- Define the new sensitive block `Bdiff = { j ∈ C | x j ≠ z j }`.
      let Bdiff : Cslib.QueryComplexity.Block n := C.filter fun j => x j ≠ z j
      have hBdiff_sub : Bdiff ⊆ uSupport p' :=
        (Finset.filter_subset _ _).trans hC_sub_supp
      -- Either `Bdiff = ∅` (in which case `p'` forces `u`, so `r` iterations suffice trivially
      -- because `u` is forced on step 0 or earlier; wait: if `p'` forces `u`, `x` agrees with `z`
      -- on `C`, so `f̃(x) = u`, and `upperBoundLoop` immediately outputs `u` on `p'`!),
      -- or `Bdiff.Nonempty`, in which case `Bdiff` is a new disjoint sensitive block for every
      -- `y ∈ f̃⁻¹(0) ∪ f̃⁻¹(1)` consistent with `p'`!
      by_cases hBne : Bdiff.Nonempty
      · have hBdiff_sens : ∀ b : Bool, ∀ y : K3String n, UAgrees p' y →
            hazardFreeExt f y = .ofBool b → IsUSensitiveBlock f y Bdiff := by
          intro b y hy hfy
          let y' : K3String n := fun j => if j ∈ Bdiff then z j else y j
          refine ⟨y', fun j => ?_, ?_⟩
          · by_cases hj : j ∈ Bdiff
            · have hxz : x j ≠ z j := (Finset.mem_filter.mp hj).2
              have hyx : y j = x j := by
                have hjC : j ∈ C := (Finset.mem_filter.mp hj).1
                rw [hp'_eq] at hy
                exact hy j (x j) (by simp [updatePartial, hjC])
              simp [y', hj, hyx, hxz.symm]
            · simp [y', hj]
          · have hy'_z : hazardFreeExt f y' = .unknown := by
              rw [← hz_val]
              apply hC_cert y'
              intro j hjC
              by_cases hj : j ∈ Bdiff
              · simp [y', hj]
              · simp only [y', hj, ↓reduceIte]
                have hxz : x j = z j := by
                  by_contra hne; exact hj (Finset.mem_filter.mpr ⟨hjC, hne⟩)
                rw [hp'_eq] at hy
                exact (hy j (x j) (by simp [updatePartial, hjC])).trans hxz
            rw [hy'_z, hfy]
            exact (Cslib.Logic.Kleene.Value.ofBool_ne_unknown b).symm
        have hnot0 : Bdiff ∉ F0 := fun hmem => by
          have hd := hdisj_of_diff hF0_sub Bdiff hmem
          rw [disjoint_self, Finset.bot_eq_empty] at hd
          exact hBne.ne_empty hd
        have hnot1 : Bdiff ∉ F1 := fun hmem => by
          have hd := hdisj_of_diff hF1_sub Bdiff hmem
          rw [disjoint_self, Finset.bot_eq_empty] at hd
          exact hBne.ne_empty hd
        apply ih p' hx' (insert Bdiff F0) (insert Bdiff F1)
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hBdiff_sub
          · exact (hF0_sub B hB).trans hsub_supp
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hBdiff_sub
          · exact (hF1_sub B hB).trans hsub_supp
        · rw [Finset.coe_insert]
          exact hF0_disj.insert fun B hB _ => (hdisj_of_diff hF0_sub B hB).symm
        · rw [Finset.coe_insert]
          exact hF1_disj.insert fun B hB _ => (hdisj_of_diff hF1_sub B hB).symm
        · intro y hy hfy B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hBdiff_sens false y hy hfy
          · exact hF0_sens y (fun i v hv => hy i v (by
              have hiS : i ∈ uSupport p := by
                rw [uSupport_eq_filter, Finset.mem_filter, hv]; exact ⟨Finset.mem_univ _, rfl⟩
              rw [hp'_eq]
              by_cases hiC : i ∈ C
              · have := hx i v hv; simp [updatePartial, hiC, this]
              · simp [updatePartial, hiC, hv])) hfy B hB
        · intro y hy hfy B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hBdiff_sens true y hy hfy
          · exact hF1_sens y (fun i v hv => hy i v (by
              rw [hp'_eq]
              by_cases hiC : i ∈ C
              · have := hx i v hv; simp [updatePartial, hiC, this]
              · simp [updatePartial, hiC, hv])) hfy B hB
        · rw [Finset.card_insert_of_notMem hnot0]; omega
        · rw [Finset.card_insert_of_notMem hnot1]; omega
      · -- `Bdiff = ∅`: `x` agrees with `z` on all of `C`, so `p'` forces `.unknown`!
        have hforces_u : UForces f p' .unknown := by
          intro y hy
          rw [← hz_val]
          apply hC_cert y
          intro j hjC
          have hxz : x j = z j := by
            by_contra hne
            exact hBne ⟨j, Finset.mem_filter.mpr ⟨hjC, hne⟩⟩
          rw [hp'_eq] at hy
          exact (hy j (x j) (by simp [updatePartial, hjC])).trans hxz
        have hfx_u : hazardFreeExt f x = .unknown := hforces_u x hx'
        rw [hfx_u]
        cases r with
        | zero =>
          unfold upperBoundLoop
          have hnot0 : ¬ UForces f p' .false := fun h => by
            have := h x hx'; rw [hfx_u] at this; exact absurd this (by decide)
          have hnot1 : ¬ UForces f p' .true := fun h => by
            have := h x hx'; rw [hfx_u] at this; exact absurd this (by decide)
          simp [hnot0, hnot1]
        | succ r' =>
          unfold upperBoundLoop
          have hnot0 : ¬ UForces f p' .false := fun h => by
            have := h x hx'; rw [hfx_u] at this; exact absurd this (by decide)
          have hnot1 : ¬ UForces f p' .true := fun h => by
            have := h x hx'; rw [hfx_u] at this; exact absurd this (by decide)
          simp [hnot0, hnot1, hforces_u]

/-- **Theorem 3.5 (`thm: algo upper bound`) of `arXiv:2507.00148`**:
Algorithm 1 correctly computes `f̃` and makes at most
`cc_u(f) * max(bs_{u,0}(f), bs_{u,1}(f))` queries, hence `D_u(f) ≤ cc_u(f) * bs_u(f)`. -/
theorem thm_algo_upper_bound {n : ℕ} (f : Cslib.BooleanFunction n) :
    (upperBoundTree f).Computes (hazardFreeExt f) ∧
      (upperBoundTree f).depth ≤
        uCertificateComplexity f *
          max (uBlockSensitivityFor f .false) (uBlockSensitivityFor f .true) ∧
      TernaryTree.uDepth f ≤ uCertificateComplexity f * uBlockSensitivity f := by
  have hcomp : (upperBoundTree f).Computes (hazardFreeExt f) := fun x =>
    eval_upperBoundLoop_eq f
      (max (uBlockSensitivityFor f .false) (uBlockSensitivityFor f .true))
      (fun _ => none) x (fun _ _ h => by simp at h) ∅ ∅
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  have hdepth : (upperBoundTree f).depth ≤
      uCertificateComplexity f *
        max (uBlockSensitivityFor f .false) (uBlockSensitivityFor f .true) := by
    rw [mul_comm]
    exact depth_upperBoundLoop_le f _ _
  have hbs0 : uBlockSensitivityFor f .false ≤ uBlockSensitivity f :=
    Finset.sup_mono (Finset.filter_subset _ _)
  have hbs1 : uBlockSensitivityFor f .true ≤ uBlockSensitivity f :=
    Finset.sup_mono (Finset.filter_subset _ _)
  have huD : TernaryTree.uDepth f ≤ uCertificateComplexity f * uBlockSensitivity f :=
    (TernaryTree.uDepth_le_depth hcomp).trans
      (hdepth.trans (Nat.mul_le_mul_left _ (max_le hbs0 hbs1)))
  exact ⟨hcomp, hdepth, huD⟩

/-- Tighter quadratic bound `D_u(f) ≤ 2 * s_u(f)^2` using `bs_{u,b}(f) ≤ s_u(f)` for `b ∈ {0,1}`. -/
theorem uDepth_le_two_mul_uSensitivity_sq {n : ℕ} (f : Cslib.BooleanFunction n) :
    TernaryTree.uDepth f ≤ 2 * (uSensitivity f) ^ 2 := by
  have ⟨hmax, _, _, hcc_le⟩ := thm_sbscc f
  have ⟨hcomp, hdepth, _⟩ := thm_algo_upper_bound f
  have hbs_le : ∀ b : Bool, uBlockSensitivityFor f (.ofBool b) ≤ uSensitivity f := by
    intro b
    refine Finset.sup_le fun x hx => ?_
    have hfx : hazardFreeExt f x = .ofBool b := (Finset.mem_filter.mp hx).2
    have hccx : uCertificateComplexityAt f x ≤ max (maxPrimeImplicantSize f)
        (maxPrimeImplicateSize f) := by
      cases b with
      | false =>
        have himp : IsImplicate f (toPartial x) := by
          rw [isImplicate_iff_hazardFreeExt, ofPartial_toPartial]; exact hfx
        obtain ⟨p, hprime, hsub⟩ := exists_primeImplicate_sub himp
        have hcert : IsUCertificate f x (Cslib.QueryComplexity.support p) := fun y hy => by
          rw [hfx, hazardFreeExt_eq_ofBool_iff]
          intro z hz
          apply hprime.1 z
          intro i c hpi
          have hip : i ∈ Cslib.QueryComplexity.support p := by
            rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
          have hyi : y i = .ofBool c := by
            rw [hy i hip]
            exact Cslib.Logic.Kleene.Value.toOption_eq_some_iff.mp (hsub i c hpi)
          exact mem_resolutions_iff.mp hz i c hyi
        exact (uCertificateComplexityAt_le hcert).trans
          ((Finset.le_sup (f := Cslib.QueryComplexity.size)
            (mem_primeImplicates.mpr hprime)).trans (le_max_right _ _))
      | true =>
        have himp : IsImplicant f (toPartial x) := by
          rw [isImplicant_iff_hazardFreeExt, ofPartial_toPartial]; exact hfx
        obtain ⟨p, hprime, hsub⟩ := exists_primeImplicant_sub himp
        have hcert : IsUCertificate f x (Cslib.QueryComplexity.support p) := fun y hy => by
          rw [hfx, hazardFreeExt_eq_ofBool_iff]
          intro z hz
          apply hprime.1 z
          intro i c hpi
          have hip : i ∈ Cslib.QueryComplexity.support p := by
            rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
          have hyi : y i = .ofBool c := by
            rw [hy i hip]
            exact Cslib.Logic.Kleene.Value.toOption_eq_some_iff.mp (hsub i c hpi)
          exact mem_resolutions_iff.mp hz i c hyi
        exact (uCertificateComplexityAt_le hcert).trans
          ((Finset.le_sup (f := Cslib.QueryComplexity.size)
            (mem_primeImplicants.mpr hprime)).trans (le_max_left _ _))
    exact (uBlockSensitivityAt_le_uCertificateComplexityAt f x).trans (hccx.trans hmax)
  have hmax_bs : max (uBlockSensitivityFor f .false) (uBlockSensitivityFor f .true) ≤
      uSensitivity f := max_le (hbs_le false) (hbs_le true)
  have hcc_s : uCertificateComplexity f ≤ 2 * uSensitivity f := by omega
  calc
    TernaryTree.uDepth f ≤ (upperBoundTree f).depth := TernaryTree.uDepth_le_depth hcomp
    _ ≤ uCertificateComplexity f *
          max (uBlockSensitivityFor f .false) (uBlockSensitivityFor f .true) := hdepth
    _ ≤ (2 * uSensitivity f) * uSensitivity f := Nat.mul_le_mul hcc_s hmax_bs
    _ = 2 * (uSensitivity f) ^ 2 := by ring

/-! ## Formalization Note for Theorem 1.2 (`thm:sensthm`): Tribes Quadratic Gap -/

/-- The Tribes function on `m * m` variables: OR of `m` disjoint ANDs of size `m`. -/
@[expose] def tribesFun (m : ℕ) : Cslib.BooleanFunction (m * m) :=
  let e : (Fin m × Fin m) ≃ Fin (m * m) := finProdFinEquiv
  fun x => decide (∃ i : Fin m, ∀ j : Fin m, x (e (i, j)) = true)

/-- **Counterexample to linear equivalence with `D_u(f)` (Formalization Note for Theorem 1.2)**:
for every `m ≥ 1`, `s_u(Tribes_m) ≤ 2 * m` while `D_u(Tribes_m) ≥ m^2`, so `D_u(f)` is not bounded
by any linear multiple of `s_u(f)`. -/
theorem tribes_depth_quadratic_gap (m : ℕ) (hm : 1 ≤ m) :
    uSensitivity (tribesFun m) ≤ 2 * m ∧ m * m ≤ TernaryTree.uDepth (tribesFun m) := by
  let e : (Fin m × Fin m) ≃ Fin (m * m) := finProdFinEquiv
  constructor
  · -- Show `k₁ ≤ m` and `k₂ ≤ m`, hence `s_u ≤ cc_u ≤ 2m - 1 ≤ 2m`.
    have hk1 : maxPrimeImplicantSize (tribesFun m) ≤ m := by
      refine Finset.sup_le fun p hp => ?_
      have hprime := mem_primeImplicants.mp hp
      -- Pick a witness Boolean input agreeing with `p` (setting unfixed bits to `false`).
      let y : Cslib.BitString (m * m) := fun k => (p k).getD false
      have hy : Cslib.QueryComplexity.Agrees p y := fun k b hk => by simp [y, hk]
      have hfy : tribesFun m y = true := hprime.1 y hy
      simp only [tribesFun, decide_eq_true_eq] at hfy
      obtain ⟨i₀, hi₀⟩ := hfy
      -- The partial assignment fixing row `i₀` to `true` is an implicant refining `p`.
      let q : Cslib.QueryComplexity.PartialAssignment (m * m) :=
        fun k => if (e.symm k).1 = i₀ then some true else none
      have hqsub : SubAssignment q p := fun k b hk => by
        by_cases hrow : (e.symm k).1 = i₀
        · simp only [q, hrow, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          have hyk : y k = true := by
            have := hi₀ (e.symm k).2
            rwa [← hrow, Equiv.apply_symm_apply] at this
          cases hpk : p k with
          | none => simp [y, hpk] at hyk
          | some b' =>
            simp [y, hpk] at hyk; simp [hyk]
        · simp [q, hrow] at hk
      have hqimp : IsImplicant (tribesFun m) q := fun z hz => by
        simp only [tribesFun, decide_eq_true_eq]
        refine ⟨i₀, fun j => hz (e (i₀, j)) true (by simp [q])⟩
      have hqp : q = p := hprime.2 q hqsub hqimp
      rw [← hqp]
      have hsupp : Cslib.QueryComplexity.support q ⊆
          (Finset.univ : Finset (Fin m)).image (fun j => e (i₀, j)) := by
        intro k hk
        rw [Cslib.QueryComplexity.mem_support] at hk
        by_cases hrow : (e.symm k).1 = i₀
        · refine Finset.mem_image.mpr ⟨(e.symm k).2, Finset.mem_univ _, ?_⟩
          rw [← hrow, Equiv.apply_symm_apply]
        · simp [q, hrow] at hk
      exact (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by simp))
    have hk2 : maxPrimeImplicateSize (tribesFun m) ≤ m := by
      refine Finset.sup_le fun p hp => ?_
      have hprime := mem_primeImplicates.mp hp
      let y : Cslib.BitString (m * m) := fun k => (p k).getD true
      have hy : Cslib.QueryComplexity.Agrees p y := fun k b hk => by simp [y, hk]
      have hfy : tribesFun m y = false := hprime.1 y hy
      simp only [tribesFun, decide_eq_false_iff_not, not_exists, not_forall] at hfy
      choose j0 hj0 using hfy
      let q : Cslib.QueryComplexity.PartialAssignment (m * m) :=
        fun k => if (e.symm k).2 = j0 (e.symm k).1 then some false else none
      have hqsub : SubAssignment q p := fun k b hk => by
        by_cases hcol : (e.symm k).2 = j0 (e.symm k).1
        · simp only [q, hcol, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          have hyk : y k = false := by
            have := hj0 (e.symm k).1
            rw [← hcol, Equiv.apply_symm_apply] at this
            exact Bool.eq_false_iff.mpr this
          cases hpk : p k with
          | none => simp [y, hpk] at hyk
          | some b' =>
            simp [y, hpk] at hyk; simp [hyk]
        · simp [q, hcol] at hk
      have hqimp : IsImplicate (tribesFun m) q := fun z hz => by
        simp only [tribesFun, decide_eq_false_iff_not, not_exists, not_forall]
        intro i
        refine ⟨j0 i, ?_⟩
        have hfalse : z (e (i, j0 i)) = false := hz (e (i, j0 i)) false (by simp [q])
        change ¬ z (e (i, j0 i)) = true
        rw [hfalse]; decide
      have hqp : q = p := hprime.2 q hqsub hqimp
      rw [← hqp]
      have hsupp : Cslib.QueryComplexity.support q ⊆
          (Finset.univ : Finset (Fin m)).image (fun i => e (i, j0 i)) := by
        intro k hk
        rw [Cslib.QueryComplexity.mem_support] at hk
        by_cases hcol : (e.symm k).2 = j0 (e.symm k).1
        · refine Finset.mem_image.mpr ⟨(e.symm k).1, Finset.mem_univ _, ?_⟩
          rw [← hcol, Equiv.apply_symm_apply]
        · simp [q, hcol] at hk
      exact (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by simp))
    have ⟨_, h2, h3, h4⟩ := thm_sbscc (tribesFun m)
    omega
  · -- Adversary lower bound: `D(Tribes_m) ≥ m^2`, hence `D_u(Tribes_m) ≥ m^2`.
    -- On every query, reply `false` iff it is the LAST unqueried variable in its tribe, else
    -- `true`.
    rw [TernaryTree.le_uDepth_iff]
    intro t ht
    -- Play a Boolean adversary against `t.toBoolTree` (which computes `tribesFun m`).
    have hbool : t.toBoolTree.Computes (fun y => .ofBool (tribesFun m y)) := fun y => by
      rw [TernaryTree.eval_toBoolTree]
      change t.eval (ofBitString y) = _
      rw [ht (ofBitString y), hazardFreeExt_ofBitString]
    -- Walk `t.toBoolTree` maintaining a queried set `Q`, answering `false` only on the last
    -- unqueried coordinate of a tribe (so at most one `false` per tribe until all `m` are queried,
    -- and every tribe with `< m` queried bits still has an unqueried bit!).
    have hadv : ∀ (s : Cslib.DecisionTree (Fin (m * m)) K3) (Q : Finset (Fin (m * m)))
        (a : Cslib.BitString (m * m)),
        (∀ i : Fin m, ((Finset.univ.filter fun j : Fin m => e (i, j) ∈ Q).card < m) →
          ∀ j : Fin m, e (i, j) ∈ Q → a (e (i, j)) = true) →
        (∀ i : Fin m, ∃ j : Fin m, e (i, j) ∉ Q ∨ a (e (i, j)) = false) →
        (∀ y : Cslib.BitString (m * m), (∀ k ∈ Q, y k = a k) →
          s.eval y = .ofBool (tribesFun m y)) →
        m * m - Q.card ≤ s.depth := by
      intro s
      induction s with
      | leaf v =>
        intro Q a htrue hno hs
        -- If `Q ≠ univ`, there exists some tribe `i₀` with `< m` queried bits.
        -- Setting all unqueried bits in tribe `i₀` to `true` makes `tribesFun = true`,
        -- while setting all unqueried bits everywhere to `false` makes `tribesFun = false`!
        by_contra hlt
        have hQlt : Q.card < m * m := by omega
        have hQne : Q ≠ Finset.univ := fun h => by
          rw [h, Finset.card_univ, Fintype.card_fin] at hQlt; omega
        have ⟨k₀, hk₀⟩ : ∃ k, k ∉ Q := by
          by_contra hall; push Not at hall
          exact hQne (Finset.eq_univ_iff_forall.mpr hall)
        let i₀ := (e.symm k₀).1
        have hrow_lt : (Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q).card < m := by
          refine (Finset.card_lt_card ?_).trans_eq (Fintype.card_fin m)
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h => ?_⟩
          have : (e.symm k₀).2 ∈ Finset.univ.filter fun j => e (i₀, j) ∈ Q := by
            rw [h]; exact Finset.mem_univ _
          rw [Finset.mem_filter, Equiv.apply_symm_apply] at this
          exact hk₀ this.2
        let y0 : Cslib.BitString (m * m) := fun k => if k ∈ Q then a k else false
        let y1 : Cslib.BitString (m * m) := fun k =>
          if k ∈ Q then a k else if (e.symm k).1 = i₀ then true else false
        have hy0_eval : tribesFun m y0 = false := by
          simp only [tribesFun, decide_eq_false_iff_not, not_exists, not_forall]
          intro i
          obtain ⟨j, hj⟩ := hno i
          refine ⟨j, ?_⟩
          change ¬ y0 (e (i, j)) = true
          rcases hj with hnot | hf
          · simp [y0, hnot]
          · by_cases hmem : e (i, j) ∈ Q
            · simp [y0, hmem, hf]
            · simp [y0, hmem]
        have hy1_eval : tribesFun m y1 = true := by
          simp only [tribesFun, decide_eq_true_eq]
          refine ⟨i₀, fun j => ?_⟩
          change y1 (e (i₀, j)) = true
          by_cases hmem : e (i₀, j) ∈ Q
          · simp [y1, hmem, htrue i₀ hrow_lt j hmem]
          · simp [y1, hmem]
        have hv0 := hs y0 (fun k hk => by simp [y0, hk])
        have hv1 := hs y1 (fun k hk => by simp [y1, hk])
        simp only [Cslib.DecisionTree.eval_leaf] at hv0 hv1
        rw [hy0_eval] at hv0; rw [hy1_eval] at hv1
        exact absurd (hv0.symm.trans hv1) (by decide)
      | node k s0 s1 ih0 ih1 =>
        intro Q a htrue hno hs
        by_cases hkQ : k ∈ Q
        · -- Already queried: branch on `a k`.
          cases hak : a k with
          | false =>
            have hle := ih0 Q a htrue hno fun y hy => by
              have := hs y hy
              simpa [Cslib.DecisionTree.eval_node, hy k hkQ, hak] using this
            simp only [Cslib.DecisionTree.depth_node]; omega
          | true =>
            have hle := ih1 Q a htrue hno fun y hy => by
              have := hs y hy
              simpa [Cslib.DecisionTree.eval_node, hy k hkQ, hak] using this
            simp only [Cslib.DecisionTree.depth_node]; omega
        · -- Fresh query `k`: check whether `k` is the last unqueried variable in its tribe.
          let i₀ := (e.symm k).1
          let rowQ := Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q
          by_cases hlast : rowQ.card + 1 = m
          · -- Answer `false` so tribe `i₀` stays falsified!
            let Q' := insert k Q
            let a' := Function.update a k false
            have hcard' : Q'.card = Q.card + 1 := Finset.card_insert_of_notMem hkQ
            have hrow' : (Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q').card = m := by
              have hsub : (Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q') =
                  insert (e.symm k).2 rowQ := by
                ext j
                simp only [Q', rowQ, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert]
                constructor
                · rintro (heq | hmem)
                  · left; have := congrArg (fun z => (e.symm z).2) heq; simpa using this
                  · exact Or.inr hmem
                · rintro (rfl | hmem)
                  · left; simp [i₀]
                  · exact Or.inr hmem
              have hnotmem : (e.symm k).2 ∉ rowQ := by
                simpa [rowQ, i₀] using hkQ
              rw [hsub, Finset.card_insert_of_notMem hnotmem, hlast]
            have hle := ih0 Q' a' (fun i hi j hj => by
              have hne_row : i ≠ i₀ := fun heq => by rw [heq, hrow'] at hi; omega
              have hjk : e (i, j) ≠ k := fun heq => hne_row (by
                have := congrArg (fun z => (e.symm z).1) heq; simpa [i₀] using this)
              have hjQ : e (i, j) ∈ Q := (Finset.mem_insert.mp hj).resolve_left hjk
              have hrow_i : (Finset.univ.filter fun j' => e (i, j') ∈ Q).card < m := by
                refine lt_of_le_of_lt (Finset.card_le_card ?_) hi
                intro j' hj'
                rw [Finset.mem_filter] at hj' ⊢
                exact ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hj'.2⟩
              simp [a', hjk, htrue i hrow_i j hjQ])
              (fun i => by
                by_cases hi : i = i₀
                · subst hi
                  exact ⟨(e.symm k).2, Or.inr (by simp [a', i₀])⟩
                · obtain ⟨j, hj⟩ := hno i
                  have hjk : e (i, j) ≠ k := fun heq => hi (by
                    have := congrArg (fun z => (e.symm z).1) heq; simpa [i₀] using this)
                  refine ⟨j, ?_⟩
                  rcases hj with hnot | hf
                  · exact Or.inl fun hm => hnot ((Finset.mem_insert.mp hm).resolve_left hjk)
                  · exact Or.inr (by simp [a', hjk, hf])
              )
              (fun y hy => by
                have hyQ : ∀ j ∈ Q, y j = a j := fun j hj => by
                  have hjk : j ≠ k := fun heq => hkQ (heq ▸ hj)
                  simpa [a', hjk] using hy j (Finset.mem_insert_of_mem hj)
                have hyk : y k = false := by
                  simpa [a'] using hy k (Finset.mem_insert_self _ _)
                have := hs y hyQ
                simpa [Cslib.DecisionTree.eval_node, hyk] using this)
            rw [hcard'] at hle
            simp only [Cslib.DecisionTree.depth_node]; omega
          · -- Answer `true`: tribe `i₀` still has another unqueried variable!
            let Q' := insert k Q
            let a' := Function.update a k true
            have hcard' : Q'.card = Q.card + 1 := Finset.card_insert_of_notMem hkQ
            have hrow_lt : rowQ.card < m := by
              refine (Finset.card_lt_card ?_).trans_eq (Fintype.card_fin m)
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, fun h => ?_⟩
              have : (e.symm k).2 ∈ rowQ := by rw [h]; exact Finset.mem_univ _
              have hmem : e (i₀, (e.symm k).2) ∈ Q := (Finset.mem_filter.mp this).2
              rw [show (i₀, (e.symm k).2) = e.symm k from rfl, Equiv.apply_symm_apply] at hmem
              exact hkQ hmem
            have hrow'_lt : (Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q').card < m := by
              have hsub : (Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q') =
                  insert (e.symm k).2 rowQ := by
                ext j
                simp only [Q', rowQ, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert]
                constructor
                · rintro (heq | hmem)
                  · left; have := congrArg (fun z => (e.symm z).2) heq; simpa using this
                  · exact Or.inr hmem
                · rintro (rfl | hmem)
                  · left; simp [i₀]
                  · exact Or.inr hmem
              have hnotmem : (e.symm k).2 ∉ rowQ := by
                simpa [rowQ, i₀] using hkQ
              rw [hsub, Finset.card_insert_of_notMem hnotmem]
              omega
            have hle := ih1 Q' a' (fun i hi j hj => by
              by_cases hjk : e (i, j) = k
              · simp [a', hjk]
              · have hjQ : e (i, j) ∈ Q := (Finset.mem_insert.mp hj).resolve_left hjk
                have hrow_i : (Finset.univ.filter fun j' => e (i, j') ∈ Q).card < m := by
                  refine lt_of_le_of_lt (Finset.card_le_card ?_) hi
                  intro j' hj'
                  rw [Finset.mem_filter] at hj' ⊢
                  exact ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hj'.2⟩
                simp [a', hjk, htrue i hrow_i j hjQ])
              (fun i => by
                by_cases hi : i = i₀
                · subst hi
                  have hne_u : (Finset.univ.filter fun j : Fin m => e (i₀, j) ∈ Q') ≠
                      Finset.univ := fun h => by
                    rw [h, Finset.card_univ, Fintype.card_fin] at hrow'_lt; omega
                  have ⟨j, hj⟩ : ∃ j : Fin m, e (i₀, j) ∉ Q' := by
                    by_contra hall; push Not at hall
                    exact hne_u (Finset.eq_univ_iff_forall.mpr fun j =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩)
                  exact ⟨j, Or.inl hj⟩
                · obtain ⟨j, hj⟩ := hno i
                  have hjk : e (i, j) ≠ k := fun heq => hi (by
                    have := congrArg (fun z => (e.symm z).1) heq; simpa [i₀] using this)
                  refine ⟨j, ?_⟩
                  rcases hj with hnot | hf
                  · exact Or.inl fun hm => hnot ((Finset.mem_insert.mp hm).resolve_left hjk)
                  · exact Or.inr (by simp [a', hjk, hf]))
              (fun y hy => by
                have hyQ : ∀ j ∈ Q, y j = a j := fun j hj => by
                  have hjk : j ≠ k := fun heq => hkQ (heq ▸ hj)
                  simpa [a', hjk] using hy j (Finset.mem_insert_of_mem hj)
                have hyk : y k = true := by
                  simpa [a'] using hy k (Finset.mem_insert_self _ _)
                have := hs y hyQ
                simpa [Cslib.DecisionTree.eval_node, hyk] using this)
            rw [hcard'] at hle
            simp only [Cslib.DecisionTree.depth_node]; omega
    have h0 := hadv t.toBoolTree ∅ (fun _ => false) (by simp)
      (fun i => ⟨⟨0, hm⟩, Or.inl (by simp)⟩) (fun y _ => hbool y)
    simp only [Finset.card_empty, Nat.sub_zero] at h0
    exact h0.trans t.depth_toBoolTree_le


end Papers.arxiv_2507_00148
